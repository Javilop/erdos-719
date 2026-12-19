"""Cross-check the article tables and the final budget. Run from the article folder."""
from pathlib import Path
from fractions import Fraction as F
import re
from runpy import run_path
import sys


def require(ok, site):
    if not ok:
        raise ValueError(site)


def input_rows():
    b=run_path("checks/budget.py")
    phases=b["PHASES"]
    require(phases[-1][0]==24 and b["STOP"]==72 and b["GRID"]==64,"grid")
    row1=[-4]+[e for e,a,t in phases[:-1]]
    row2=[a for e,a,t in phases]
    row3=[F(t) for e,a,t in phases]
    return [row1,row2,row3]


def output_rows(prefix):
    lines=(prefix/"budget.out").read_text().splitlines()
    alt=(prefix/"independent.out").read_text().splitlines()
    grouped=list(map(int,alt[2].split()[1:4]))
    require(grouped==[15*64,13*64,48*64] and sum(grouped)==int(lines[2].split()[1]),"intervals")
    vals=[F(row.split()[-1]) for row in lines[3:7]]
    require(len(vals)==4 and all(v>0 for v in vals),"costs")
    net=F(16378)*F("1.2518")/16384
    limit=F("0.246319")
    require(F(1,16)+sum(vals)<limit and net-limit>F("1.004"),"rounded total")
    for row in (lines[-1],alt[-1]):
        require(F(row.split()[-1])>F("1.005"),"net saving")
    return [[c,v] for c,v in zip(grouped,vals)]+[[vals[-1]]]


def get(tex):
    tables=re.findall(r"\\begin\{tabular\}.*?\n(.*?)\\end\{tabular\}",tex,re.S)
    require(len(tables)==2,"number of tables")
    for table in tables:
        for line in table.splitlines():
            if "&" not in line or "Intervals" in line:
                continue
            fields=line.strip().removesuffix("\\\\").replace("$","").split("&")[1:]
            yield [F(s.strip()) for s in fields if s.strip()]


def check(tex,spec):
    require(list(get(tex))==spec,"table contents")


if __name__=="__main__":
    data=Path(sys.argv[1]) if len(sys.argv)>1 else Path("checks")
    src=Path("paper.tex").read_text(encoding="utf-8")
    spec=input_rows()+output_rows(data)
    check(src,spec)
    rejects=0
    for table in re.finditer(r"\\begin\{tabular\}.*?\n(.*?)\\end\{tabular\}",src,re.S):
        for v in re.finditer(r"&\s*\$?-?[\d.]+",table[1]):
            i=table.start(1)+v.end()-1
            changed=src[:i]+str((int(src[i])+1)%10)+src[i+1:]
            try:
                check(changed,spec)
            except ValueError:
                rejects+=1
            else:
                raise ArithmeticError("changed table accepted")
    require(rejects==sum(map(len,spec))==31,"mutation count")
    print("parameter and cost tables matched, changed entries rejected",rejects)
