#!/usr/bin/env python3
"""Check all exported theorems, the independent signatures and deliberate changes."""
from collections import Counter
import hashlib
import json
from pathlib import Path
import re
import subprocess
import tempfile

MODULES = ("PrivateDirections StarGeometry StarCounts StarSwaps StarRestriction "
           "StarCover TripleEdges TriplePayments TripleCover PeelCover").split()
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
UPSTREAM = "60c4884a5825bae035d084ce521a3f0fcb346f1fed1c194f033d227b4ad30410"
MUTATIONS = [
    ("remove", "Peel k P I J", "Peel k P J I"),
    ("remove", "plan : Assign k J", "plan : Assign k I"),
    ("peeled", "5 ≤ k", "4 ≤ k"),
    ("peeled", " + D.card", ""),
    ("peeled", "UnequalContacts k J", "UnequalContacts k M"),
    ("peeled", "StarTests k F M (M \\ J)", "StarTests k F M J"),
    ("allRemoved", "3 ≤ k", "2 ≤ k"),
    ("allRemoved", "Peel k P (M \\ D) ∅", "Peel k P (M \\ D) M"),
    ("tested", "h : Tested", "h : OneMore"),
    ("tested", "Private k F (insert p (M.erase u))", "Private k F M"),
    ("tested", "(insert q ((insert p (M.erase u)).erase v))", "(insert q (M.erase v))"),
    ("single", "t = p", "t ≠ p"),
    ("inheritTest", "M \\ I", "I \\ M"),
    ("inheritTest", "hi : I ⊆ M", "hi : M ⊆ I"),
    ("inheritPacking", "Maximum k F M", "Packing k M"),
    ("onThree", "test : Tested", "test : OneMore"),
    ("onThree", "ef : e ≠ f", "ef : e = f"),
    ("onThree", "hp : Single", "hp : Private"),
    ("onThree", "hr : Single", "hr : Private"),
    ("onThree", "fr : f ∈ r \\ w", "fr : f ∈ w \\ r"),
    ("onFamily", "ef : e ≠ f", "ef : e = f"),
    ("onFamily", "v = w", "v ≠ w"),
    ("onFamily", "M \\ {u,v,w}", "M \\ {u,v}"),
    ("global", "5 ≤ k", "4 ≤ k"),
    ("global", "k-1", "k-2"),
    ("global", "all : ∀ u ∈ M, Single", "all : ∀ u ∈ M, Private"),
    ("global", "test : Tested", "test : OneMore"),
    ("global", "P u \\ u ≠ P v \\ v", "P u \\ u = P v \\ v"),
    ("withExceptions", " + D.card", ""),
    ("withExceptions", "D ⊆ M", "M ⊆ D"),
    ("withExceptions", "Tested k (remaining", "OneMore k (remaining"),
    ("matching", "v = w", "v ≠ w"),
    ("matching", "I ⊆ M", "M ⊆ I"),
    ("rankThree", "2*M.card", "M.card"),
    ("rankThree", "Faces 3 A", "Faces 4 A"),
    ("rankThree", "P u \\ u ≠ P v \\ v", "P u \\ u = P v \\ v"),
    ("rankThree", " + 2 = 3", " + 1 = 3"),
    ("threeWithExceptions", " + D.card", ""),
    ("threeWithExceptions", "Maximum 3 F M", "Packing 3 M"),
    ("threeWithExceptions", "∀ t ∈ F, Hits", "∀ t ∈ M, Hits"),
]


def run(path, machine=False):
    cmd = ["lean", "-j1", "-s65536", "-DwarningAsError=true"]
    if machine:
        cmd.append("--json")
    return subprocess.run(cmd + [str(path)], text=True, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, timeout=360)


def main():
    if hashlib.sha256(Path("PrivateDirections.lean").read_bytes()).hexdigest() != UPSTREAM:
        raise SystemExit("different upstream PrivateDirections.lean")
    expected = []
    for module in MODULES:
        s = Path(module + ".lean").read_text(encoding="utf-8")
        if re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|implemented_by)\b", s):
            raise SystemExit(f"inspect proof source in {module}")
        names = re.findall(r"^theorem ([\w.]+)", s, re.M)
        if not names:
            raise SystemExit(f"missing proof declarations in {module}")
        expected += ["PrivateCover." + name for name in names]
    source = Path("Audit.lean").read_text(encoding="utf-8")
    good = run("Audit.lean")
    rows = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", good.stdout)
    if (good.returncode or [k for k, _ in rows] != expected
            or any(not set(s.split(", ")) <= STANDARD for _, s in rows)):
        print(good.stdout)
        raise SystemExit("axiom report or positive control failed")
    print(good.stdout, end="")
    count = len(re.findall(r"^theorem ", source, re.M))
    print(f"Checked {len(rows)} axiom reports and {count} positive signatures")
    body = source[:source.index("theorem tested ")]
    lines = {}
    for idx, (name, old, new) in enumerate(MUTATIONS):
        lo = source.index(f"theorem {name} ")
        hi = source.index("\n\n", lo)
        stmt, sep, term = source[lo:hi].partition(" :=\n")
        if not sep or stmt.count(old) != 1 or old == new or "\n" in term:
            raise SystemExit(f"ambiguous change in {name}")
        stmt = stmt.replace(f"theorem {name} ", f"theorem bad{idx} ").replace(old, new)
        body += stmt + sep
        lines[body.count("\n")+1] = (name, old, new)
        body += term + "\n\n"
    body += "end CheckPrivate\n"
    with tempfile.TemporaryDirectory(dir=".") as scratch:
        path = Path(scratch, "Control.lean")
        path.write_text(body, encoding="utf-8")
        bad = run(path, True)
    errors = [json.loads(s) for s in bad.stdout.splitlines() if s.strip()]
    if (bad.returncode != 1 or len(errors) != len(MUTATIONS)
            or Counter(m["pos"]["line"] for m in errors) != Counter(lines.keys())
            or any(m["severity"] != "error" or "type mismatch" not in m["data"].lower()
                   for m in errors)):
        for m in errors:
            print(m['pos']['line'], lines.get(m['pos']['line']), m["data"][:150])
        raise SystemExit("unexpected negative control result")
    for item in lines.values():
        print(f"Rejected {item[0]} with {item[1]!r} changed to {item[2]!r}")
    print(f"All {len(MUTATIONS)} altered signatures rejected on the proof lines")


if __name__ == "__main__":
    main()
