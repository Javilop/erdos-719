"""Compare every entry of the rank-four tables with newly generated data."""
from ast import literal_eval, parse
from collections import Counter
from itertools import combinations
from pathlib import Path
import re

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

here = Path(__file__).resolve().parent
paper = (here.parent / 'paper.tex').read_text(encoding="utf-8")
cases, = [literal_eval(n.value) for n in parse((here / 'examples.py').read_text()).body
          if hasattr(n, 'targets') and getattr(n.targets[0], 'id', '') == 'CASES']
sizes, orders = [], []
for k in range(1, 10):
    data = (Path('build') / f'W{k}').read_text().splitlines()
    assert len(set(data)) == len(data)
    hist = Counter()
    for line in data:
        rows = [frozenset(s) for s in line.split()]
        assert len(rows) == k and all(len(r) == 4 for r in rows)
        assert all(len(f & g) <= 2 for f, g in combinations(rows, 2))
        degrees = Counter(x for f in rows for x in f)
        assert max(degrees.values()) <= 4
        hist[len(degrees)] += 1
    sizes.append(len(data))
    orders.append(max(hist, default='--'))
    expected = f'{k} rows: {len(data)} systems, by order'
    expected += ''.join(f' {j}={hist[j]}' for j in sorted(hist))
    assert Path('enumerate.out').read_text().splitlines()[k-1] == expected


def elimination(name, start, stop):
    stream = iter(Path(name).read_text().splitlines())
    table = []
    for k in range(start, stop):
        x = sizes[k-1]
        assert next(stream) == f'{k} rows, {x} states'
        row = [k, x]
        while True:
            line = next(stream)
            if line == f'left {x}':
                break
            match = re.fullmatch(r'round (\d+) start (\d+) removed (\d+) max (\d+)', line)
            step, before, deleted, maximum = map(int, match.groups())
            assert step == len(row)-1 and before == x
            assert 0 <= deleted <= x and maximum >= 0
            x -= deleted
            row.append(x)
        assert x == (913 if name == 'relaxed.out' else 0)
        table.append(row)
    assert next(stream, None) is None
    return table


rounds = elimination('prune.out', 3, 9)
elimination('relaxed.out', 5, 6)
expected = [[*range(1, 10)], sizes, orders, *rounds]
assert cases[-1] == ('0125 0136 2347 89AB CDEF', '01234')


def check(text):
    blocks = re.findall(r'\\begin\{tabular\}.*?\\end\{tabular\}', text, re.S)
    assert len(blocks) == 2
    table = []
    for block in blocks:
        for line in block.splitlines():
            if '&' not in line or 'Initial' in line:
                continue
            row = [int(x) if x != '--' else x for x in re.findall(r'\d+|--', line)]
            table.append(row)
    assert table == expected
    assert '$913$ classes' in text
    for s, blocks in cases[:-1]:
        assert s + r'\\' + '\n' + r'\textcolor{sea}{' + blocks + '}' in text
    assert r'$0125,0136,2347,89AB,\mathrm{CDEF}$ with the block on $01234$' in text


check(paper)
tests = 0


def must_fail(bad):
    global tests
    try:
        check(bad)
    except AssertionError:
        tests += 1
        return
    raise RuntimeError("Mutation accepted")


for block in re.finditer(r'\\begin\{tabular\}.*?\\end\{tabular\}', paper, re.S):
    for tok in re.finditer(r'\d+|--', block[0]):
        i, j = block.start()+tok.start(), block.start()+tok.end()
        must_fail(paper[:i] + '999999' + paper[j:])
for s, blocks in cases[:-1]:
    for v in (s, blocks):
        must_fail(paper.replace(v, v[:-1] + 'Z', 1))
must_fail(paper.replace('CDEF', 'CDEG'))
must_fail(paper.replace('$913$', '$914$'))
assert tests == sum(map(len, expected))+12
print("Class and order tables agree with every generated list")
print("Entries checked", sum(map(len, expected)), "mutations rejected", tests)
