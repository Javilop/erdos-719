#!/usr/bin/env python3
"""Build the single-position theorems and challenge its public interfaces."""
import argparse
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
BASE = ROOT.parents[2] / ".representatives" / "formal-full"
ENTRY = "PositionAudit"
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
FLAGS = ["-j1", "-s65536", "-DwarningAsError=true"]
ALLOWED = {
    "Mathlib.Algebra.Order.Archimedean.Real.Basic",
    "Mathlib.Combinatorics.Hall.Finite",
    "Mathlib.Data.Finset.Max",
    "Mathlib.Data.Fintype.Prod",
    "Mathlib.Tactic.Linarith",
    "Mathlib.Algebra.BigOperators.Group.Finset.Basic",
    "Mathlib.Algebra.Order.BigOperators.Group.Finset",
    "Mathlib.Data.Finset.Card",
    "Mathlib.Data.Finset.Powerset",
    "Mathlib.Data.Finset.Union",
    "Mathlib.Data.Fintype.Fin",
    "Mathlib.Data.Nat.Choose.Bounds",
}


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def pins():
    for line in (ROOT / "inputs.sha256").read_text().splitlines():
        key, name = line.split("  ", 1)
        if digest(ROOT / name) != key:
            raise SystemExit(f"Input mismatch in {name}")
    print("Pinned paper, archive checks, representative proof, Lake lock and toolchain checked")


def inspect_sources():
    paths = {}
    names = []
    stack = set()

    def visit(name):
        if name in paths or name in ALLOWED:
            return
        if name in stack or not re.fullmatch(r"[a-zA-Z0-9_]+", name):
            raise SystemExit(f"Unexpected import {name}")
        stack.add(name)
        folder = BASE if name.startswith("Rep") else ROOT
        path = folder / f"{name}.lean"
        if not path.is_file():
            raise SystemExit(f"Missing module {name}")
        source = path.read_text(encoding="utf-8")
        if re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|implemented_by)\b", source):
            raise SystemExit(f"Inspect proof source in {name}")
        for dep in re.findall(r"^(?:public )?import (?:all )?([\w.]+)$", source, re.M):
            visit(dep)
        paths[name] = path
        stack.remove(name)
        namespaces = []
        for line in source.splitlines():
            if line.startswith("namespace "):
                namespaces.append(line.split()[1])
            if line.startswith("end ") and namespaces.pop() != line.split()[1]:
                raise SystemExit(f"Namespace discrepancy in {name}")
            if line.startswith("theorem "):
                names.append(".".join([*namespaces, line.split()[1]]))
        if namespaces:
            raise SystemExit(f"Unclosed namespace in {name}")

    visit(ENTRY)
    extra = set(ROOT.glob("*.lean")) - set(paths.values())
    if extra:
        raise SystemExit(f"Unused modules: {sorted(p.stem for p in extra)}")
    if len(set(names)) != len(names) or not all(
        re.fullmatch(r"Representatives\.(?:Full|Positions)\.[\w.]+", n) for n in names
    ):
        raise SystemExit("Unexpected theorem name or duplicate")
    print(f"Checking {len(paths)} modules and {len(names)} public theorems")
    return paths, names


def check_axioms(scratch, names):
    path = scratch / "Report.lean"
    source = f"module\nimport {ENTRY}\n" + "".join(f"#print axioms {n}\n" for n in names)
    path.write_text(source, encoding="utf-8")
    good = subprocess.run(
        ["lean", *FLAGS, str(path)], text=True,
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=600
    )
    print(good.stdout, end="")
    rows = re.findall(
        r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",
        good.stdout,
    )
    if good.returncode or [k for k, _ in rows] != names:
        raise SystemExit("Axiom report incomplete")
    for name, row in rows:
        forbidden = set(filter(None, re.split(r",\s*", row))) - STANDARD
        if forbidden:
            raise SystemExit(f"Unexpected dependencies in {name}: {forbidden}")
    print(f"All {len(rows)} axiom reports passed")


MUTATIONS = [
    ('checkMain', 'size : ∀ t ∈ F', 'size : ∀ t ∈ A'),
    ('checkMain', '#t = 4', '#t = 5'),
    ('checkMain', 'A ⊆ F', 'F ⊆ A'),
    ('checkMain', 'g.1 ∈ F', 'g.1 ∈ A'),
    ('checkMain', 'g.2 ∈ F', 'g.2 ∈ A'),
    ('checkMain', 'g.1 ≠ g.2', 'g.1 = g.2'),
    ('checkMain', '3 ≤ #(g.1 ∩ g.2)', '2 ≤ #(g.1 ∩ g.2)'),
    ('checkMain', 'ss : ∀ r ∈ A', 'ss : ∀ r ∈ F'),
    ('checkMain', 'sp : ∀ r ∈ A', 'sp : ∀ r ∈ F'),
    ('checkMain', 'g ≠ h →', 'g = h →'),
    ('checkMain', '{h.1,h.2}', '{h.1,g.2}'),
    ('checkMain', '5 * #B', '4 * #B'),
    ('checkMain', '2 * #(B.biUnion id)', '3 * #(B.biUnion id)'),
    ('checkMain', 'B ⊆ F', 'B ⊆ A'),
    ('checkMain', 'u ≠ v → #(u ∩ v) ≤ 2', 'u ≠ v → #(u ∩ v) ≤ 1'),
    ('checkMain', '#B = #A + #J + 1', '#B = #A + #J + 2'),
    ('checkMain', '#q = 3', '#q = 2'),
    ('checkMain', '∀ t ∈ F, ∃ q', '∀ t ∈ A, ∃ q'),
    ('checkMain', 'q ⊆ t', 't ⊆ q'),
    ('checkMain', '#C ≤ 3 * (#A + #J)', '#C ≤ 2 * (#A + #J)'),
    ('checkMark', '5 * #B', '4 * #B'),
    ('checkMark', 'Disjoint (f t) u ∨', 'Disjoint (f t) u ∧'),
    ('checkMark', 'Disjoint (f u) t', 'Disjoint (f t) t'),
    ('checkReduced', 'Reduced B', 'Reduced A'),
    ('checkReduced', '#A + #J = packingNumber F', '#A + #J ≤ packingNumber F'),
    ('checkHall', '2 * #B', '3 * #B'),
    ('checkHall', 'B ⊆ A', 'A ⊆ B'),
    ('checkPoint', 'x ∈ t', 'x ∉ t'),
    ('checkPoint', '2 * #B + 1', '2 * #B'),
    ('checkSharp', 'c < 5 / 2', 'c ≤ 5 / 2'),
    ('checkSharp', '¬Good Y', 'Good Y'),
    ('checkSharp', 'c * (#B : ℝ)', 'c * (#Y : ℝ)'),
    ('checkSize', '6 + 2 * n', '6 + 3 * n'),
    ('checkSize', '#(uses Y x) ≤ 2', '#(uses Y x) ≤ 1'),
    ('checkSize', '2 * #(ground Y) + 2', '2 * #(ground Y) + 1'),
    ('checkSize', 'B ≠ Y', 'B = Y'),
    ('checkFour', '#A = 4', '#A = 5'),
    ('checkFour', '9 ≤ #(ground A)', '8 ≤ #(ground A)'),
    ('checkEight', '#(ground Y) = 8', '#(ground Y) = 9'),
    ('checkEight', '¬Good Y', 'Good Y'),
    ('checkAssign', 'pick t ∈ A', 'pick t ∈ F'),
    ('checkAssign', 'Touch t (pick t)', 'Touch (pick t) (pick t)'),
    ('checkAssign', 'pick t = pick u', 'pick t ≠ pick u'),
    ('checkAssign', 'Touch t u ∨', 'Touch t u ∧'),
    ('checkAssign', '∃ g ∈ J', '∃ g ∈ S'),
    ('checkAssign', 'Touch t g.1 ∧ Touch u g.2', 'Touch t g.1 ∧ Touch u g.1'),
    ('checkAssign', 'Touch t g.2 ∧ Touch u g.1', 'Touch t g.2 ∧ Touch u g.2'),
    ('checkAssign', 'Covers F C', 'Covers A C'),
    ('checkErdos', 'V.powersetCard 3', 'V.powersetCard 4'),
    ('checkErdos', 'Input (tetrahedra V G) A', 'Input G A'),
    ('checkErdos', 't ⊆ V', 'V ⊆ t'),
    ('checkErdos', '#t = 3 ∨ #t = 4', '#t = 4 ∨ #t = 5'),
    ('checkErdos', 't.powersetCard 3 ⊆ G', 't.powersetCard 3 ⊆ A'),
    ('checkErdos', '∃! t,', '∃ t,'),
    ('checkErdos', '#C + 3 *', '#C + 4 *'),
    ('checkErdos', '#C ≤ exThree V', '#C < exThree V'),
    ('checkSAT', 'Solves F S P', 'Solves F P S'),
    ('checkSAT', 'Assignment F S P ∅', 'Assignment F S P F'),
    ('checkRotate', 'A.biUnion f = A.biUnion mark', 'A.biUnion f ≠ A.biUnion mark'),
    ('checkRotate', 'DegreeTwo (Mutual f) A', 'DegreeTwo (Mutual mark) A'),
    ('checkRotate', 'HasLeaf (Mutual f) B', 'HasLeaf (Mutual mark) B'),
    ('checkDouble', 't ∈ F ∧', 't ∈ F ∨'),
    ('checkDouble', 'Exceptional S P', 'Exceptional P S'),
    ('checkEnds', '= 2 ∧', '= 1 ∧'),
    ('checkEnds', '#B + 1', '#B + 2'),
    ('checkIntervals', '¬Bad F', 'Bad F'),
    ('checkIntervals', 'foldAll J', 'foldAll S'),
    ('checkDelete', 'R ⊆ both F S P', 'R ⊆ F'),
    ('checkDelete', 't ∈ R', 't ∉ R'),
    ('checkOptimum', '#R = beta F S P', '#R + 1 = beta F S P'),
    ('checkOptimum', 'Assignment F S P R', 'Assignment F S P ∅'),
    ('checkMinimum', 'beta F S P ≤ #R', 'beta F S P < #R'),
    ('checkAttains', '#C = beta', '#C + 1 = beta'),
    ('checkMaximum', '#C ≤ beta', '#C < beta'),
    ('checkBound', '3 * packingNumber F + beta', '2 * packingNumber F + beta'),
    ('checkBound', 'foldAll J', 'foldAll S'),
    ('checkPrivate', '2 * #B', '1 * #B'),
    ('checkPrivate', 'Private F A u → t = u', 'Private F A u → t ≠ u'),
    ('checkInsert', 'Paths Reciprocal S', 'Paths Reciprocal P'),
    ('checkInsert', 'Unrelated F S P', 'Unrelated F P S'),
]


def check_mutations(scratch):
    text = (ROOT / f"{ENTRY}.lean").read_text(encoding="utf-8")
    body = text[:text.index("theorem checkMain ")]
    lines = {}
    for idx, (name, old, new) in enumerate(MUTATIONS):
        lo = text.index(f"theorem {name} ")
        hi = text.index("\n\n", lo)
        stmt, sep, term = text[lo:hi].partition(" :=\n")
        if not sep or stmt.count(old) != 1 or old == new or "\n" in term:
            raise SystemExit(f"Ambiguous mutation of {name} at {old}")
        stmt = stmt.replace(f"theorem {name} ", f"theorem bad{idx} ").replace(old, new)
        body += stmt + sep
        lines[body.count("\n") + 1] = (name, old, new)
        body += term + "\n\n"
    body += "end Representatives.Positions\n"
    path = scratch / "Control.lean"
    path.write_text(body, encoding="utf-8")
    bad = subprocess.run(
        ["lean", *FLAGS, "--json", str(path)], text=True,
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=600
    )
    errors = [json.loads(s) for s in bad.stdout.splitlines() if s.strip()]
    if (bad.returncode != 1 or len(errors) != len(MUTATIONS)
            or Counter(m["pos"]["line"] for m in errors) != Counter(lines.keys())
            or any(m["severity"] != "error" or "type mismatch" not in m["data"].lower()
                   for m in errors)):
        for m in errors:
            print(m['pos']['line'], lines.get(m['pos']['line']), m["data"][:150])
        raise SystemExit("Unexpected negative control result")
    for item in lines.values():
        print(f"Rejected {item[0]} with {item[1]!r} changed to {item[2]!r}")
    print(f"All {len(MUTATIONS)} altered signatures rejected on the proof lines")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fresh", action="store_true", help="replay all declarations in a fresh kernel")
    args = parser.parse_args()
    pins()
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    if "version 4.36.0" not in version:
        raise SystemExit(f"Wrong toolchain {version}")
    print(version)
    os.environ["LEAN_NUM_THREADS"] = "1"
    with tempfile.TemporaryDirectory(prefix="single-positions-") as tmp:
        scratch = Path(tmp).resolve()
        paths, names = inspect_sources()
        os.environ["LEAN_PATH"] = os.pathsep.join((str(scratch), os.environ["LEAN_PATH"]))
        for idx, (name, src) in enumerate(paths.items(), 1):
            print(f"[{idx}/{len(paths)}] {name}", flush=True)
            subprocess.run(
                ["lean", *FLAGS, "-R", str(src.parent), "-o", str(scratch / f"{name}.olean"), str(src)],
                check=True, timeout=1800
            )
        print("All modules and unmodified audit signatures built")
        check_axioms(scratch, names)
        check_mutations(scratch)
        if args.fresh:
            replay = subprocess.run(
                ["leanchecker", "-v", "--fresh", ENTRY], text=True,
                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=7800
            )
            print(replay.stdout, end="")
            if replay.returncode or f"replaying {ENTRY} with --fresh" not in replay.stdout.splitlines():
                raise SystemExit("Failed or incomplete fresh replay")
            print(f"Fresh replay of {ENTRY} passed")


if __name__ == "__main__":
    main()
