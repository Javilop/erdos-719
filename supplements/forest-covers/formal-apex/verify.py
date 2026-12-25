#!/usr/bin/env python3
"""Build the direct proof and its consequences and challenge their public interfaces."""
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
COMPONENT = ROOT.parent / "formal-component"
PRIOR = ROOT.parents[2] / "supplements" / "single-positions" / "formal-positions"
ENTRY = "ApexAudit"
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
FLAGS = ["-j1", "-s65536", "-DwarningAsError=true"]
ALLOWED = {
    "Std",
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
    print("Pinned papers, representative, position and forest modules, Lake lock and toolchain checked")


def inspect_sources():
    paths = {}
    names = []
    stack = set()

    def visit(name):
        if name in paths or name in ALLOWED:
            return
        if name in {"Tables", "Turns", "ForestFinish", "ForestBoundary"}:
            raise SystemExit(f"Unexpected table dependency {name}")
        if name in stack or not re.fullmatch(r"[a-zA-Z0-9_]+", name):
            raise SystemExit(f"Unexpected import {name}")
        stack.add(name)
        folder = BASE if name.startswith("Rep") else PRIOR if name.startswith("Position") else ROOT
        if name.startswith(("Component", "Forest")):
            folder = COMPONENT
        path = folder / f"{name}.lean"
        if not path.is_file():
            raise SystemExit(f"Missing module {name}")
        source = path.read_text(encoding="utf-8")
        if re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|implemented_by|sorryAx)\b", source):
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
    source = f"import {ENTRY}\n" + "".join(f"#print axioms {n}\n" for n in names)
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
    ('checkMain', '#t = 3', '#t = 4'),
    ('checkMain', 'e : F.Nonempty', 'e : D.Nonempty'),
    ('checkMain', 'p : ∀ q ∈ D, #q = 2', 'p : ∀ q ∈ D, #q = 3'),
    ('checkMain', 'U ⊆ D', 'U ⊆ F'),
    ('checkMain', 'U.Nonempty', 'D.Nonempty'),
    ('checkMain', '#U <', '#U ≤'),
    ('checkMain', 'U.biUnion id', 'D.biUnion id'),
    ('checkMain', 'a ∉ q', 'a ∈ q'),
    ('checkMain', 'a ∉ t', 'a ∈ t'),
    ('checkMain', 'q ∈ D, q ⊆ t', 'q ∈ D, t ⊆ q'),
    ('checkMain', 'A ⊆ F', 'F ⊆ A'),
    ('checkMain', 'A.Nonempty', 'F.Nonempty'),
    ('checkMain', 't ≠ u', 't = u'),
    ('checkMain', '#(t ∩ u) < 2', '#(t ∩ u) < 1'),
    ('checkMain', 'q ∈ B, #q = 2', 'q ∈ B, #q = 3'),
    ('checkMain', '#B ≤ 2 * #A', '#B ≤ 1 * #A'),
    ('checkMain', '∃ u ∈ A, 2 ≤', '∃ u ∈ A, 1 ≤'),
    ('checkMain', '∃ q ∈ B, q ⊆ t', '∃ q ∈ B, t ⊆ q'),
    ('checkJoint', 'SeparatedRows 2 A', 'SeparatedRows 3 A'),
    ('checkJoint', 'Sets 2 B', 'Sets 3 B'),
    ('checkJoint', '2 * #A', '2 * #F'),
    ('checkJoint', '∀ t ∈ F', '∀ t ∈ A'),
    ('checkTriple', 'Sets 3 F', 'Sets 4 F'),
    ('checkTriple', 'Apex F', 'Apex (∅ : Family α)'),
    ('checkTriple', 'rankCover 2 F', 'rankCover 3 F'),
    ('checkTriple', '2 * rankPacking', '1 * rankPacking'),
    ('checkTriple', 'rankPacking 2 F', 'rankPacking 3 F'),
    ('checkForest', 'Sets 4 F', 'Sets 3 F'),
    ('checkForest', 'Forest D', 'Forest F'),
    ('checkForest', 'q ∈ D', 'q ∈ F'),
    ('checkForest', 'q ⊆ t', 't ⊆ q'),
    ('checkForest', '3 * packingNumber', '2 * packingNumber'),
    ('checkApplication', 'W.powersetCard 3', 'W.powersetCard 4'),
    ('checkApplication', 'InForest (tetrahedra W F) D', 'InForest F D'),
    ('checkApplication', 'Partition W F B', 'Partition W B F'),
    ('checkApplication', '#B + 3', '#B + 2'),
    ('checkApplication', '#B ≤ exThree W', '#B < exThree W'),
    ('checkCorEight', '¬Packing (insert t A)', 'Packing (insert t A)'),
    ('checkCorEight', '2 * #B + 1', '2 * #B'),
    ('checkCorEight', '3 * packingNumber', '2 * packingNumber'),
    ('checkCorNine', 'Input F A', 'Input A F'),
    ('checkCorNine', '#A + #S₀', '#A + 2 * #S₀'),
    ('checkCorNine', 'Projected A', 'Projected F'),
    ('checkCorNine', 'Contracts (foldAll S₀)', 'Contracts S₀'),
    ('checkEightPartition', 'Packing A)', 'Packing F)'),
    ('checkEightPartition', 'A ⊆ tetrahedra W F', 'A ⊆ F'),
    ('checkEightPartition', '2 * #B + 1', '2 * #B'),
    ('checkEightPartition', 'Decomposes W F', 'Decomposes W A'),
    ('checkNinePartition', 'Input (tetrahedra W F)', 'Input F'),
    ('checkNinePartition', 'Projected A', 'Projected F'),
    ('checkNinePartition', '#A + #S₀', '#A + 2 * #S₀'),
    ('checkPrefix', 'B ⊆ F', 'B ⊆ A'),
    ('checkPrefix', '#H = n', '#H = n+1'),
    ('checkPrefix', 'Apex (link B H)', 'Apex (link F H)'),
    ('checkPrefix', 'Joint (n + 2)', 'Joint (n + 1)'),
    ('checkOrder', '#H = n', '#H = n+1'),
    ('checkOrder', 'Joint (n + 2)', 'Joint (n + 1)'),
    ('checkOrderedPartition', 'W.powersetCard (n + 2)', 'W.powersetCard (n + 3)'),
    ('checkOrderedPartition', 'OrderedTest n', 'OrderedTest (n + 1)'),
    ('checkOrderedPartition', 'Concludes (n + 2)', 'Concludes (n + 3)'),
    ('checkPrefixPartition', 'PrefixLinks n', 'PrefixLinks (n + 1)'),
    ('checkPrefixPartition', 'Concludes (n + 2)', 'Concludes (n + 3)'),
    ('checkMatching', 'Expands G', 'Expands (∅ : Family α)'),
    ('checkMatching', 'V ⊆ ground G', 'ground G ⊆ V'),
    ('checkMatching', 'z ∉ V', 'z ∈ V'),
    ('checkMatching', 'Extension G V J R', 'Extension G V R J'),
    ('checkMatching', 'z ∉ ground', 'z ∈ ground'),
    ('checkPath', 'n = 3', 'n = 4'),
    ('checkPath', 'n = 5', 'n = 6'),
    ('checkPath', '∨', '∧'),
    ('checkLeaf', 'y ≠ b', 'y = b'),
    ('checkLeaf', 'Tip D x b', 'Tip D b x'),
    ('checkLeaf', 'y ∉ ground', 'y ∈ ground'),
    ('checkCrossing', 'y ∉ ground', 'y ∈ ground'),
    ('checkCrossing', 'x ≠ y', 'x = y'),
    ('checkCrossing', 'Short (star F x) a b i j k', 'Short (star F x) a b j i k'),
    ('checkCrossing', 'j ∉ ground', 'j ∈ ground'),
    ('checkCrossing', 'star F b', 'star F a'),
    ('checkTerminal', 'x ≠ y', 'x = y'),
    ('checkTerminal', '{i,j}', '{j,k}'),
    ('checkTerminal', 'HasPath (star F y)', 'HasPath (star F x)'),
    ('checkSingle', '{x}', '{a}'),
    ('checkSingle', 'c ≠ j', 'c = j'),
    ('checkSingle', 'c ≠ k', 'c = k'),
    ('checkReserve', '≤ #(extended', '< #(extended'),
    ('checkReserve', 'c ∈ ground', 'c ∉ ground'),
    ('checkReserve', 'x ∈ Z', 'x ∈ X'),
    ('checkReserve', 'c (σ x)', 'c x'),
    ('checkCost', 'P₀ ⊆ X', 'X ⊆ P₀'),
    ('checkCost', '#P₀ ≤ 1', '#P₀ ≤ 2'),
    ('checkCost', 'x ∈ X', 'x ∈ Z'),
    ('checkCost', '2*#J', '3*#J'),
    ('checkCost', '+ #P₀', '+ 2*#P₀'),
    ('checkCost', '2 + #(external', '1 + #(external'),
    ('checkMixed', 'H = ∅', 'H = X'),
    ('checkMixed', '1 ≤ #H', '0 ≤ #H'),
    ('checkMixed', 'Z = ∅', 'Z = X'),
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
    body += "end Representatives.Positions.Forests.ApexProof\n"
    path = scratch / "Control.lean"
    path.write_text(body, encoding="utf-8")
    bad = subprocess.run(
        ["lean", *FLAGS, f"-DmaxErrors={len(MUTATIONS)+1}", "--json", str(path)], text=True,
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
    with tempfile.TemporaryDirectory(prefix="apex-reduction-") as tmp:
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
