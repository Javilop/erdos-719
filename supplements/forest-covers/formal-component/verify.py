#!/usr/bin/env python3
"""Build the component and forest proofs and challenge their public interfaces."""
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
EARLIER = ROOT.parent / "lean"
PRIOR = ROOT.parents[2] / "supplements" / "single-positions" / "formal-positions"
ENTRY = "ComponentAudit"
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
    print("Pinned paper, archive checks, representative and position proofs, Lake lock and toolchain checked")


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
        folder = BASE if name.startswith("Rep") else PRIOR if name.startswith("Position") else ROOT
        if name in {"Tables", "Turns"}:
            folder = EARLIER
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
        re.fullmatch(r"(?:Representatives\.(?:Full|Positions)|ForestCovers)\.[\w.]+", n) for n in names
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
    ('checkMain', '#t = 4', '#t = 3'),
    ('checkMain', 'A ⊆ F', 'F ⊆ A'),
    ('checkMain', 't ≠ u →', 't = u →'),
    ('checkMain', '#(t ∩ u) ≤ 2', '#(t ∩ u) ≤ 3'),
    ('checkMain', 'B ⊆ A', 'A ⊆ B'),
    ('checkMain', 'B.Nonempty', 'A.Nonempty'),
    ('checkMain', 'Z ⊂ B', 'Z ⊆ B'),
    ('checkMain', 'Z.Nonempty', 'B.Nonempty'),
    ('checkMain', 'u ∈ B \\ Z', 'u ∈ A \\ Z'),
    ('checkMain', '#(t ∩ u) = 2)', '#(t ∩ u) = 3)'),
    ('checkMain', '#(t ∩ u) = 2 →', '#(t ∩ u) = 1 →'),
    ('checkMain', '→ u ∈ B', '→ t ∈ B'),
    ('checkMain', '2 * #B', '1 * #B'),
    ('checkMain', '#(B.biUnion id)', '#(A.biUnion id)'),
    ('checkMain', '#A = packingNumber F', '#A ≤ packingNumber F'),
    ('checkMain', 'coverNumber F ≤ 3', 'coverNumber F ≤ 2'),
    ('checkAlternative', 'ComponentSize A', 'ComponentSize F'),
    ('checkAlternative', '#(t ∩ u) ≤ 2', '#(t ∩ u) ≤ 1'),
    ('checkAlternative', '#B = #A + 1', '#B = #A + 2'),
    ('checkAlternative', '#q = 3', '#q = 2'),
    ('checkAlternative', '∀ t ∈ F, ∃ q', '∀ t ∈ A, ∃ q'),
    ('checkAlternative', 'q ⊆ t', 't ⊆ q'),
    ('checkAlternative', '3 * #A', '2 * #A'),
    ('checkApplication', 'W.powersetCard 3', 'W.powersetCard 2'),
    ('checkApplication', 'A ⊆ tetrahedra W C', 'A ⊆ C'),
    ('checkApplication', 'Partition W C B', 'Partition W B C'),
    ('checkApplication', '#B + 3', '#B + 2'),
    ('checkApplication', '#B ≤ exThree W', '#B < exThree W'),
    ('checkConnected', '2 * #B', '1 * #B'),
    ('checkConnected', '2 * #C', '3 * #C'),
    ('checkHall', '2 * #B', '1 * #B'),
    ('checkHall', 'FullOutcome F #A', 'FullOutcome A #A'),
    ('checkShield', 'mark r ⊆ t', 'mark t ⊆ r'),
    ('checkShield', '¬∃ g ∈ J', '∃ g ∈ J'),
    ('checkShield', 'Touch t g.1 ∧ Touch t g.2', 'Touch t g.1 ∨ Touch t g.2'),
    ('checkShield', 'Avoid t g.1 ∧ Avoid t g.2', 'Avoid t g.1 ∨ Avoid t g.2'),
    ('checkShield', '#A + #J', '#A + 2 * #J'),
    ('checkWalk', 'Shield F S P', 'Shield F P S'),
    ('checkWalk', 'Switches F P S I', 'Switches F P I S'),
    ('checkWalk', 'k ≤ #F', 'k < #F'),
    ('checkWalk', 'S.image Prod.fst', 'S.image Prod.snd'),
    ('checkWalk', '#I = #S', '#I = #P'),
    ('checkWalk', 'Assignment F I P ∅', 'Assignment F S P ∅'),
    ('checkCost', 'n + #', '2 * n + #'),
    ('checkCost', '≤ #(both', '< #(both'),
    ('checkGain', '{i,j}', '{i}'),
    ('checkGain', '{t,u,v}', '{t,v}'),
    ('checkLists', '#(r₀ i) = 3', '#(r₀ i) = 2'),
    ('checkLists', 'then 2 else 1) ∧', 'then 1 else 2) ∧'),
    ('checkLists', 't ⊆ r₀ i', 'r₀ i ⊆ t'),
    ('checkLists', '#t = 2', '#t = 3'),
    ('checkLists', 't ≠ u →', 't = u →'),
    ('checkLists', 'Disjoint t u', 'Disjoint t t'),
    ('checkLists', '#Z <', '#Z ≤'),
    ('checkLists', 'Y.Nonempty', 'X.Nonempty'),
    ('checkLists', 'i ∈ Y, if', 'i ∈ X, if'),
    ('checkLists', 'Y.biUnion', 'X.biUnion'),
    ('checkInject', '#(r₀ i) = 2', '#(r₀ i) = 3'),
    ('checkLift', 'Collapsed r₀ π ρ X', 'Collapsed r₀ π ρ Y'),
    ('checkLift', 'X ∪ Y', 'X ∩ Y'),
    ('checkUndo', 'D ∪ raw', 'D ∩ raw'),
    ('checkMaximal', '3 ≤ #(t ∩ u)', '2 ≤ #(t ∩ u)'),
    ('checkMaximal', '2 * #B + 1', '2 * #B'),
    ('checkMaximal', '#t = 2', '#t = 3'),
    ('checkMaximal', '∀ t ∈ F, ∃ q', '∀ t ∈ A, ∃ q'),
    ('checkProduct', '#A + #J =', '#A + #J ≤'),
    ('checkProduct', '∀ y ∈ g.2', '∀ y ∈ g.1'),
    ('checkProduct', 'ρ x = ρ y', 'ρ x ≠ ρ y'),
    ('checkProduct', 'B.Nonempty ∨ I.Nonempty', 'B.Nonempty ∧ I.Nonempty'),
    ('checkProduct', '2 * #B + #I', '2 * #B + 2 * #I'),
    ('checkProduct', '#I < #', '#I ≤ #'),
    ('checkProduct', 'I.biUnion Prod.fst', 'I.biUnion Prod.snd'),
    ('checkNeighbourhood', '#H + 3', '#H + 4'),
    ('checkNeighbourhood', 'Reduction 2', 'Reduction 3'),
    ('checkNeighbourhood', '#B ∧', '#C ∧'),
    ('checkNeighbourhood', 'Neighbour (#H + 2)', 'Neighbour (#H + 1)'),
    ('checkRecursion', 'n + 1', 'n + 2'),
    ('checkRecursion', 'n * #B', 'n * #C'),
    ('checkPrefix', '#H = 1', '#H = 2'),
    ('checkPrefix', 'Apex (link B H)', 'Apex (link F H)'),
    ('checkRank', '#t = n + 1', '#t = n + 2'),
    ('checkRank', 't.powersetCard n', 't.powersetCard (n + 1)'),
    ('checkRank', '∃! t,', '∃ t,'),
    ('checkRank', '#C + n *', '#C + (n + 1) *'),
    ('checkRank', '#C ≤ extremal n W', '#C < extremal n W'),
    ('checkForest', '#t = 3', '#t = 4'),
    ('checkForest', 'a ∉ t →', 'a ∈ t →'),
    ('checkForest', 'Reduction 2 B', 'Reduction 3 B'),
    ('checkForest', 'InForest F A', 'InForest A F'),
    ('checkCorEight', '¬Packing (insert t A)', 'Packing (insert t A)'),
    ('checkCorEight', '2 * #B + 1', '2 * #B'),
    ('checkCorEight', '3 * packingNumber F', '2 * packingNumber F'),
    ('checkCorNine', 'Projected A', 'Projected F'),
    ('checkCorNine', 'Contracts (foldAll J)', 'Contracts J'),
    ('checkOrder', '#H = n', '#H = n+1'),
    ('checkOrder', 'Joint (n + 2)', 'Joint (n + 1)'),
    ('checkDecomposition', 'OrderedTest n', 'OrderedTest (n + 1)'),
    ('checkDecomposition', 'Concludes (n + 2)', 'Concludes (n + 3)'),
    ('checkTables', '#q = 2', '#q = 3'),
    ('checkTables', 'q ⊆ t', 't ⊆ q'),
    ('checkTables', 'Reduction 2 G', 'Reduction 3 G'),
    ('checkFinish', 'Finished G', 'Finished (∅ : Family δ)'),
    ('checkFinish', 'Reduction 2 G', 'Reduction 1 G'),
    ('checkPrinciple', 'Sets 3 G', 'Sets 4 G'),
    ('checkPrinciple', 'Apex G', 'Apex (∅ : Family δ)'),
    ('checkPrinciple', 'Finished G', 'Finished (∅ : Family δ)'),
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
    with tempfile.TemporaryDirectory(prefix="forest-covers-") as tmp:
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
