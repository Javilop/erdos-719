#!/usr/bin/env python3
"""Build the rank-four extension, check its theorem dependencies and challenge its interfaces."""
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
BASE = ROOT.parent / "formal-local"
CORE = ROOT.parent / "formal-closure"
ENTRY = "FourAudit"
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
FLAGS = ["-j1", "-s65536", "-DwarningAsError=true"]
ALLOWED = {
    "Init.Data.Nat.Power2.Basic",
    "Mathlib.Algebra.BigOperators.Group.Finset.Basic",
    "Mathlib.Algebra.Order.BigOperators.Group.Finset",
    "Mathlib.Combinatorics.Hall.Finite",
    "Mathlib.Data.Finset.Card",
    "Mathlib.Data.Finset.Max",
    "Mathlib.Data.Finset.Prod",
    "Mathlib.Data.Finset.Union",
    "Mathlib.Data.Nat.BitIndices",
}


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def pins():
    for line in (ROOT / "inputs.sha256").read_text().splitlines():
        key, name = line.split("  ", 1)
        if digest(ROOT / name) != key:
            raise SystemExit(f"Input mismatch in {name}")
    print("Pinned paper, Lean sources, Lake lock and toolchain checked")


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
        choices = [p for p in (ROOT / f"{name}.lean", CORE / f"{name}.lean", BASE / f"{name}.lean") if p.is_file()]
        if len(choices) != 1:
            raise SystemExit(f"Ambiguous or missing source {name}")
        path = choices[0]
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
        re.fullmatch(r"PrivateCover\.[\w.]+", n) for n in names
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
    ("checkGlobal", "3 ≤ k", "2 ≤ k"),
    ("checkGlobal", "size : ∀ u ∈ F", "size : ∀ u ∈ M"),
    ("checkGlobal", "sub : M ⊆ F", "sub : F ⊆ M"),
    ("checkGlobal", "pk : packing k M", "pk : packing k F"),
    ("checkGlobal", "#R ≤ #M", "#M ≤ #R"),
    ("checkGlobal", "test : passes k F M", "test : nonemptyLists k F M"),
    ("checkGlobal", "#a + 1", "#a + 2"),
    ("checkGlobal", "(k - 1) * #M", "(k - 2) * #M"),
    ("checkGlobal", "∀ t ∈ F", "∀ t ∈ M"),
    ("checkGlobal", "a ⊆ t", "t ⊆ a"),
    ("checkLocal", "3 ≤ k", "2 ≤ k"),
    ("checkLocal", "D ⊆ M", "M ⊆ D"),
    ("checkLocal", "u ∈ M \\ D", "u ∈ D"),
    ("checkLocal", "replacement k F M u p", "replacement k F D u p"),
    ("checkLocal", "triples k F M D", "triples k F M M"),
    ("checkLocal", " + #D", ""),
    ("checkLocal", "(k - 1)", "(k - 2)"),
    ("checkFour", "passes 4 F M", "nonemptyLists 4 F M"),
    ("checkFour", "#a = 3", "#a = 2"),
    ("checkFour", "3 * #M", "2 * #M"),
    ("checkFour", "a ⊆ t", "t ⊆ a"),
    ("checkRadius", "N ⊆ F", "N ⊆ M"),
    ("checkRadius", "packing 4 N", "packing 4 F"),
    ("checkRadius", "#R ≤ #N", "#N ≤ #R"),
    ("checkRadius", "#(M \\ N) ≤ 2", "#(M \\ N) ≤ 1"),
    ("checkRadius", "∀ u ∈ N", "∀ u ∈ M"),
    ("checkRadius", "∃ p ∈ F", "∃ p ∈ M"),
    ("checkRadius", "p ∉ N", "p ∉ M"),
    ("checkRadius", "4 ≤ #(u ∩ p) + 1", "4 ≤ #(u ∩ p) + 2"),
    ("checkRadius", "∀ v ∈ N", "∀ v ∈ M"),
    ("checkRadius", "v ≠ u", "v = u"),
    ("checkRadius", "#(p ∩ v) + 2", "#(p ∩ v) + 1"),
    ("checkRadius", "#a = 3", "#a = 4"),
    ("checkRadius", "3 * #M", "2 * #M"),
    ("checkRadius", "∀ t ∈ F", "∀ t ∈ M"),
    ("checkEmpty", "#(M \\ N) ≤ 2", "#(M \\ N) ≤ 1"),
    ("checkEmpty", "¬∃ p", "∃ p"),
    ("checkRadiusEq", "1 ≤ #I", "2 ≤ #I"),
    ("checkRadiusEq", "#I ≤ 3", "#I ≤ 2"),
    ("checkRadiusEq", "induced k F M I", "induced k F M M"),
    ("checkPrice", "M \\ D", "D"),
    ("checkPrice", "+ #D", "+ 0"),
    ("checkPrice", "nearby 4 (induced 4 F M I) I", "nearby 4 F I"),
    ("checkStep", "r : replacement k F M u p", "r : replacement k F M u u"),
    ("checkStep", "#(changeRow M u p) = #M", "#(changeRow M u p) = #M + 1"),
    ("checkImplication", "passes k F M", "passes k F F"),
    ("checkSole", "Big Y t P", "Pending Y t P"),
    ("checkTriangle", "Y.lost u w = Y.lost u v", "Y.lost u w ≠ Y.lost u v"),
    ("checkTriangle", "(Y.tip v) (Y.tip u)", "(Y.tip v) (Y.tip w)"),
    ("checkMixed", "p = w", "p = u"),
    ("checkMixed", "p = u ∨ p = q", "p = u ∧ p = q"),
    ("checkWitness", "Y.lost u w = Y.lost u v", "Y.lost u w ≠ Y.lost u v"),
    ("checkWitness", "w = v", "w = u"),
    ("checkDegree", "≤ 2", "≤ 1"),
    ("checkDegree", "Tight Y u", "Tight Y v"),
    ("checkPayment", "Needed Y u v", "TypeB Y u v"),
    ("checkPayment", "∈ C u ∨", "∈ C u ∧"),
]


def check_mutations(scratch):
    text = (ROOT / f"{ENTRY}.lean").read_text(encoding="utf-8")
    body = text[:text.index("theorem checkGlobal ")]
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
    body += "end PrivateCover.RankAudit\n"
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
    paths, names = inspect_sources()
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    if "version 4.36.0" not in version:
        raise SystemExit(f"Wrong toolchain {version}")
    print(version)
    os.environ["LEAN_NUM_THREADS"] = "1"
    with tempfile.TemporaryDirectory(prefix="rank-four-") as tmp:
        scratch = Path(tmp).resolve()
        os.environ["LEAN_PATH"] = os.pathsep.join((str(scratch), os.environ["LEAN_PATH"]))
        for idx, (name, src) in enumerate(paths.items(), 1):
            print(f"[{idx}/{len(paths)}] {name}", flush=True)
            subprocess.run(
                ["lean", *FLAGS, "-R", str(src.parent), "-o", str(scratch / f"{name}.olean"), str(src)],
                check=True, timeout=1800
            )
        print("All modules built, including 15 new proof signatures and three new rejected tree checks")
        check_axioms(scratch, names)
        check_mutations(scratch)
        if args.fresh:
            subprocess.run(["leanchecker", "-v", "--fresh", ENTRY], check=True, timeout=5400)
            print(f"Fresh replay of {ENTRY} passed")


if __name__ == "__main__":
    main()
