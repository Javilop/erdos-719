#!/usr/bin/env python3
"""Build the universal and radius-six unique-replacement theorems, check its theorem dependencies and challenge its interfaces."""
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
PRIOR = ROOT.parent / "formal-unique"
REVISED = {
    "TwoExtensions",
    "UniqueAverage",
    "UniqueBest",
    "UniqueBlock",
    "UniqueBoard",
    "UniqueCases",
    "UniqueCommon",
    "UniqueConclusion",
    "UniqueDemand",
    "UniqueExchange",
    "UniqueFamily",
    "UniqueInvoice",
    "UniquePrices",
    "UniqueProduct",
    "UniqueRoster",
    "UniqueScore",
    "UniqueScreen",
    "UniqueStates",
    "UniqueWalk",
}
PRIVATE = ROOT.parent.parent / "private-steps"
BASE = PRIVATE / "formal-local"
CORE = PRIVATE / "formal-closure"
FOUR = PRIVATE / "formal-four"
SHARP = ROOT.parent / "lean/Sharp.lean"
ENTRY = "RadiusAudit"
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
FLAGS = ["-j1", "-s65536", "-DwarningAsError=true"]
ALLOWED = {
    "Std",
    "Mathlib.Algebra.BigOperators.Ring.Finset",
    "Mathlib.Data.Fintype.EquivFin",
    "Mathlib.Data.Fintype.Perm",
    "Mathlib.Data.Fintype.Prod",
    "Mathlib.Data.Fintype.Option",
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


def historical_sharp(scratch):
    # Lean 4.36 modules cannot import an older-style file directly.
    # Only the import and export header is adjusted. The rest is verbatim.
    source = SHARP.read_bytes()
    marker = b"\nimport Std\n"
    if source.count(marker) != 1:
        raise SystemExit("Sharp.lean has an unexpected header")
    path = scratch / "HistoricalSharp.lean"
    path.write_bytes(source.replace(marker, b"\nmodule\npublic import Std\n@[expose] public section\n"))
    if digest(path) != "c07e917ac4dd50af65b9e93401410d28e72e88ec2faf72b5a11f46d46e1c4624":
        raise SystemExit("HistoricalSharp digest mismatch")
    return path


def inspect_sources(scratch):
    old = historical_sharp(scratch)
    current = {p.stem for p in ROOT.glob("*.lean")}
    previous = {p.stem for p in PRIOR.glob("*.lean")}
    if current & previous != REVISED:
        raise SystemExit("Unexpected or missing module overrides")
    paths = {}
    names = []
    stack = set()

    def visit(name):
        if name in paths or name in ALLOWED:
            return
        if name in stack or not re.fullmatch(r"[a-zA-Z0-9_]+", name):
            raise SystemExit(f"Unexpected import {name}")
        stack.add(name)
        origin = PRIOR if name in previous - REVISED else ROOT
        choices = [p for folder in (origin, FOUR, CORE, BASE)
                   if (p := folder / f"{name}.lean").is_file()]
        if name == "HistoricalSharp":
            choices.append(old)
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
    extra = (current | previous) - set(paths)
    if extra:
        raise SystemExit(f"Unused modules: {sorted(extra)}")
    if len(set(names)) != len(names) or not all(
        re.fullmatch(r"(?:PrivateCover|PrivateReplacements\.Sharp)\.[\w.]+", n) for n in names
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
    ("checkUnique", "size : ∀ t ∈ F", "size : ∀ t ∈ M"),
    ("checkUnique", "#t = 4", "#t = 5"),
    ("checkUnique", "sub : M ⊆ F", "sub : F ⊆ M"),
    ("checkUnique", "pk : ∀ u ∈ M", "pk : ∀ u ∈ F"),
    ("checkUnique", "u ≠ v →", "u = v →"),
    ("checkUnique", "#(u ∩ v) + 2", "#(u ∩ v) + 1"),
    ("checkUnique", "packing 4 Q", "packing 3 Q"),
    ("checkUnique", "#Q ≤ #M", "#M ≤ #Q"),
    ("checkUnique", "test : ∀ N ⊆ F", "test : ∀ N ⊆ M"),
    ("checkUnique", "packing 4 N", "packing 4 M"),
    ("checkUnique", "∀ P ⊆ F", "∀ P ⊆ M"),
    ("checkUnique", "#P ≤ #N", "#P ≤ #M"),
    ("checkUnique", "∀ u ∈ N", "∀ u ∈ M"),
    ("checkUnique", "∃! p", "∃ p"),
    ("checkUnique", "p ∈ F", "p ∈ M"),
    ("checkUnique", "p ∉ N", "p ∉ M"),
    ("checkUnique", "4 ≤ #(u ∩ p) + 1", "4 ≤ #(u ∩ p) + 2"),
    ("checkUnique", "∀ v ∈ N", "∀ v ∈ M"),
    ("checkUnique", "v ≠ u →", "v = u →"),
    ("checkUnique", "#(p ∩ v) + 2", "#(p ∩ v) + 1"),
    ("checkUnique", "#a = 3", "#a = 2"),
    ("checkUnique", "3 * #C", "4 * #C"),
    ("checkUnique", "5 * #M", "4 * #M"),
    ("checkUnique", "∀ t ∈ F, ∃ a", "∀ t ∈ M, ∃ a"),
    ("checkUnique", "a ⊆ t", "t ⊆ a"),
    ("checkExtrema", "C ⊆ shadow F", "C ⊆ F"),
    ("checkExtrema", "#C ≤ #A", "#A ≤ #C"),
    ("checkExtrema", "coversByTriples F A", "coversByTriples M A"),
    ("checkTetra", "∃ C ⊆ H", "∃ C ⊆ M"),
    ("checkTetra", "test : exactFamily (tetrahedra V H)", "test : exactFamily H"),
    ("checkTwo", "#Q ≤ #I + 1", "#Q ≤ #I + 2"),
    ("checkTwo", "p ≠ u", "p = u"),
    ("checkTwo", "q = p", "q = u"),
    ("checkTree", "= true", "= false"),
    ("checkTree", "Outcome 4 F M X T goal", "Outcome 4 F M X T []"),
    ("checkSheet", "accepted R = true", "accepted R = false"),
    ("checkSheet", "m = true", "m = false"),
    ("checkSheet", "(roster X G) m", "(roster X G) (m + 1)"),
    ("checkDivision", "Division Y M B", "Division Y F B"),
    ("checkMixed", "Y.lost u w", "Y.lost u v"),
    ("checkMixed", "Y.drop w", "Y.drop u"),
    ("checkCross", "I ≠ J", "I = J"),
    ("checkCross", "Available Y J r", "Available Y I r"),
    ("checkCross", "#(p ∩ q) + 2", "#(p ∩ q) + 3"),
    ("checkDeal", "I ⊆ M", "I ⊆ F"),
    ("checkDeal", "Shape4 Y I", "Shape4 Y M"),
    ("checkLarge", "3 ≤ #I", "2 ≤ #I"),
    ("checkLarge", "CliqueB Y I", "CliqueB Y M"),
    ("checkOrders", "a ∉ L", "a ∈ L"),
    ("checkOrders", "#L = 2", "#L = 3"),
    ("checkOrders", "3 * ∑", "2 * ∑"),
    ("checkLast", "Disjoint D E", "Disjoint D L"),
    ("checkLast", "Earlier φ D L ∧", "Earlier φ D L ∨"),
    ("checkLast", "≤ #Ω", "< #Ω"),
    ("checkTwelve", "#twelve = 12", "#twelve = 11"),
    ("checkTwelve", "#(shadow twelve) = 26", "#(shadow twelve) = 25"),
    ("checkTwelve", "tetrahedra univ (shadow twelve) = twelve", "tetrahedra univ (shadow twelve) = fourteen"),
    ("checkTwelve", "exactFamily twelve", "exactFamily fourteen"),
    ("checkTwelve", "#M = 3", "#M = 2"),
    ("checkTwelve", "#N ≤ 3", "#N ≤ 2"),
    ("checkTwelve", "#A = 5", "#A = 4"),
    ("checkTwelve", "5 ≤ #B", "6 ≤ #B"),
    ("checkMixedExample", "#fourteen = 14", "#fourteen = 13"),
    ("checkMixedExample", "5 ≤ #B", "6 ≤ #B"),
    ("checkCopies", "n * 12", "n * 11"),
    ("checkCopies", "n * 26", "n * 25"),
    ("checkCopies", "tight F n", "tight F (n + 1)"),
    ("checkUnbounded", "m ≤ #M", "m < #M"),
    ("checkUnbounded", "3 * #C = 5", "3 * #C = 4"),
    ("checkRadiusPieces", "V.powersetCard 3", "V.powersetCard 4"),
    ("checkRadiusPieces", "nearby 4", "nearby 3"),
    ("checkRadiusPieces", "#P ≤ turanThree V", "#P < turanThree V"),
    ("checkPieces", "partitionsTriples V H P", "partitionsTriples V M P"),
    ("checkPieces", "#P + 3 * #M", "#P + 4 * #M"),
    ("checkPieces", "4 * #M ≤", "5 * #M ≤"),
    ("checkPieces", "3 * turanThree V", "2 * turanThree V"),
]


RADIUS_TESTS = [
    ("checkSix", "size : ∀ t ∈ F", "size : ∀ t ∈ M"),
    ("checkSix", "#t = 4", "#t = 5"),
    ("checkSix", "sub : M ⊆ F", "sub : F ⊆ M"),
    ("checkSix", "pk : ∀ u ∈ M", "pk : ∀ u ∈ F"),
    ("checkSix", "u ≠ v →", "u = v →"),
    ("checkSix", "#(u ∩ v) + 2", "#(u ∩ v) + 1"),
    ("checkSix", "packing 4 Q", "packing 3 Q"),
    ("checkSix", "#Q ≤ #M", "#M ≤ #Q"),
    ("checkSix", "test : ∀ N ⊆ F", "test : ∀ N ⊆ M"),
    ("checkSix", "packing 4 N", "packing 4 M"),
    ("checkSix", "∀ u ∈ N", "∀ u ∈ M"),
    ("checkSix", "∃! p", "∃ p"),
    ("checkSix", "p ∈ F", "p ∈ M"),
    ("checkSix", "p ∉ N", "p ∉ M"),
    ("checkSix", "4 ≤ #(u ∩ p) + 1", "4 ≤ #(u ∩ p) + 2"),
    ("checkSix", "∀ v ∈ N", "∀ v ∈ M"),
    ("checkSix", "v ≠ u →", "v = u →"),
    ("checkSix", "#(p ∩ v) + 2", "#(p ∩ v) + 1"),
    ("checkSix", "#a = 3", "#a = 2"),
    ("checkSix", "3 * #C", "4 * #C"),
    ("checkSix", "5 * #M", "4 * #M"),
    ("checkSix", "∀ t ∈ F, ∃ a", "∀ t ∈ M, ∃ a"),
    ("checkSix", "a ⊆ t", "t ⊆ a"),
    ("checkSix", "#N = #M", "#N ≤ #M"),
    ("checkSix", "#(M \\ N) ≤ 6", "#(M \\ N) ≤ 5"),
    ("checkSix", "privateContacts F N ≤ privateContacts F M", "privateContacts F M ≤ privateContacts F N"),
    ("checkContacts", "M ×ˢ M", "F ×ˢ M"),
    ("checkContacts", "z.1 p", "z.2 p"),
    ("checkContacts", "z.2 q", "z.1 q"),
    ("checkContacts", "#(p ∩ q) + 1", "#(p ∩ q) + 2"),
    ("checkChanges", "2 ≤ #(marks", "1 ≤ #(marks"),
    ("checkChanges", "≤ 2 * #(marks", "≤ 3 * #(marks"),
    ("checkChanges", "(S I)) ≤ 2", "(S I)) ≤ 3"),
    ("checkChanges", "≤ 6", "≤ 5"),
    ("checkArbitrary", "radiusSix F M", "radiusSix M F"),
    ("checkAscent", " + k ≤", " + k <"),
    ("checkAscent", "withinSix F N A", "withinSix F M A"),
    ("checkAscent", "¬∃! p", "¬∃ p"),
    ("checkAscent", "radiusSix F N", "radiusSix F M"),
    ("checkLocalPieces", "partitionsTriples V H P", "partitionsTriples V F P"),
    ("checkLocalPieces", "4 * #M ≤", "5 * #M ≤"),
    ("checkLocalPieces", "3 * turanThree V", "2 * turanThree V"),
    ("checkAlternative", "failedSix (tetrahedra V H) N", "failedSix (tetrahedra V H) M"),
    ("checkLocalSharp", "n * 12", "n * 11"),
    ("checkLocalSharp", "= n * 3", "= n * 2"),
    ("checkLocalSharp", "#C = n * 5", "#C = n * 4"),
    ("checkSeparation", "(n+7) * 3", "(n+7) * 2"),
    ("checkSeparation", "tetrahedra univ (shadow F) = F", "tetrahedra univ (shadow F) = shadow F"),
    ("checkSeparation", "¬exactFamily F", "exactFamily F"),
    ("checkSeparation", "#C = n+7", "#C = n+6"),
    ("checkSeparation", "#(M \\ N) < n+7", "#(M \\ N) ≤ n+7"),
    ("checkSeparation", "#(M \\ B) = n+7", "#(M \\ B) = n+6"),
    ("checkSeparation", "¬∃ u", "∃ u"),
]


def check_mutations(scratch, entry, first, tests):
    origin = PRIOR if entry == "UniqueAudit" else ROOT
    text = (origin / f"{entry}.lean").read_text(encoding="utf-8")
    body = text[:text.index(f"theorem {first} ")]
    lines = {}
    for idx, (name, old, new) in enumerate(tests):
        lo = text.index(f"theorem {name} ")
        hi = text.index("\n\n", lo)
        stmt, sep, term = text[lo:hi].partition(" :=\n")
        if not sep or stmt.count(old) != 1 or old == new or "\n" in term:
            raise SystemExit(f"Ambiguous mutation of {name} at {old}")
        stmt = stmt.replace(f"theorem {name} ", f"theorem bad{idx} ").replace(old, new)
        body += stmt + sep
        lines[body.count("\n") + 1] = (name, old, new)
        body += term + "\n\n"
    body += f"end PrivateCover.{entry}\n"
    path = scratch / "Control.lean"
    path.write_text(body, encoding="utf-8")
    bad = subprocess.run(
        ["lean", *FLAGS, "--json", str(path)], text=True,
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=600
    )
    errors = [json.loads(s) for s in bad.stdout.splitlines() if s.strip()]
    if (bad.returncode != 1 or len(errors) != len(tests)
            or Counter(m["pos"]["line"] for m in errors) != Counter(lines.keys())
            or any(m["severity"] != "error" or "type mismatch" not in m["data"].lower()
                   for m in errors)):
        for m in errors:
            print(m['pos']['line'], lines.get(m['pos']['line']), m["data"][:150])
        raise SystemExit("Unexpected negative control result")
    for item in lines.values():
        print(f"Rejected {item[0]} with {item[1]!r} changed to {item[2]!r}")
    print(f"All {len(tests)} altered signatures rejected on the proof lines")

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
    with tempfile.TemporaryDirectory(prefix="radius-six-") as tmp:
        scratch = Path(tmp).resolve()
        paths, names = inspect_sources(scratch)
        os.environ["LEAN_PATH"] = os.pathsep.join((str(scratch), os.environ["LEAN_PATH"]))
        for idx, (name, src) in enumerate(paths.items(), 1):
            print(f"[{idx}/{len(paths)}] {name}", flush=True)
            subprocess.run(
                ["lean", *FLAGS, "-R", str(src.parent), "-o", str(scratch / f"{name}.olean"), str(src)],
                check=True, timeout=1800
            )
        print("All modules built, including 28 expanded interfaces and 17 rejection checks")
        check_axioms(scratch, names)
        check_mutations(scratch, "UniqueAudit", "checkUnique", MUTATIONS)
        check_mutations(scratch, "RadiusAudit", "checkSix", RADIUS_TESTS)
        if args.fresh:
            subprocess.run(["leanchecker", "-v", "--fresh", ENTRY], check=True, timeout=5400)
            print(f"Fresh replay of {ENTRY} passed")


if __name__ == "__main__":
    main()
