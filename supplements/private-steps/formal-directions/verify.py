#!/usr/bin/env python3
"""Check all exported theorems, rebuild from source and test altered statements."""
from pathlib import Path
import json
import re
import subprocess as sp
from tempfile import TemporaryDirectory

MODULE = 'PrivateDirections'
NAMESPACE = 'PrivateCover'
NAMES = ['flip', 'rev', 'diffSmall', 'dirCard', 'common', 'forced', 'augment', 'cover',
 'byOrientation', 'inevitable', 'pooledCover', 'typeA', 'distinctTips']
CONTROLS = [('dirCard', '(dir u v p q).card ≤ 1', '(dir u v p q).card ≤ 0'),
 ('common', '(u ∩ v).card + 2 = k', '(u ∩ v).card + 3 = k'),
 ('augment', 'R.card = M.card + 1', 'R.card = M.card + 2'),
 ('cover', 'M.card * (k-1) + D.card', 'M.card * (k-1)'),
 ('pooledCover', '∀ t ∈ F, Hits A t', '∀ t ∈ F, Hits B t'),
 ('typeA', '(out u).card ≤ k-3', '(out u).card ≤ k-4'),
 ('distinctTips', '5 ≤ k', '4 ≤ k')]


def run(body, *, machine=False):
    with TemporaryDirectory(dir=".") as d:
        path = Path(d) / "Control.lean"
        path.write_text(body, encoding="utf-8")
        cmd = ["lean", "-j1", "-s65536", "-DwarningAsError=true"]
        if machine:
            cmd.append("--json")
        return sp.run(cmd + [str(path)], text=True, stdout=sp.PIPE,
                      stderr=sp.STDOUT, timeout=420)


def reject(source, name, old, new):
    # Each changed theorem runs in a separate process, in its original context.
    # No later claim can mask a failure to reject this theorem.
    start = source.index("theorem " + name + " ")
    end = source.index("\n\n", start)
    head, sep, body = source[start:end].partition(" := by\n")
    if not sep or head.count(old) != 1 or old == new:
        raise SystemExit(f"unrecognised statement in {name}")
    altered = source[:start] + head.replace(old, new) + sep + body + source[end:]
    lo = source.count("\n", 0, start) + head.count("\n") + 1
    hi = source.count("\n", 0, end) + 1
    result = run(altered, machine=True)
    try:
        messages = [json.loads(line) for line in result.stdout.splitlines() if line.strip()]
    except ValueError:
        print(result.stdout[:1000])
        raise SystemExit(f"invalid diagnostics for {name}")
    errors = [m for m in messages if m["severity"] == "error"]
    if result.returncode != 1 or not errors:
        print(result.stdout[:1000])
        raise SystemExit(f"expected a failed proof for {name}")
    diagnostic = errors[0]
    line = diagnostic["pos"]["line"]
    message = diagnostic["data"].lower()
    invalid = ("parser", "unknown identifier", "unexpected token", "unexpected identifier",
               "invalid field", "invalid syntax", "out of memory", "timeout",
               "heartbeat", "stack overflow", "unreachable code")
    proof = ("type mismatch", "unsolved goals", "omega could not", "failed to prove",
             "failed to unify", "failed to synthesize", "invalid constructor", "not a constructor",
             "tactic 'apply' failed", "tactic 'rewrite' failed", "tactic 'rfl' failed")
    if (not lo <= line <= hi or any(x in message for x in invalid)
            or not any(x in message for x in proof)):
        print(result.stdout[:1200])
        raise SystemExit(f"unrelated failure for {name}")
    print(f"Rejected {name} with {old!r} changed to {new!r}.")


def main():
    source = Path(MODULE + ".lean").read_text(encoding="utf-8")
    if re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|implemented_by)\b", source):
        raise SystemExit("inspect proof source before use")
    if re.findall(r"^theorem ([^ (]+)", source, re.M) != NAMES:
        raise SystemExit("unexpected list of public theorems")
    names = [NAMESPACE + "." + name for name in NAMES]
    report = run("import " + MODULE + "\n" +
                 "".join("#print axioms " + name + "\n" for name in names))
    print(report.stdout, end="")
    dependencies = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", report.stdout)
    if report.returncode or [k for k,_ in dependencies] != names:
        raise SystemExit("incomplete axiom report")
    if any(set(s.split(", ")) - {"propext", "Classical.choice", "Quot.sound"}
           for _,s in dependencies):
        raise SystemExit("unexpected axioms")
    result = run(source)
    if result.returncode:
        print(result.stdout)
        raise SystemExit("positive control failed")
    print("Pass on a fresh copy of the complete unmodified source.")
    for control in CONTROLS:
        reject(source, *control)
    print(f"PASS {len(names)} axiom reports and {len(CONTROLS)} negative controls")


if __name__ == "__main__":
    main()
