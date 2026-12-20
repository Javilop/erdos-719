#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
if [[ $# -gt 1 || ( $# -gt 0 && $1 != --rebuild ) ]]; then
    printf '%s\n' 'Usage: bash verify.sh [--rebuild]' >&2
    exit 2
fi
sha256sum --check SHA256SUMS
python3 -B checks/examples.py
python3 -B - "$@" <<'PY'
from pathlib import Path
from subprocess import run, PIPE
from tempfile import TemporaryDirectory
import shlex
import os
import sys

def execute(cmd):
    p=run(cmd,stdout=PIPE,stderr=PIPE)
    if p.returncode:
        sys.stderr.buffer.write(p.stdout+p.stderr)
        raise SystemExit(p.returncode)
    return p.stdout

with TemporaryDirectory() as d:
    folder=Path(d).resolve()
    exe=folder/"verify"
    command=shlex.split(os.environ.get("CXX","g++"))
    execute(command+["-std=c++20","-O2","-Wall","-Wextra","-pedantic",
                     "checks/verify.cpp","-o",str(exe)])
    actual=execute([str(exe)])
    if actual!=Path("checks/expected.txt").read_bytes():
        sys.stderr.buffer.write(actual)
        raise SystemExit("The test output differs from the archived record.")
    sys.stdout.buffer.write(actual)
    if len(sys.argv)>1:
        for i in range(3):
            log=execute(["pdflatex","-interaction=nonstopmode","-halt-on-error",
                         "-output-directory="+str(folder),"paper.tex"])
        if any(term in log for term in (b"Overfull",b"undefined references",b"Rerun to get")):
            raise SystemExit("Inspect the TeX reference or layout warnings.")
        extract=lambda p: execute(["pdftotext","-layout",str(p),"-"])
        if extract(folder/"paper.pdf")!=extract("paper.pdf"):
            raise SystemExit("Rebuilt PDF text differs from the archived text.")
        print("Rebuilt PDF text matches.")
PY
