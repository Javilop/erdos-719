#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
python3 -B checks/verify.py | diff -u checks/expected.txt -
cat checks/expected.txt
if [[ "${CHECK_LEAN:-0}" == 1 ]]; then
    LEAN_NUM_THREADS=1 lean -j 1 checks/Conflicts.lean | diff -u checks/lean-expected.txt -
    cat checks/lean-expected.txt
fi
