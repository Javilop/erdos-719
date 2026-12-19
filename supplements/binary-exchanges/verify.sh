#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
for name in logic instance packing threshold stability; do
    python3 -B "checks/$name.py" | diff -u "checks/$name.txt" -
done
if [[ "${CHECK_LEAN:-0}" == 1 ]]; then
    export LEAN_NUM_THREADS=1
    lean lean/Binary.lean | diff -u lean/Binary.log -
fi
printf '%s\n' 'Binary exchange checks passed.'
