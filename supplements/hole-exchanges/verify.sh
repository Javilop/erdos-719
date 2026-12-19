#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
for name in links exchanges components example; do
    python3 -B "checks/$name.py" | diff -u "checks/$name.txt" -
done
if [[ "${CHECK_LEAN:-0}" == 1 ]]; then
    export LEAN_NUM_THREADS=1
    lean lean/Certificate.lean | diff -u lean/Certificate.log -
fi
printf '%s\n' 'Hole exchange checks passed.'
