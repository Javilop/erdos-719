#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
for name in local terminal six examples; do
    python3 -B "checks/$name.py" | diff -u "checks/$name.txt" -
done
if [[ "${CHECK_LEAN:-0}" == 1 ]]; then
    export LEAN_NUM_THREADS=1
    for name in Alternative Balance; do
        lean "lean/$name.lean" | diff -u "lean/$name.log" -
    done
fi
printf '%s\n' 'Multiplicity balance checks passed.'
