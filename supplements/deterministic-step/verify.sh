#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
compiler=${CXX:-c++}
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
opts=(-std=c++20 -O3 -Wall -Wextra -Wpedantic)
if [[ ${SANITIZE:-0} == 1 ]]; then
    opts+=(-fsanitize=undefined -fno-sanitize-recover=all)
fi
python3 -B -c 'import sys; sys.exit(0 if __debug__ and sys.version_info >= (3,10) else "Use Python 3.10+ without -O")'
"$compiler" "${opts[@]}" checks/local.cpp -o "$tmp/local"
(
    cd checks
    {
        "$tmp/local"
        python3 -B geometry.py
        python3 -B charges.py
    } | diff -u expected.txt -
    python3 -B large_review.py | diff -u independent.txt -
    python3 -B reciprocal.py | diff -u reciprocal.txt -
    {
        python3 -B deterministic_paths.py
        python3 -B deterministic_rows.py
    } | diff -u deterministic.txt -
)
echo 'Both incidence computations and the checks of repairs, paths and contacts passed.'
if [[ ${CHECK_LEAN:-0} == 1 ]]; then
    export LEAN_NUM_THREADS=1
    lean -j 1 lean/Repair.lean | diff -u checks/axioms.txt -
    echo 'Lean checked the finite coordinates of the first repair.'
fi
