#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
compiler=${CXX:-c++}
"$compiler" -std=c++20 -O2 -Wall -Wextra -Wpedantic checks/verify.cpp -o "$tmp/verify"
{
    "$tmp/verify"
    python3 -B checks/options.py
    python3 -B checks/one_pair.py
    python3 -B checks/two_pairs.py
    python3 -B checks/centers.py
    python3 -B checks/separation.py
    python3 -B checks/triangles.py
    python3 -B checks/replay.py
    python3 -B checks/triple_review.py
    python3 -B checks/unbounded.py
    python3 -B checks/tables.py
} | diff -u checks/expected.txt -
echo "All local tests, exchange checks and separation controls passed."
if [[ "${CHECK_LEAN:-0}" == 1 ]]; then
    LEAN_NUM_THREADS=1 lean -j 1 lean/TwoSteps.lean | diff -u checks/axioms.txt -
    echo "The Lean reachability lemmas and declared axiom dependencies passed."
fi
