#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
root=$PWD
compiler=${CXX:-c++}
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
opts=(-std=c++20 -O3 -Wall -Wextra -Wpedantic)
if [[ ${SANITIZE:-0} == 1 ]]; then
    opts+=(-fsanitize=undefined -fno-sanitize-recover=all)
fi
python3 -B -c 'import sys; sys.exit(0 if __debug__ and sys.version_info >= (3,10) else "Use Python 3.10+ without -O")'

(
    cd three/checks
    {
        python3 -B requests.py
        python3 -B exchanges.py
        python3 -B separation.py
    } | diff -u expected.txt -
    python3 -B triple_single.py | diff -u independent.txt -
)
echo 'Rank three passed. Both overlap calculations agree and the separation example was verified.'

"$compiler" "${opts[@]}" four/checks/verify.cpp -o "$tmp/four"
(
    cd four/checks
    {
        "$tmp/four"
        python3 -B one_pair.py
        python3 -B two_pairs.py
        python3 -B directions.py
        python3 -B separation.py
    } | diff -u expected.txt -
)
echo 'Rank four passed. No final obstruction survived among 18256728 assignments.'
"$compiler" "${opts[@]}" four/alternate/export.cpp -o "$tmp/export"
"$compiler" "${opts[@]}" four/alternate/alternate.cpp -o "$tmp/recheck"
(
    cd "$tmp"
    "$tmp/export" | diff -u "$root/four/alternate/export.txt" -
    diff -u "$root/four/alternate/chosen.in" chosen.in
    "$tmp/recheck" | diff -u "$root/four/alternate/alternate.out" -
    python3 -B "$root/four/alternate/listcheck.py" | diff -u "$root/four/alternate/listcheck.out" -
)
echo 'The second rank-four computation reproduced the local orbit and overlap counts.'

"$compiler" "${opts[@]}" large/checks/local.cpp -o "$tmp/large"
(
    cd large/checks
    {
        "$tmp/large"
        python3 -B geometry.py
        python3 -B charges.py
    } | diff -u expected.txt -
    python3 -B large_review.py | diff -u independent.txt -
    python3 -B reciprocal.py | diff -u reciprocal.txt -
    python3 -B probabilities.py | diff -u probabilities.txt -
)
echo 'Large ranks passed. Both incidence computations, exchange checks and probability bounds were verified.'

if [[ ${CHECK_LEAN:-0} == 1 ]]; then
    export LEAN_NUM_THREADS=1
    (
        cd three
        lean -j 1 lean/Separation.lean | diff -u checks/axioms.txt -
    )
    (
        cd large
        lean -j 1 lean/Repair.lean | diff -u checks/axioms.txt -
    )
    echo 'Lean checked the example in Part A and the specified repair calculation in Part C.'
fi
