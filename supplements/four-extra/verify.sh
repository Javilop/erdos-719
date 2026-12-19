#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
sha256sum -c SHA256SUMS
src=$PWD/checks
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
cd "$tmp"
mkdir build
for name in enumerate prune; do
    g++ -std=c++17 -O3 -Wall -Wextra -pedantic "$src/$name.cpp" -o "build/$name"
    "build/$name" | tee "$name.out"
    diff -u "$src/$name.out" "$name.out"
done
build/prune --relaxed >relaxed.out
diff -u "$src/relaxed.out" relaxed.out
tail -n 1 relaxed.out
for name in examples higher tables; do
    python3 -IEB "$src/$name.py" | tee "$name.out"
    diff -u "$src/$name.out" "$name.out"
done
echo 'All checks passed.'
