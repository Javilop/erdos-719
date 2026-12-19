#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C
sha256sum -c SHA256SUMS
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
for test in prices independent tables geometry priority linear triangles; do
    python3 -IBO "checks/$test.py" > "$tmp/$test.out"
    diff -u "checks/$test.out" "$tmp/$test.out"
    printf '%s\n' "Reproduced $test.out"
    tail -n 3 "$tmp/$test.out"
done
