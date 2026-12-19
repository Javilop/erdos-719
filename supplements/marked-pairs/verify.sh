#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C
sha256sum -c SHA256SUMS
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
for test in marks local budget independent tables; do
    python3 -IBO "checks/$test.py" "$tmp" | tee "$tmp/$test.out"
    diff -u "checks/$test.out" "$tmp/$test.out"
done
