#!/usr/bin/env bash
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -f -- "$tmp/counts.txt" "$tmp/negative.txt"; rmdir -- "$tmp"' EXIT
python3 -B -O verify.py | tee "$tmp/counts.txt"
diff -u counts.txt "$tmp/counts.txt"
python3 -B -O verify.py --negative | tee "$tmp/negative.txt"
diff -u negative.txt "$tmp/negative.txt"
