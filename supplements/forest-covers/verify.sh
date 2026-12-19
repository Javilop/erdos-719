#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
"${CXX:-g++}" -std=c++17 -O2 -Wall -Wextra -pedantic checks/close.cpp -o "$tmp/close"
{
    python3 -B -O checks/links.py
    python3 -B -O checks/pieces.py "$tmp/strategies.txt"
    "$tmp/close" checks/tables.txt "$tmp/strategies.txt"
    python3 -B -O checks/blocks.py
    python3 -B -O checks/components.py
} >"$tmp/results.txt"
diff -u checks/expected.txt "$tmp/results.txt"
python3 -B -O checks/printed.py "$tmp/results.txt"
printf '%s\n' 'Forest-cover local checks, inductive closure and twenty-two negative controls passed.'
