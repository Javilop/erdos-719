#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
{
    python3 -B -O checks/verify.py
    python3 -B -O checks/medium.py
} | diff -u checks/expected.txt -
printf '%s\n' 'Sparse-shadow certificates, finite cases and fifteen negative controls passed.'
