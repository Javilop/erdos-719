#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
python3 -B -O checks/verify.py | diff -u checks/expected.txt -
printf '%s\n' 'Single-position checks and twelve negative controls passed.'
