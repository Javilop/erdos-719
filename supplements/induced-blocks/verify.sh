#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 -B checks/verify.py | diff -u checks/counts.txt -
python3 -B checks/examples.py | diff -u checks/examples.txt -
printf '%s\n' 'Selection lemma, exceptional packing, examples and negative controls passed.'
