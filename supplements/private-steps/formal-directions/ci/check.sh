#!/usr/bin/env bash
# Run from formal-directions/ after lake build.
set -euo pipefail
export LEAN_NUM_THREADS=1
LEAN_PATH="$(lake env printenv LEAN_PATH)"
test -n "$LEAN_PATH"
export LEAN_PATH
mkdir -p logs
{
  python3 -B controls.py
  python3 -B separation.py
  python3 -B two_step.py
} 2>&1 | tee logs/cases.txt
python3 -B -u verify.py 2>&1 | tee logs/axioms-and-controls.txt
leanchecker -v --fresh PrivateDirections 2>&1 | tee logs/kernel-PrivateDirections.txt
grep -Fxq 'replaying PrivateDirections with --fresh' logs/kernel-PrivateDirections.txt
echo 'Fresh replay of PrivateDirections including imports passed.'
