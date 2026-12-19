#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
c++ -std=c++20 -Wall -Wextra -pedantic -O3 checks/geometry.cpp -o "$build/geometry"
"$build/geometry" >"$build/cpp.txt"
python3 -B -O checks/robust.py >"$build/python.txt"
diff -u "$build/cpp.txt" "$build/python.txt"
{
    cat "$build/cpp.txt"
    for mode in '3' '4 no_completion'; do
        read -r -a args <<< "$mode"
        if "$build/geometry" "${args[@]}" >"$build/negative.txt"; then
            echo "unexpected acceptance of $mode" >&2
            exit 1
        else
            test "$?" -eq 2
        fi
        grep -qx 'unverified local case' "$build/negative.txt"
        echo "rejected $mode"
    done
    python3 -B -O checks/examples.py
    python3 -B -O checks/profiles.py
} >"$build/reproduced.txt"
diff -u counts.txt "$build/reproduced.txt"
cat "$build/reproduced.txt"
