#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
repo=$PWD
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
sha256sum -c results/files.sha256
python3 -B check.py
python3 -B theory/cycles.py
cc -std=c11 -O2 -Wall -Wextra sat/check.c -o "$tmp/check"
cc -std=c11 -O2 -Wall -Wextra sat/trail.c -o "$tmp/trail"
bash tests/smoke.sh "$tmp"
for k in 1 2; do
    echo "Regenerating k=$k"
    python3 sat/generate.py "$k" "$tmp/k$k.cnf"
    xz -dc "proofs/k$k.lrat.xz" > "$tmp/k$k.lrat"
    (cd "$tmp" && sha256sum -c "$repo/results/k$k.sha256")
    python3 sat/audit.py "$k" "$tmp/k$k.cnf"
    "$tmp/check" "$tmp/k$k.cnf" "$tmp/k$k.lrat"
    "$tmp/trail" "$tmp/k$k.cnf" "$tmp/k$k.lrat"
    rm -- "$tmp/k$k.cnf" "$tmp/k$k.lrat"
done
