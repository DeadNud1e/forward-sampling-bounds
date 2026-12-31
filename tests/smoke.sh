#!/usr/bin/env bash
# Called by reproduce.sh from the repository root.
set -euo pipefail
tmp=$1
python3 -B - <<'PY'
from check import N, charges, hitting_size

def reject(func, *args):
    try:
        func(*args)
    except ValueError:
        return
    raise RuntimeError(f"{func.__name__} accepted an invalid witness")

bad = bytearray(N // 2)
bad[1] = 2
reject(charges, bad, 16)
bad[1] = 15
reject(charges, bad, 15)
reject(hitting_size, bytes(N), 16)
PY
printf 'p cnf 1 2\n1 0\n-1 0\n' > "$tmp/t.cnf"
for checker in "$tmp/check" "$tmp/trail"; do
    printf '3 0 1 2 0\n' > "$tmp/t.lrat"
    "$checker" "$tmp/t.cnf" "$tmp/t.lrat" >/dev/null
    for line in '3 0 1 0' '3 0 3 0' '3 0 -1 2 0' '3 1 0 1 0'; do
        printf '%s\n' "$line" > "$tmp/t.lrat"
        if "$checker" "$tmp/t.cnf" "$tmp/t.lrat" 2>"$tmp/error"; then
            echo "Accepted an invalid proof" >&2
            exit 1
        fi
        grep -q '^REJECT:' "$tmp/error"
    done
done
echo "Smoke tests passed"
