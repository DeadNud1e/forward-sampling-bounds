"""Trim CaDiCaL's text LRAT files for these instances (positive hints only)."""
import argparse
import mmap
from pathlib import Path


def trim(proof, out):
    # Walk backwards from the last addition (the empty clause).
    # Keeping the original IDs avoids rewriting any hints.
    needed = set()
    lines = []
    end = len(proof)
    while end:
        start = proof.rfind(b"\n", 0, end - 1) + 1
        row = proof[start:end]
        offset = end
        end = start
        fields = row.split(None, 2)
        if not fields or fields[1] == b"d":
            continue
        cid = int(fields[0])
        if lines and cid not in needed:
            continue
        if not lines and fields[1] != b"0":
            raise ValueError("Expected a final empty clause")
        items = row.split()
        hints = items[items.index(b"0", 1) + 1:]
        if not hints or hints[-1] != b"0":
            raise ValueError("Unterminated hint list")
        for item in hints[:-1]:
            hint = int(item)
            if not 0 < hint < cid:
                raise ValueError("Expected positive hints to earlier clauses")
            needed.add(hint)
        lines.append((start, offset))
    if not lines:
        raise ValueError("Missing proof")
    for start, end in reversed(lines):
        out.write(proof[start:end])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("target", type=Path)
    args = parser.parse_args()
    with args.source.open("rb") as src, args.target.open("xb") as dst:
        with mmap.mmap(src.fileno(), 0, access=mmap.ACCESS_READ) as data:
            trim(data, dst)
