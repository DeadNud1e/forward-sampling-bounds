"""Emit the two exact DIMACS instances in certificate order (Python 3.9+)."""
import argparse
from itertools import combinations
from pathlib import Path

C = 17
V = 1 << (C - 1)
N = 1 << C
# Fixed dimensions are cross-checked against the generated clauses.
DIMENSIONS = {1: (1245184, 17432384), 2: (1719348, 12763972)}


def rotate(x, q):
    return ((x << q) & (N - 1)) | (x >> (C - q))


def rings():
    """The two constant contexts already cost one each. All others have period 17."""
    seen = bytearray(N)
    for x in range(1, N - 1):
        if seen[x]:
            continue
        ring = sorted(rotate(x, i) for i in range(C))
        for r in ring:
            seen[r] = 1
        yield ring


def clauses(k):
    w = C - k
    ybase = V * (w - 1)

    def g(v, t):
        return v * (w - 1) + t  # f(v) >= t

    def y(x):
        return ybase + 1 + x  # flag a charge

    for v in range(V):
        for t in range(1, w - 1):
            yield -g(v, t + 1), g(v, t)
    for x in range(N):
        u, v = x >> 1, x % V
        for t in range(1, w - 1):
            yield -g(u, t + 1), g(v, t)
        yield y(x), g(u, 1)
        for t in range(1, w - 1):
            yield y(x), -g(v, t), g(u, t + 1)
        yield y(x), -g(v, w - 1)

    nv = ybase + N
    extra = []
    for ring in rings():
        if k == 1:
            for a, b, d in combinations(ring, 3):
                yield -y(a), -y(b), -y(d)
            continue

        # A prefix with j flags forces its j-th counter (1 <= j <= 4).
        for i, x in enumerate(ring):
            nv += 4
            yield -y(x), nv - 3
            if i:
                for s in range(nv - 3, nv + 1):
                    yield -(s - 4), s
                    if s != nv - 3:
                        yield -y(x), -(s - 5), s
        yield (-nv,)  # forbid a fourth flag
        nv += 1
        extra.append(nv)
        yield -(nv - 2), nv  # three flags require this ring's exception

    # At most one exceptional ring.
    prev = None
    for e in extra:
        nv += 1
        yield -e, nv
        if prev is not None:
            yield -prev, nv
            yield -e, -prev
        prev = nv

    # Redundant anchor constraints. Each rotation indexes its first position.
    def mark(r):
        return nv + 1 + r

    for i, ring in enumerate(rings()):
        exception = (extra[i],) if k == 2 else ()
        for a, b, d in combinations(ring, 3):
            yield (-mark(a), -mark(b), -mark(d)) + exception
    for x in range(1, N - 1):
        u = x >> 1
        for q in range(w):
            clause = [mark(rotate(x, q))]
            if q:
                clause.append(-g(u, q))
            if q + 1 < w:
                clause.append(g(u, q + 1))
            yield clause
    if nv + N != DIMENSIONS[k][0]:
        raise ValueError("Unexpected number of variables")


def generate(k, path):
    nv, count = DIMENSIONS[k]
    with path.open("w", encoding="ascii", newline="\n") as out:
        out.write(f"p cnf {nv} {count}\n")
        for n, clause in enumerate(clauses(k), 1):
            out.write(" ".join(map(str, clause)) + " 0\n")
    if n != count:
        raise ValueError(f"Expected {count} clauses, got {n}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("k", type=int, choices=(1, 2))
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    generate(args.k, args.output)
