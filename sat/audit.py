"""Compare every clause to a separate specification using binary strings."""
import argparse
from itertools import combinations


def audit(k, source):
    w = 17 - k
    words = [format(i, "016b") for i in range(65536)]
    contexts = [u + b for u in words for b in "01"]
    visited = set()
    rings = []
    for x in contexts:
        if x not in visited:
            orbit = sorted({x[i:] + x[:i] for i in range(len(x))})
            visited.update(orbit)
            if len(orbit) > 1:
                rings.append(orbit)

    flag_base = len(words) * (w - 1)
    counter_base = flag_base + len(contexts)
    block = 17 * 4 + 1 if k == 2 else 0
    prefix_base = counter_base + len(rings) * block
    mark_base = prefix_base + (len(rings) if k == 2 else 0)

    def g(u, t):
        return int(u, 2) * (w - 1) + t

    def flag(x):
        return flag_base + int(x, 2) + 1

    def mark(x):
        return mark_base + int(x, 2) + 1

    def exception(r):
        return counter_base + block * (r + 1)

    header = source.readline().split()
    if len(header) != 4 or header[:2] != ["p", "cnf"] or int(header[2]) != mark_base + len(contexts):
        raise ValueError("Bad header or variable count")
    count = 0

    def expect(*literals):
        nonlocal count
        count += 1
        if tuple(map(int, source.readline().split())) != (*literals, 0):
            raise ValueError(f"Mismatch at clause {count}, expected {literals}")

    for u in words:
        for t in range(1, w - 1):
            expect(-g(u, t + 1), g(u, t))
    for x in contexts:
        u, v = x[:-1], x[1:]
        for t in range(1, w - 1):
            expect(-g(u, t + 1), g(v, t))
        expect(flag(x), g(u, 1))
        for t in range(1, w - 1):
            expect(flag(x), -g(v, t), g(u, t + 1))
        expect(flag(x), -g(v, w - 1))

    if k == 1:
        for orbit in rings:
            for triple in combinations(orbit, 3):
                expect(*(-flag(x) for x in triple))
    else:
        def threshold(r, i, j):
            return counter_base + block * r + 4 * i + j

        for r, orbit in enumerate(rings):
            for i, x in enumerate(orbit):
                expect(-flag(x), threshold(r, i, 1))
                if i:
                    for j in range(1, 5):
                        expect(-threshold(r, i-1, j), threshold(r, i, j))
                        if j > 1:
                            expect(-flag(x), -threshold(r, i-1, j-1), threshold(r, i, j))
            expect(-threshold(r, 16, 4))
            expect(-threshold(r, 16, 3), exception(r))
        for r in range(len(rings)):
            p = prefix_base + r + 1
            expect(-exception(r), p)
            if r:
                expect(-(p-1), p)
                expect(-exception(r), -(p-1))

    for r, orbit in enumerate(rings):
        tail = (exception(r),) if k == 2 else ()
        for a, b, c in combinations(orbit, 3):
            expect(-mark(a), -mark(b), -mark(c), *tail)
    for x in contexts:
        if len(set(x)) == 1:
            continue
        for q in range(w):
            clause = [mark(x[q:] + x[:q])]
            if q > 0:
                clause.append(-g(x[:-1], q))
            if q < w - 1:
                clause.append(g(x[:-1], q + 1))
            expect(*clause)
    if count != int(header[3]) or source.readline():
        raise ValueError("Wrong clause count or trailing data")
    print(f"String specification matched all {count} clauses for k={k}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("k", type=int, choices=(1, 2))
    parser.add_argument("cnf")
    args = parser.parse_args()
    with open(args.cnf, encoding="ascii") as source:
        audit(args.k, source)
