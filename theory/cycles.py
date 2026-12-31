"""Exhaustively check the cycle partitions used for both hitting-set bounds."""
from itertools import chain


def cycle(period):
    return [(period * 2)[i:i+17] for i in range(len(period))]


def rotations():
    unseen = {format(i, "017b") for i in range(1 << 17)}
    while unseen:
        word = unseen.pop()
        orbit = set(cycle(word))
        unseen.difference_update(orbit)
        yield orbit


def lower_bound(cycles, w):
    words = list(chain.from_iterable(cycles))
    if len(words) != len(set(words)) or len(words) != (1 << 17):
        raise ValueError("Not a partition")
    # Each cycle is read periodically. The wrap-around edge matters.
    for group in cycles:
        for a, b in zip(group, group[1:] + group[:1]):
            if len(a) != 17 or a[1:] != b[:-1]:
                raise ValueError("Broken cycle")
    return sum((len(group) + w - 1) // w for group in cycles)


if __name__ == "__main__":
    rings = [cycle(next(iter(r))) if len(r) > 1 else list(r) for r in rotations()]
    removed = set(chain.from_iterable(cycle("0"*(17-i) + "1"*i) for i in range(1, 16)))
    retiled = [r for r in rings if r[0] not in removed]
    retiled.extend(cycle("0"*(16-i) + "1"*i) for i in range(1, 15))
    retiled.append(cycle("0"*16 + "1"*15))
    if (lower_bound(rings, 16), lower_bound(rings, 15),
            lower_bound(retiled, 15)) != (15422, 15422, 15423):
        raise ValueError("Unexpected lower bound")
    print("Verified cycle partitions: U >= 15422 (w=16), U >= 15423 (w=15)")
