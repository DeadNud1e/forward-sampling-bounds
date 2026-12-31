"""Exhaustively verify both upper bounds for each binary instance."""
from pathlib import Path

HERE = Path(__file__).resolve().parent / "witnesses"
N = 1 << 17


def read(name, alphabet, size):
    raw = "".join((HERE / name).read_text(encoding="ascii").split())
    if len(raw) != size or not set(raw) <= set(alphabet):
        raise ValueError(f"Invalid length or digit in {name}")
    return bytes(alphabet.index(ch) for ch in raw)


def charges(f, w):
    if len(f) != N // 2 or min(f) < 0 or max(f) >= w:
        raise ValueError("Invalid offset table")
    total = 0
    for x in range(N):
        jump = 1 + f[x & 65535] - f[x >> 1]
        if jump < 0:
            raise ValueError(f"Backward step at {x:017b}")
        total += jump > 0
    return total


def hitting_size(bits, w):
    if len(bits) != N or not set(bits) <= {0, 1}:
        raise ValueError("Invalid hitting set")
    # live[x] means some path of t unhit contexts starts with x.
    live = bytearray(1 - b for b in bits)
    for t in range(2, w + 1):
        live = bytearray(not b and (live[2*x % N] or live[(2*x+1) % N])
                         for x, b in enumerate(bits))
    if any(live):
        raise ValueError(f"An unhit path starts at {live.index(1):017b}")
    return sum(bits)


if __name__ == "__main__":
    for k in (1, 2):
        w = 17 - k
        f = read(f"k{k}.hex", "0123456789abcdef", N // 2)
        bits = read(f"k{k}.bits", "01", N)
        u, cost = hitting_size(bits, w), charges(f, w)
        if (u, cost) != (15421 + k, 15422 + k):
            raise ValueError(f"Unexpected witness costs {(u, cost)}")
        print(f"w={w}, k={k}: verified U <= {u}, F <= {cost}")
