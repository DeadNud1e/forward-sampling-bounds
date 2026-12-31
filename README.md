# A Counterexample to the Tightness Conjecture for Forward Sampling Schemes

**Sergei Shcherban** · [Research note](PAPER.md) · [Exact counts](results/optima.csv) · [SAT encoding](sat/README.md)

For a binary alphabet with **w = 16 and k = 1**, the minimum density of
a forward sampling scheme is **15423 / 131072**. The rotation bound is
15422 / 131072. The gap is one charged context.

This gives a computational counterexample to [Kille et al., Conjecture 1, §5.1](https://curiouscoding.nl/papers/sampling-lower-bound-preprint.pdf#page=10).
The conjecture predicts equality whenever k ≡ 1 (mod w). A minimum
universal hitting set attains the bound here, but no forward scheme does.

| Alphabet | w | k | Rotation bound R | Minimum hitting set U | Minimum forward charge count F |
|---|---:|---:|---:|---:|---:|
| Binary | 16 | 1 | 15422 | 15422 | 15423 |
| Binary | 15 | 2 | 15422 | 15423 | 15424 |

Both rows use all 131072 binary contexts of length 17. Divide F by
131072 for the optimal density under independent uniform letters.
The second row illustrates the two separate gaps, from R to U and from U to F.
Only the first row falls under the conjecture.

## Reproduce the results

From the repository root on 64-bit Linux, run the following commands.

```sh
python3 check.py           # exhaustive upper bounds from the four witnesses
python3 theory/cycles.py   # lower bounds on U from disjoint cycles
bash reproduce.sh          # both checks above plus SAT certificates and smoke tests
```

The first two commands need only Python 3.9+ with its standard library.
The full check also needs Bash, a C11 compiler named cc, xz and sha256sum.
Allow about 2 GiB of memory and 1 GiB of temporary disk space.
The bundled certificates total about 15 MiB. Verification runs offline and
regenerates the large DIMACS files locally, one at a time.

Expect a full clause match and two checker confirmations for each row.
The proofs contain 71427 and 153109 steps, respectively.
The first rules out F ≤ 15422 for w = 16. The second rules out F ≤ 15423
for w = 15. Checking the witnesses alone proves only upper bounds.

## What is verified

- [The note](PAPER.md) gives the reduction, a counting argument and the limits of the claims.
- [The witness checker](check.py) reads complete lookup tables. No search heuristic is needed.
- [A second specification](sat/audit.py) uses binary strings to check every clause emitted by the [integer-based generator](sat/generate.py).
- Two C implementations check each LRAT proof independently. One uses [timestamps](sat/check.c), the other an [assignment trail](sat/trail.c). Both check the same reduction and proof files.
- [The Lean development](lean/) proves general lower bounds for hitting sets and forward schemes. It does **not** certify the SAT reduction or the two UNSAT results.

The optional Lean build uses Lean and Mathlib v4.37.1. With Elan installed,
run the commands below. Initial dependency downloads can be large.

```sh
cd lean
lake exe cache get
lake build
lake env lean Check.lean
```

## Status and reuse

This is an independent research note, released for review. Claude and
ChatGPT/Codex assisted with exploration, proofs, implementation, checks
and writing. No external peer review is claimed.

See [CITATION.cff](CITATION.cff) for citation metadata. Copyright © 2026
Sergei Shcherban. Code, scripts and Lean sources use the [MIT License](LICENSE-MIT).
The research text, results, witnesses and certificates use
[CC BY 4.0](LICENSE-CC-BY-4.0). Third-party dependencies retain their own licenses.
