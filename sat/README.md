# The two decision problems

[generate.py](generate.py) emits text DIMACS. A model represents a forward
scheme with at most the stated budget. For the lower bounds the critical
direction is that **every scheme within budget gives a model**.

| k | w | Budget | Variables | Clauses | Retained LRAT additions |
|---:|---:|---:|---:|---:|---:|
| 1 | 16 | 15422 | 1245184 | 17432384 | 71427 |
| 2 | 15 | 15423 | 1719348 | 12763972 | 153109 |

## Offsets and charges

For each 16-bit word $u$, introduce threshold bits $g(u,t)$ for
$1\le t<w$. Impose $g(u,t+1)\Rightarrow g(u,t)$. The true prefix
has length $f(u)$, so $g(u,t)$ means $f(u)\ge t$.
Treat thresholds 0 and $w$ as the constants true and false.

For each context $x$ with prefix $u$ and suffix $v$, impose
$g(u,t+1)\Rightarrow g(v,t)$ for $1\le t\le w-2$.
These implications say exactly that $f(v)\ge f(u)-1$.

Introduce a flag $y(x)$. When the flag is false require
$g(v,t)\Rightarrow g(u,t+1)$ for $0\le t<w$. This forces
$f(u)\ge f(v)+1$ and hence a zero jump. Every positive jump must
therefore be flagged. Conversely one can flag exactly the positive jumps.
No equivalence in the other direction is needed.

## Budgets

Every nonconstant rotation class has 17 contexts and requires at least
two charges, by the [rotation bound](../PAPER.md). The two constant
contexts always have jump one. They are omitted from the budget clauses.

- For k = 1, forbid every triple of flags within a class.
- For k = 2, count flags in each class in increasing word order. Four
  bits per prefix indicate thresholds 1 through 4. A flag forces the first
  bit, previous thresholds propagate, and a flag together with a previous
  threshold forces the next one. Forbid the final fourth bit. The final
  third bit implies the class exception bit. A prefix OR over exceptions
  forbids an exception when a previous one has already occurred.

Induction on the prefix length shows that each reached threshold must be
set. All these implications can be satisfied by setting exactly the reached
thresholds and the actual prefix ORs. Thus one extra charge is available
globally for k = 2.

## Why the anchor clauses preserve all valid schemes

On a nonconstant periodic input of period 17, write $P_i=i+f(u_i)$ for
the selected absolute position. Then $P_i\le P_{i+1}$ and
$P_{i+17}=P_i+17$. The number of distinct selected residues modulo 17
equals the number of positive jumps in a period. Indeed the distinct
values in $P_0,\dots,P_{17}$ number one more than the positive jumps.
Only the first and last distinct values coincide modulo 17. Removing
$P_{17}$ leaves the same residue set.

Each rotation names the residue at which it starts. If $f(u)=q$, force
a mark on the rotation of $x$ left by $q$. Forbid every triple of marks
in a class unless its exception bit is set. These clauses are redundant.
For a scheme within budget one can mark precisely the selected residues,
and the count just proved guarantees all these clauses. Conversely any
model already satisfies the charge budget by the flag constraints.

## Checking and provenance

From the repository root, the following checks the first instance.
Use k2 in the file names and pass 2 to the generator for the second.

```sh
python3 sat/generate.py 1 k1.cnf
xz -dc proofs/k1.lrat.xz > k1.lrat
sha256sum -c results/k1.sha256
python3 sat/audit.py 1 k1.cnf
cc -O2 -std=c11 sat/check.c -o check-lrat
./check-lrat k1.cnf k1.lrat
cc -O2 -std=c11 sat/trail.c -o check-trail
./check-trail k1.cnf k1.lrat
```

[audit.py](audit.py) reads the DIMACS file without importing the generator.
It reconstructs rotations, prefixes and suffixes by string slicing and
computes counter and exception IDs by block offsets. It checks each clause
in order, the header and the end of the file.

Both checkers support the supplied text LRAT proofs with positive hints (RUP).
[check.c](check.c) stores clauses in an arena and stamps false literals
by proof step. [trail.c](trail.c) reads clauses from streams, stores them
separately and rolls back assignments after each step. The latter accepts
only deletion-free proofs, so run it on the trimmed files.
To verify an addition, each checker assumes the clause false and follows the listed
earlier clauses, propagating units until contradiction. The final addition
must be empty. Neither checker is formally verified.
Other checkers must support gaps between clause IDs.

The original proofs were produced with CaDiCaL 3.1.0. To repeat the
search optionally, run the following commands separately. Exit status 20
means UNSAT. Solver builds and settings can change the trace.

```sh
cadical --lrat --no-binary k1.cnf k1.full.lrat
python3 sat/trim.py k1.full.lrat k1.trimmed.lrat
./check-lrat k1.cnf k1.trimmed.lrat
```

[trim.py](trim.py) retains only additions reachable from the empty clause
via hints, dropping deletion lines and preserving identifiers. Dropping
deletions leaves all the cited clauses available for propagation. Both
trimmed outputs were checked against the regenerated formulas and stored
with xz compression. [Checksums](../results/) cover compressed certificates,
witnesses, generated formulas and decoded certificates.
