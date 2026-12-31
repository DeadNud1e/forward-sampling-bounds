# A Counterexample to the Tightness Conjecture for Forward Sampling Schemes

**Sergei Shcherban**

## 1. Statement

Kille et al. [1, §5.1, Conjecture 1] conjecture that a forward scheme
attains the rotation bound for every choice with $k \equiv 1 \pmod w$.

**Theorem (computer-assisted).** Over a binary alphabet, the exact minimum
number of charged contexts is 15423 for $(w,k)=(16,1)$ and 15424 for
$(15,2)$. The corresponding smallest universal hitting sets have sizes
15422 and 15423. Both rotation bounds equal 15422.

In particular, $1 \equiv 1 \pmod{16}$, yet the optimum exceeds the
conjectured value by $2^{-17}$ in density. This refutes the universal
statement. The result concerns deterministic forward schemes under the
uniform model. It gives no optimality claim for unrestricted local schemes
or empirical performance on genomic sequences.

## 2. Counting charges

Write $c=w+k$. A scheme maps every word of length $c-1$ to the offset
$f(u)\in\{0,\ldots,w-1\}$ of a selected k-mer. A length-$c$ context $x$
has prefix $u$ and suffix $v$ of length $c-1$. The change in the absolute
selected position is

$$J(x)=1+f(v)-f(u).$$

A scheme is forward if every jump is nonnegative. A context is charged if
its jump is positive. Each positive jump introduces exactly one new selected
position, since the selected positions never decrease. Under independent
uniform letters each context has probability $\sigma^{-c}$, so the limiting
expected density is the charge count divided by $\sigma^c$.

A universal hitting set meets every sequence of $w$ consecutive contexts
in every string. The charged contexts form such a set. Otherwise $w$ zero
jumps would decrease the offset by $w$, which is impossible. Write $U$ for
the smallest hitting-set size and $F$ for the smallest forward charge count.

## 3. Two lower bounds on hitting sets

Consider a periodic string whose $p$ contexts in one period are distinct.
Any hitting set selects at least $\lceil p/w\rceil$ of these contexts.
Indeed, consecutive hits on the circle must be at most $w$ steps apart.
A circle shorter than $w$ still needs a hit, since it repeats indefinitely.

Partition contexts into rotation classes. Each class forms such a circle.
Summing its contribution gives the rotation bound
$R=\sum_O \lceil |O|/w\rceil \le U \le F$.
Since 17 is prime, there are two singleton classes and
$(2^{17}-2)/17=7710$ classes of size 17. Both rows have
$R=2+2\cdot7710=15422$.

### A different partition for w = 15

Let $X_i$ be the rotations of $0^{17-i}1^i$. Replace the fifteen circles
$X_1,\ldots,X_{15}$ by the following periodic strings, reading length-17
contexts at every starting position.

- For $1\le i\le14$, repeat $0^{16-i}1^i$ with period 16.
- Repeat $0^{16}1^{15}$ with period 31.

To check the replacement, classify a rotation by its endpoints.
The circle of period 16 indexed by $i$ gives exactly the words of $X_i$
that start and end in zero and the words of $X_{i+1}$ that start and end
in one. Each such word occurs once, determined by the starting point in
the corresponding run. This accounts for all equal-endpoint words except
those of $X_{15}$ starting and ending in zero. There is exactly one such
word, $0 1^{15} 0$. The circle of period 31 gives that word and both
one-transition words of each $X_i$, $1\le i\le15$. These 31 words are
distinct. Thus the replacement preserves the partition.

The new circles require $14\lceil16/15\rceil+\lceil31/15\rceil=31$
hits instead of 30. Hence $U\ge15423$. The script
[cycles.py](theory/cycles.py) also checks the partition and all wrap-around
edges directly.

For a general alphabet of size $\sigma\ge2$, $w\ge2$, $k\ge1$ and
$k\not\equiv1\pmod w$, put $s=w\lceil c/w\rceil-c$. The accompanying
[Lean theorem](lean/MinimizersMathlib/Main.lean) `hitting_card_ge` proves

$$U\ \ge\ R+\binom{\sigma}{2}\left\lfloor\frac{c-1}{s+2}\right\rfloor.$$

Its [forward counterpart](lean/MinimizersMathlib/Scheme.lean) is
`scheme_charged_ge`. This improvement applies to the second row.
The first row requires a separate argument about forward schemes.

## 4. Upper bounds from explicit witnesses

[Each offset file](witnesses/) contains one hexadecimal digit per binary
word of length 16 in increasing unsigned order, most significant bit first.
Each membership file contains one bit per binary context of length 17
in the same order. Whitespace is ignored. The suffixes are `.hex` and
`.bits`, respectively.

[check.py](check.py) checks every offset and every jump, then counts the
positive jumps. For a membership table it starts with all unhit contexts
and performs $w-1$ rounds. At each round retain an unhit context if either
successor survived the previous round. Inductively the survivors after
$t-1$ rounds start an unhit path of $t$ contexts. The final set is empty.

The table sizes and costs give $U\le15422$, $F\le15423$ for the first
row and $U\le15423$, $F\le15424$ for the second. This proves both exact
values of $U$.

## 5. Lower bounds on forward schemes

For each row suppose a scheme has at most $U$ charges. On each nonconstant
rotation class it must pay at least two charges. The singleton classes
always cost one each. Hence all nonconstant classes must cost exactly two
for the first row. In the second row, at most one class may cost three
and the rest must cost two.

The [SAT reduction](sat/README.md) turns any such scheme into a satisfying
assignment, including the auxiliary anchor variables. The two supplied
proofs derive the empty clause from the respective formulas. Thus $F>U$
in both rows. Combined with the explicit schemes, this proves the theorem.

The computational part depends on the correctness of the encoding,
formula generation and proof checking. A [separate specification](sat/audit.py)
using binary strings matched all 17,432,384 and 12,763,972 clauses,
respectively. Two implementations of reverse unit propagation
([timestamps](sat/check.c) and [assignment trail](sat/trail.c)) each
verified both certificates. These checks can detect implementation errors.
They share the mathematical reduction, which remains subject to review.
The Lean results in Section 3 do not cover this step.

## Reference

[1] B. Kille, R. Groot Koerkamp, D. McAdams, A. Liu and T. J. Treangen.
[A near-tight lower bound on the density of forward sampling schemes](https://doi.org/10.1093/bioinformatics/btae736).
*Bioinformatics* 41(1), btae736 (2025).
[Extended version, §5.1](https://curiouscoding.nl/papers/sampling-lower-bound-preprint.pdf#page=10).
