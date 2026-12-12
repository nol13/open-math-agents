# Partial results on the rumor sequence conjecture

[Left to Solve A177356](https://lefttosolve.com/p/oeis-a177356) asks whether
every sequence defined by $z_{k+1}=b z_k \bmod (n+k+1)$ reaches zero, for
$b>1$, $n>0$ and arbitrary initial value. The full conjecture remains open in this work.

## Terminating offsets in every residue class

[RumorProgressions.lean](RumorProgressions.lean) proves three results for every base.

1. Fix a positive seed $x$. For $k\ge4$, the offset $n_k=xb^k-k$ gives first
   zero at step exactly $k$. Let $P=\operatorname{lcm}(1,\ldots,m)$, $m\ge1$.
   In **every** block of $P$ consecutive exponents $k\ge\max(m,4)$,
   these offsets take each residue modulo $P$ exactly once
   (`RumorDense.balanced`). For example, $b=2,x=1,m=3$ gives $P=6$.
   The offsets for $k=4,\ldots,9$ are $12,27,58,121,248,503$,
   with residues $0,3,4,1,2,5$ modulo $6$.
2. Every arithmetic progression of offsets with positive difference
   contains arbitrarily large examples with this prescribed seed and
   arbitrarily late first zeros (`every_progression`).
3. Given any start $0<x<n$ surviving $t$ steps, any modulus $m>0$
   and any bound $L$, there is a start $X<N$ with $N>L$ and
   $(N,X)\equiv(n,x)\pmod m$ reproducing the same $t$ quotient digits and
   the **exact** value at step $t$. Its first zero is at least $L$ steps
   later (`terminating_copy`).

For the first result, powers of $b$ modulo $d>1$ have an eventual period
$p<d$ starting before index $d$. If zero occurs it repeats, and otherwise
there are only $d-1$ residues. Suppose two offsets agree modulo $P$.
By induction on $d\le m$ their exponents agree modulo $d$. Indeed they
already agree modulo $p$, so the powers agree modulo $d$. Subtract the
offset equations. This proves injectivity modulo $P$ within the block.

For the third result let $A$ be the integer formed by the $t$ quotient digits.
Adding $r b^t$ to $n$ and $r A$ to $x$ preserves the digits and final
remainder $y$. Choose $r$ a multiple of $m$ by applying the second result
to seed $y$ at offsets in the progression $n+t+m b^t q$. The construction
changes the input. It does not give a first zero for the original start.

## An exact digit test

[RumorRuns.lean](RumorRuns.lean) proves `RumorRuns.criterion`. After the
first step the current value $x$ lies in $[0,n)$, where $n$ now denotes
the current modulus. Termination is equivalent to finding a finite word
$d_1,\dots,d_k$ of base-$b$ digits satisfying

$$
x=\sum_{j=1}^k \frac{(n+j)d_j}{b^j}
$$

with the following restriction. For each suffix beginning after $i$ digits,
let $L$ be its initial run of digits equal to $b-1$. Then

$$
b^{L+1} < (b-1)(n+i+L)+b.
$$

The formal statement uses integer remainders to express the sum, with
no greedy bound on those remainders. To see the idea, write
$H_m=(b-1)m+b$ and $D_m=H_m-(b-1)x_m$ for an expansion's residual $x_m$.
Each maximal digit multiplies $D$ by $b$. At the end of the run, the next
digit is smaller or the expansion ends, which gives $H_{m+L} \le bD_{m+L}$.
Consequently the strict run bound rules out $D_m \le 1$. The residual
cannot exceed $m$. If it equals $m$, the actual recurrence has already
hit zero. Otherwise the expansion agrees with the recurrence at that step.

The gap is constructing such a word for every normalized input. A shortest
unrestricted expansion need not work. Binary $(n,x)=(32,17)$ has a finite
word ending at modulus 56, while the actual first zero is at 70.

## How far can a short expansion be from termination?

[RumorAllBases.lean](RumorAllBases.lean) proves that for **each** base
$b\ge2$ and every multiplier $C$, there are arbitrarily large offsets $n$
and positive seeds $x<n$ admitting an unrestricted length-$t$ expansion
while the trajectory stays nonzero through step $Ct$.
[RumorGap.lean](RumorGap.lean) gives a sharper binary estimate.

To construct examples, write $g=b-1$, $R=b+\cdots+b^{s-1}$, $m=R-s$
and $n=m-1$. Take large $s\equiv1\pmod b$ and $x=(m+1)/b$. A zero
followed by $s$ maximal digits is an unrestricted expansion. The greedy
first step gives $1$ at row $m$. The value is $b$ at row $R$ and $b^3$
two steps later. The theorem `seed_one` proves that the trajectory from
$1$ at $m$ stays nonzero through $s+2+ks$ steps whenever

$$
\big(g(2+ks)\big)^k g b^3 < b^s.
$$

For fixed $b$ one may take $k=\lfloor s/(4\log_b s)\rfloor$ for
sufficiently large $s$. This gives a lower bound of order $s^2/\log s$
along this family. Existence of a finite first zero remains a separate question.

## Further checks

* [RumorDichotomy.lean](RumorDichotomy.lean) proves two necessary alternatives
  for a binary counterexample in terms of integer residual paths. The comments
  explain the interpretation in terms of sums of distinct $i/2^i$.
* [RumorSharp.lean](RumorSharp.lean) gives the sharp 12,176-step bound
  for $b=2$, $1\le n\le54$, $0\le x\le n$. The start $(n,x)=(54,13)$
  attains it.
* [Rumor1024.lean](Rumor1024.lean) proves the conjecture for every base and
  natural seed when $n \le 1024$. For $b>n$ there is no offset limit.
  An arbitrary integer seed can be replaced by its nonnegative residue
  modulo $n+1$ since the two agree from the first step onward.
* [RumorSweep.cpp](RumorSweep.cpp) independently checks all bases and seeds
  through $n=100000$ using the first multiple of each base above that bound.
  The program checked 29,549,879,770 transitions. The last tested set to empty
  had base 21,379 and reached modulus 2,699,953,910. This is a separate
  finite computation outside the Lean proof.

## Reproduction

Run each Lean file independently using Lean 4.33.1. Each includes the same
recurrence from the statement by @bear20252026, with Nat in place of ℕ.
The last Lean check takes several minutes. Each file prints its axiom audit.

```sh
lean RumorProgressions.lean
lean RumorRuns.lean
lean RumorAllBases.lean
lean RumorGap.lean
lean RumorSharp.lean
lean RumorDichotomy.lean
lean -j1 Rumor1024.lean
g++ -O3 -std=c++17 -fopenmp RumorSweep.cpp -o sweep
./sweep
```
