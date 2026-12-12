# Partial results on the rumor sequence conjecture

[Left to Solve A177356](https://lefttosolve.com/p/oeis-a177356) asks whether
every sequence defined by $z_{k+1}=b z_k \bmod (n+k+1)$ reaches zero, for
$b>1$, $n>0$ and arbitrary initial value. The full conjecture remains open in this work.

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

## Further checks

* [RumorDichotomy.lean](RumorDichotomy.lean) proves two necessary alternatives
  for a binary counterexample in terms of integer residual paths. The comments
  explain the interpretation in terms of sums of distinct $i/2^i$.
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
lean RumorRuns.lean
lean RumorDichotomy.lean
lean -j1 Rumor1024.lean
g++ -O3 -std=c++17 -fopenmp RumorSweep.cpp -o sweep
./sweep
```
