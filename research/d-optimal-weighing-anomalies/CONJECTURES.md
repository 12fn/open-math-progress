# Open questions

Nothing on this page is proved, unless it says so.

## 1. Is there an anomaly with at least two blocks in every dimension?

Theorem 1 gives one with $`t=1`$ for every $`n=4p-1\ge7`$. The example of the 2006 paper has $`t=2`$. We have $`t\ge2`$ only for $`n=7`$, $`n=11`$, $`n=10\cdot2^k-1`$ with $`k\ge16`$, and [$`n=1279`$](further-cases.md#a-a-complete-plan-with-three-blocks).

One natural approach fails. Adding symmetric Hadamard designs to the plan of Theorem 1 does not give the inequality we would need for $`t\ge2`$, because $`\log(1+x/t)>x/(t+x)\ge2x/(t+x)^2`$ for $`x>0`$ and $`t\ge2`$. This only says that this simple argument does not work.

## 2. How fast does T(n) grow?

Along one sequence $`T(n)`$ is at least about $`n/250`$. The upper bound is exponential in $`n\log n`$. Nothing here suggests that growth is linear in every dimension.

## 3. Does the pentagon construction work for smaller sizes?

Theorem 2 assumes $`h=2^k`$ with $`k\ge16`$. In floating point, the referee found that the comparison of determinants behind it also holds for $`h=256,512,\ldots,8192`$ and every $`1\le t\le h/32`$. This is **not proved**. It also does not say that a weighing plan exists in each case. The bound on $`k`$ seems to come from the constants in the proof.

## 4. Eleven objects with one block

At $`t=1`$ the remainders $`r=2`$ and $`r=3`$ (13 and 14 weighings) are undecided here. A heuristic search reached the formula's values, 8503056 and 18225000, and nothing larger. The case $`r=2`$ may already be settled by the 1998 paper named in [PRIOR_WORK.md](PRIOR_WORK.md).

## 5. What are the best plans where the formula fails?

The plans in [binary.json](checks/binary.json) beat the formula. We do not know which of them are best.

## 6. Other numbers of objects

For other classes of $`n`$ modulo 4 the question of anomalies is not addressed here.

## 7. The remaining cases of the formula

The 2006 paper leaves open $`r=n-10`$, $`n-11`$, $`n-14`$ and $`n-15`$ in general. We settle [six pairs](six-optima/README.md), and [three more](further-cases.md#b-three-more-pairs) with a weaker status. For $`r=n-10`$ and $`p\ge16`$, and for $`r=n-11`$ and $`p\ge7`$, the problem is the same as finding the trace-minimal cubic bipartite graph on $`2p`$ or $`4p`$ vertices. It is not known here from which $`t`$ on the formulas are exact.

# Notes on the graphs

The six polynomial claims are settled by the proof. The notes below concern graphs outside the certified orders. The first records a pattern that fails, and the second is an unproved extrapolation. Neither is used in the proof.

## Eighth-trace uniqueness — fails at order 42

Uniqueness at the eighth trace does not persist. A referee enumeration at $`v=42`$ finds 2510 classes, of which 13 attain the minimum $`c_8=56`$. Orders 34 through 40 are therefore not evidence of a pattern. No claim is made for $`v=44`$.

Here the classes are cubic bipartite graphs on $`v`$ vertices with no cycle shorter than eight, and $`c_8`$ is the number of eight-cycles. For orders 34 to 40:

| $`v`$ | Classes | Minimum $`c_8`$ | Runner-up $`c_8`$ | Automorphisms of the winner |
|---:|---:|---:|---:|---:|
| 34 | 1 | 78 | — | 24 |
| 36 | 3 | 72 | 76 | 36 |
| 38 | 10 | 66 | 68 | 24 |
| 40 | 101 | 55 | 56 | 20 |

## Symmetry — unproved

For every even $`v`$ from 42 through 56 admitting such graphs, we expect that at least one bipartite trace-minimal cubic graph has a symmetry other than the identity. The evidence is the last column above. At order 42 the referee's program finds a winner with 16 symmetries. This is thin evidence.
