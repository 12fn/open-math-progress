# What remains open for the printed footrule?

Use $`K`$ for forward Kendall cost and $`R`$ for the [printed prefix sum](README.md#two-ways-to-count) before averaging. These questions concern complete permutations. The [directed slot bounds](slots.md) are proved separately.

## 1. Is three halves enough for printed prefixes?

For every permutation at unit effective weights and every item metric, is

```math
K\le \tfrac32 R
```

true? With travelling data $`F=R`$. With **fixed labels** and arbitrary nonnegative effective weights, this question is equivalent to the right side $`K\le3F`$ of Theorem 17 for printed prefixes, by [the reduction](proof.md#7-reduction-for-fixed-label-prefixes). The cancellation in Lemma 13 leaves a gap for prefixes. It does not decide the factor-three inequality.

The parity family forces at least $`3/2`$. For all permutations and metrics, $`K\le2.53\,R`$ is proved on a [later page](../metric-kendall-footrule-constant/README.md), which also proves $`K\le3R/2`$ for ultrametrics, points on a line and some other metrics. For the length $`h`$ of a longest decreasing subsequence, $`2K\le(h-1)R`$ proves the conjecture for $`h\le4`$. For unit weights through seven items, [485 certificates](checks/bounds.json) give $`8K\le9R`$ for all remaining permutations and every metric. A decreasing chain of length five or more forces the potential in the simple length argument to span at least four units, too much for that argument alone.

## 2. Would triangles on decreasing triples suffice?

Does the same printed-prefix bound hold for arbitrary symmetric nonnegative pair costs with zero diagonal if all triangle inequalities hold on each triple $`i<j<k`$ with $`s(i)>s(j)>s(k)`$? There are no further weight factors. Both the short-subsequence argument and the certificates use only these conditions. The certificates allow a potential to be adjusted by nonnegative multiples of triangle inequalities. We have no construction for arbitrary sizes. With the constant $`2.53`$ in place of $`3/2`$ the bound does hold under these conditions, since the [later proof](../metric-kendall-footrule-constant/proof.md) uses no other triangle inequalities.

A counterexample here might use costs that cannot extend to an item metric and leave question 1 open. Neither question asserts a minimum size for the failure of $`K\le F`$ with printed prefixes.
