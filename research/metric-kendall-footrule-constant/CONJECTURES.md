# Open questions

None of the open statements here is proved. The notation is that of [proof.md](proof.md). In particular $`P=R/2`$.

## 1. Is 3/2 the right constant for every metric?

**We expect $`K\le\frac32R`$ for all metrics.** What is known:

* The best constant is between $`\frac32`$ and $`2.53`$ ([Theorem 1](proof.md)).
* It is $`\frac32`$ for ultrametrics, for points on a line, and for the class of networks with nonnegative resistance curvature ([proofs](special-classes.md)).
* It holds for every metric if no five items appear in fully reversed order, and for all lists of at most seven items. Both are proved on our [earlier page](../generalized-kendall-footrule/README.md), the second with exact certificates.
* For up to seven items linear programming in floating-point numbers gives the largest ratio over **all** metrics. It is 1 for three to five items and $`\frac76`$ for six and seven. These are numerical values.

**A stronger statement.** Section 1 of [special-classes.md](special-classes.md#1-a-sufficient-condition) proves, for every metric,

```math
K\le R+M,\qquad M=\sum_{i\ne j,\ C_{ij}>0}\frac{h_{ij}\,g_{ij}}{C_{ij}} .
```

If $`M\le P`$ always holds, then 3/2 follows. Numerical searches over metrics on up to nine items reached $`M/P=1`$ many times and never exceeded it. This is evidence and not a proof. Property (S), which gives $`M\le P`$ in the special classes, fails for many tree metrics.

## 2. Trees

Is $`K\le\frac32R`$ for all tree metrics? Lines are covered, trees with a branching point are not. We know no tree above 3/2.

## 3. Stars

In a star metric $`d(u,v)=a_u+a_v`$ for $`u\ne v`$. **This is the simplest open case.** Only the [case of two extreme kinds of items](special-classes.md#7-an-inequality-for-some-star-metrics) is settled.

There is a form without distances. Fix a permutation and item masses $`m_v`$. For numbers $`\varepsilon_v\in[-1,1]`$ let the *drop* at an item $`v`$ be the average of $`\varepsilon_{\text{earlier}}-\varepsilon_{\text{later}}`$ over all inverted pairs that contain $`v`$, weighted by the mass of the other item. Let $`t`$ be the largest number such that some choice of $`\varepsilon`$ has drop at least $`t`$ at every item. By linear programming duality the best constant for this permutation and these masses is $`1/t`$. So

> **3/2 holds for all star metrics exactly if $`t\ge\frac23`$ for all permutations and masses.**

For a cyclic shift of $`d`$ equal items, with very light items in all gaps, the computed value is $`t=d/(\frac32d-1)`$. This tends to $`\frac23`$, so $`\frac23`$ would be best possible. Searches from such starting points found nothing smaller than the shift of the same size.

## 4. How far can the present method go?

The largest value of the function in [proof.md, section 6](proof.md#6-the-inequality-in-six-variables) found numerically is about $`5.034`$, so this version stops near $`2.52`$. The largest true charge of a crossing pair that we met is $`4.957`$. A constant near $`\frac32`$ needs a new idea.

## 5. The table of distances held fixed

If the distances do not travel with the items when the permutation is inverted, and items may carry weights, the best constant for the averaged footrule $`F^*`$ of the 2010 paper is between $`3`$ and $`5.06`$. Whether the stated factor $`3`$ is correct in this reading is open. It is equivalent to question 1.

## Ideas that do not work

These statements would have been enough, but they are false.

* **Adding up layers.** A line metric or an ultrametric is a sum of zero/one costs. $`K`$ adds up over them, but $`R`$ is only at most the sum, see the example at the top of [special-classes.md](special-classes.md).
* **Counting the unpaid part position by position.** The bound $`M\le P`$ is a sum over places of the first list. The corresponding bound at a single place can fail, already when all distances are 1 or 2. A related choice for each place separately fails for a star with six items, one of them in the centre.
* **A single good path.** Read both lists at the same time, at speeds chosen so that the two prefix costs of one item $`k`$ always agree. For some $`k`$ the cost of this path could have been at most $`P`$. For a metric on five items the best of these paths costs $`\frac{2768}{2745}P`$.
* **Potentials from local counts.** In question 3 one can try to read off $`\varepsilon_v`$ from the numbers of inverted pairs above and below $`v`$. In numerical tests every rule of this kind that we tried had unbounded ratios.
