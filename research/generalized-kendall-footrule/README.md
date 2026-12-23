# How far apart are two rankings?

Two search engines return the same pages in different orders. Swapping near duplicates might matter less than swapping unrelated pages. Ravi Kumar and Sergei Vassilvitskii (WWW 2010) asked whether the cost of all pairs that change order, called **Kendall cost**, is always at most the **footrule**, a cost of moving the individual items.

**The answer depends on how the footrule counts a move.** With the printed prefix formula the answer is **no** under either reading of the inverse permutation. With the directed slot sum and unit weights the answer is **yes**, and the slot sum is at most four times Kendall cost. Four is best possible from four items on.

> **Checking status (22 December 2026)** — AI-generated, read by two AI referees, no human review. This describes the [printed-prefix results](proof.md). The first referee also found the [directed slot lower bound](slots.md). A second AI referee checked that proof and wrote the [upper bound](upper.md). The AI session building this page checked both slot proofs line by line and independently verified both bounds through seven items. **Re-checked on our other machine by a separate AI session** (also Claude): it read this version of all three proofs, ran its own programs, and found no error. Lean checks two prefix examples.

[Printed prefixes](proof.md) · [Directed slots](slots.md) · [Why four](upper.md) · [Prior work](PRIOR_WORK.md) · [Open questions](CONJECTURES.md) · [Lean](lean/faithfulness.md) · [First report](audit-opus/AUDIT.md) · [Second report](audit-slot/AUDIT.md)

## Two ways to count

Number items by their original ranks. Item $`i`$ ends at rank $`s(i)`$. A tuple gives **ranks by item**. Its inverse $`o=s^{-1}`$ lists **items by slot**. Let $`D_{ij}`$ be the distance between items. Distances are symmetric and nonnegative, vanish on the diagonal and obey the triangle inequality. All weights here are one.

**Kendall cost** charges each reversed pair once. Equation (8) gives

```math
K=\sum_{i<j,\ s(i)>s(j)}D_{ij}.
```

**Printed footrule.** For each item, total its distances to the items up to it in each order. Take the absolute difference. Gains and losses can cancel. Equations (9) and (10) give the forward sum $`R`$ and the average $`F`$.

```math
R(s)=\sum_i\left|\sum_{s(j)\le s(i)}D_{ij}-\sum_{j\le i}D_{ij}\right|,
\qquad F(s)=\frac{R(s)+R(s^{-1})}{2}.
```

For the inverse either keep the **labels fixed**, using the same table, or let the **data travel**, giving new label $`u`$ the data of item $`o(u)`$. In the latter case the prefixes trade places, so $`F=R`$. We always compare with forward $`K`$.

**Directed slot sum.** On the way from its old rank to its new rank, each item pays its distance to the final occupant of each slot it crosses. Count the starting slot, skip the destination and charge nothing for staying put. There is no inverse average.

```math
T(s)=\sum_i\sum_{x\in I_i}D_{i,o(x)},\qquad
I_i=\begin{cases}
[i,s(i))&i<s(i),\\
(s(i),i]&i>s(i),\\
\varnothing&i=s(i).
\end{cases}
```

On [slide 32](https://theory.stanford.edu/~sergei/slides/www10-metrics.pdf#page=32) the final order is $`(3,1,2,4)`$. Item 2 moves from slot 2 to slot 3. The drawing charges $`D_{21}`$ because item 1 ends in slot 2. The displayed formula charges $`D_{23}`$ because only item 3 joins its prefix. The [paper's §4.3](https://archives.iw3c2.org/www2010/proceedings/www/p571.pdf#page=6) spells out the rightward slot rule. We complete it by reflection for leftward moves. This is a reconstruction of the worked costs. The authors' intent is uncertain.

## Six items by hand

Take $`s=(6,3,2,5,4,1)`$. Distinct items of the same parity are distance 1 apart. Across parities the distance is 101. Seven reversed pairs cost 101 each and four cost 1 each. Thus $`K=711`$.

| Item | 1 | 2 | 3 | 4 | 5 | 6 | Total cost |
|---|---:|---:|---:|---:|---:|---:|---:|
| Printed prefix change, before taking magnitudes | 305 | 1 | −1 | 1 | −1 | −305 | 614 |
| Directed slot costs | 305 | 101 | 101 | 101 | 101 | 305 | 1014 |

Item 2 gains items 3 and 6 in its prefix and loses item 1. The change is $`101+1-101=1`$. Its one crossed slot ends up occupied by item 3, so the slot cost is 101. The permutation is its own inverse and swaps the parity classes. Both inverse readings preserve the totals.

The stars below indicate equations (11)–(12). In both printed sums replace $`D_{ij}`$ by $`a_i a_j D_{ij}`$, where $`a_i`$ combines item weight and a position factor. Here all $`a_i=1`$. [Section 1 and the conventions](proof.md#statement-and-conventions) give the coordinates.

For the footrule as printed in Definition 3, with symmetrization (10), **$`K^*=711>614=F^*`$** on six items. This holds whether or not the item data travel with the inverse permutation.

**Scope.** The paper uses two different footrules. The printed formulas (9) and (12) take the absolute value of a difference of prefix sums. Slide 32 of the authors' talk and the charging proof in §4.3 instead add up the distances from each item to the items in the slots it crosses. The two agree when all distances are equal, but not in general. Our counterexample is to the conjecture for the printed formula. It is not a counterexample for the slot version, where the same data give $`1014>711`$.

Here agreement at equal off-diagonal distances refers to unit weights. Then each forward cost is the common distance times $`\sum_i |s(i)-i|`$.

## What the bounds say

[Theorem 17 and the question after it](https://archives.iw3c2.org/www2010/proceedings/www/p571.pdf#page=6) concern factors three and one, respectively. The printed question is whether $`K^*\le F^*`$. The theorem states $`F^*/3\le K^*\le3F^*`$. We drop stars below when the weights are clear.

**Printed prefixes, either inverse.** For nonnegative effective weights let $`h`$ be the length of a longest decreasing subsequence of the rank tuple. Then $`2K\le(h-1)R`$. When $`h\le4`$, the best constant in $`K\le C R`$ is $`3/2`$. The examples swap the endpoints and successive interior pairs. They approach $`3/2`$ even at unit weights.

**Printed prefixes, fixed labels.** With arbitrary positive item weights and $`h\le4`$, the best constant in $`K\le C F`$ is 3. For unrestricted $`h`$, whether $`K\le3F`$ holds on this reading remains [open here](CONJECTURES.md). It is equivalent to $`K\le3R/2`$ for unit weights at all sizes. The latter holds through seven items by exact certificates and the bound above. For all sizes and every metric a [later page](../metric-kendall-footrule-constant/README.md) proves $`K\le2.53\,R`$, which gives $`K\le5.06\,F`$ on this reading.

In the opposite direction $`F^*/K^*`$ is unbounded under this convention, so the left side of Theorem 17 fails for the printed formula read this way. Four items suffice. Take the rotation $`(2,3,4,1)`$, unit weights, distance 1 among items 2, 3, 4 and distance 5 from item 1. Then $`K^*=7`$ and $`F^*=22>21`$. This reading is the literal one. It also reproduces the paper's own example of $`F^*=3K^*`$, which is the three-item case of a family with $`F^*=nK^*`$ if zero distances are allowed, as they are there. The paper is not consistent on this point, however. Section 4.2 states $`K^*(\sigma)=K^*(\sigma^{-1})`$, which requires the item data to travel with the inverse. Under that reading the left side is true for the printed formula, with the better constant 2, and the paper's tight example gives 2 instead of 3. The main six-item disproof works under both readings.

For the three-item example we infer $`D_{ab}=0`$ where the proceedings assign $`D_{bc}`$ two different values. This gives a pseudometric. The [Stanford copy](https://theory.stanford.edu/~sergei/papers/www10-metrics.pdf#page=6) omits the example. Its cost also agrees with directed slots, so it cannot distinguish the formulas. [Section 6](proof.md#6-printed-prefixes-in-the-opposite-direction) gives the calculation and positive-distance versions.

**Directed slots, unit weights.** For every metric or pseudometric,

```math
K\le T\le C_n K,\qquad C_2=2,\quad C_3=3,\quad C_n=4\quad(n\ge4).
```

All upper constants are best possible. With two items $`T=2K`$. From three items on the lower constant 1 is sharp too. With one item both costs vanish. For positive distances between distinct items and any change of order, $`K<T<4K`$.

For example, take $`(3,1,4,2)`$ with distance 1 within the pairs $`\{1,2\}`$ and $`\{3,4\}`$ and $`q`$ between pairs. Three inversions cost $`q+2`$. The slot payments total $`4q+2`$. At $`q=5`$ this gives $`22>3\cdot7`$, and the ratio tends to 4 as $`q`$ grows. The [proof](upper.md) pays for rightward moves with at most two copies of each inversion. Reflection does the same for leftward moves.

## Credit

* Ravi Kumar and Sergei Vassilvitskii introduced the model and asked the question in [Generalized Distances between Rankings](https://doi.org/10.1145/1772690.1772749), WWW 2010, p. 576.
* **Ewa Zawiślak-Sprysak and Paweł Zawiślak** already warned in [2022](https://arxiv.org/abs/2211.16204) and [2025, p. 74](https://ord.pwr.edu.pl/assets/papers_archive/ord2025vol35no4_5.pdf#page=2) that some weights spoil metric properties. They gave no example or comparison of the two costs there.
* An earlier AI search for this project found the six items, the parity family and the limiting ratio $`3/2`$. The [prior-work search](PRIOR_WORK.md) found no earlier answer for these formulas. Coverage was incomplete, especially for the fixed-label ratios.

## What Lean checks and how to run the tests

Run `bash verify.sh` here. Python 3 with its standard library runs the exact checks. A C++17 compiler adds the referee's rational linear programs. Lean 4.33.1 needs a [formal-conjectures](https://github.com/google-deepmind/formal-conjectures) checkout with built Mathlib. Set `FC` to its location. The script reports skips and needs no network.

* [Lean](lean/faithfulness.md) checks the metric laws, six position coordinates, signed changes and $`711>614`$ for fixed-label prefixes. It also checks a separate five-item rotation with $`F=508>3\cdot104`$. The only axioms reported are `propext` and `Quot.sound`. The translation, travelling data, families, general inequalities, finite certificates and all slot results are outside Lean.
* [Prefix checks](checks/mutation_test.py) verify both examples, five family rows, 485 certificates and rejection of 17 corruptions. [Additional examples](checks/examples.py) cover the different conventions. [Independent path checks](checks/routes.py) cover all 5,913 permutations through seven items.
* The referee programs check the prefix certificates again, the slot proof's local inequalities and all 11,826 linear programs. [Reproduction details](checks/README.md) include the separate search programs.
