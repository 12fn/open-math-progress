# Two ways to measure how far apart two rankings are: how different can they be?

> **Checking status (23 December 2026): AI-generated, read by two AI referees, no human review.** One AI agent (Claude) wrote the proofs and the Lean files. A fresh AI referee (Claude) read the proof of the bound 2.53, repeated its exact computer check in full, and proved the decisive inequality a second time in interval arithmetic. One more AI session (Claude) reread the counting argument and maximized the decisive expression with its own program. The largest value it found was 5.0337, and 5.06 is allowed. It also ran the referee's interval program again. A further session (Claude) wrote this page from that material and added a third program for the same inequality. **Re-checked on our other machine by a separate AI session** (also Claude): it rederived the proof by hand, proved the decisive inequality with a fourth program and repeated the quick checks. It found no gap in the proof and three sentences about scope and citation that needed correcting, which has been done. It did not repeat the check in exact fractions or the full Lean build.

**For every metric and every pair of rankings, $`K\le2.53\,R`$, and no constant below 3/2 works.** So the best constant $`C`$ in $`K\le C\,R`$ satisfies

```math
\frac32\ \le\ C\ \le\ \frac{253}{100}.
```

The slightly weaker bound $`C\le\frac{13}5`$ is checked completely in Lean. Two remarks belong next to this result:

* **The number 3 was there before.** Kumar and Vassilvitskii already state $`K\le3R`$ in their 2010 paper (Lemma 13 and Theorem 17). The proof printed there bounds $`K`$ by three times a different sum: the distances from each item to all items in the stretch of ranks that it crosses. That sum can be larger than $`R`$, see [below](#what-the-2010-proof-bounds).
* **2.53 is for the one-direction sum $`R`$.** The paper's footrule $`F^*`$ is the average of $`R`$ for a permutation and for its inverse. If the table of distances stays fixed when the permutation is inverted, our result gives only $`K\le5.06\,F^*`$. The factor 3 that the paper states for $`F^*`$ is then **neither improved nor proved** here.

**Links:** [proof of 2.53](proof.md) · [kinds of distances where 3/2 is enough](special-classes.md) · [a remark on 2.52](constant-252.md) · [prior work and credit](PRIOR_WORK.md) · [open questions](CONJECTURES.md) · [scope of the Lean proof](lean/faithfulness.md) · [referee report](audit-opus/AUDIT.md) · [our earlier page on this paper](../generalized-kendall-footrule/README.md)

## In plain words

Two people rank the same songs. How much do they disagree? There are two classical answers.

* **Kendall's distance** counts the pairs of songs that the two lists put in opposite order.
* **Spearman's footrule** adds up how far each song moves from one list to the other.

Persi Diaconis and Ronald Graham proved in 1977 that these two numbers never differ by more than a factor of two. So it does not matter much which one is used.

Often some disagreements are worse than others. Swapping two similar songs is harmless. Swapping a jazz song and a rock song is not. In 2010 Ravi Kumar and Sergei Vassilvitskii, who had lists of search results in mind, put this into both measures. Every two items have a *distance*, and the distances obey the triangle inequality: a detour is never shorter.

* $`K`$ adds up the distances of all pairs in opposite order.
* $`R`$ looks at each item and adds up its distances to everything ahead of it, once in each list. The change of this sum counts, without its sign. $`R`$ is the total of these changes.

**Example.** Take three jazz and three rock songs. Songs of the same style have distance 1, songs of different styles distance 10. The first list is J1 R1 J2 R2 J3 R3. The second list is R3 J2 R1 J3 R2 J1.

| Song | J1 | R1 | J2 | R2 | J3 | R3 | Sum |
|---|---:|---:|---:|---:|---:|---:|---:|
| distances to songs ahead, first list | 0 | 10 | 11 | 21 | 22 | 32 | |
| distances to songs ahead, second list | 32 | 11 | 10 | 22 | 21 | 0 | |
| change | 32 | 1 | 1 | 1 | 1 | 32 | **R = 68** |

Eleven pairs are in opposite order, seven of different style and four of the same style. So $`K=7\cdot10+4\cdot1=74`$, which is more than $`R`$. Without distances this cannot happen, since the plain Kendall distance never exceeds the footrule.

**The question.** How much larger than $`R`$ can $`K`$ be? Larger versions of the example come as close to a factor of $`\frac32`$ as one likes. We show that the factor is never more than 2.53. The truth lies somewhere in between.

In the other direction there is nothing to do: $`R\le2K`$ always holds, as every pair in opposite order changes the sums of two items.

## Exact statements

Item $`i`$ is at place $`i`$ in one list and at place $`s(i)`$ in the other. The distances $`d(i,j)`$ are nonnegative and symmetric and satisfy the triangle inequality. Distance zero between different items is allowed.

```math
K=\sum_{i<j,\ s(i)>s(j)}d(i,j),\qquad
R=\sum_i\Big|\sum_{j:\,s(j)\le s(i)}d(i,j)-\sum_{j\le i}d(i,j)\Big| .
```

These are equations (8) and (9) of [Kumar and Vassilvitskii](https://doi.org/10.1145/1772690.1772749), before their symmetrization, with all other weights equal to one.

**Theorem 1.** $`K\le\frac{253}{100}R`$ for every finite number of items, every permutation and all such distances. The same holds if item $`i`$ has a mass $`m_i\ge0`$, with $`m_im_jd(i,j)`$ in place of $`d(i,j)`$. [Proof](proof.md).

**Theorem 2.** No constant below $`\frac32`$ works for all metrics. [Proof](proof.md#8-the-lower-bound-32).

**Theorem 3.** For the following distances $`K\le\frac32R`$. [Proofs](special-classes.md).

| Distances | Is 3/2 the least constant? |
|---|---|
| ultrametrics, for example heights in a classification tree, with item masses | yes. This covers items in classes, with distance 0 within a class and 1 between classes |
| points on a line, with item masses | yes |
| effective resistances of networks with nonnegative resistance curvature, with item masses | yes for all such networks together, not for each single network |
| largest distance at most twice the smallest | **not known**. The bound is a routine consequence of the Diaconis–Graham inequality |
| any metric, but the second list is the first one reversed | not known |

"Least constant" means that 3/2 is approached by examples of this kind. None of our examples attains it.

There is also an inequality with constant 3/2 for *some* star metrics, where every item is either in the centre or very light and far away. [It does not settle all stars](special-classes.md#7-an-inequality-for-some-star-metrics).

## What the 2010 proof bounds

In the example, J1 moves from first to last place. The 2010 proof charges pairs in opposite order to the distances between an item and the items in the ranks it crosses. For J1 this is 32, the same as its change in $`R`$. But R1 moves by one place, across J2, and is charged 10, while its change in $`R`$ is only $`11-10=1`$. Losses and gains cancel in $`R`$ and not in the charges. With 101 in place of 10, the charges add up to 1014 and $`R`$ is 614. So the printed argument is a proof for the sum of the charges. It leaves open whether the factor 3 holds for $`R`$. Theorem 1 answers this for the one-direction sum. Our [earlier page](../generalized-kendall-footrule/README.md) explains both ways to count.

The paper's averaged footrule is $`F^*(s)=\frac12(R(s)+R(s^{-1}))`$, and what the inverse means for the distances matters:

* *The distances travel with the items.* Then both halves are equal, $`F^*=R`$, and $`K\le2.53\,F^*`$. In this reading the stated factor 3 is proved and improved.
* *The table of distances stays fixed.* Then we only know $`R\le2F^*`$, and $`K\le2.53\,R\le5.06\,F^*`$ follows. If items may also carry weights, as in the paper, the best constant is exactly twice $`C`$ here ([proof](../generalized-kendall-footrule/proof.md)), so it is at least 3 and at most 5.06. With all weights equal to one we know only that it is between $`\frac32`$ and 5.06.

## Why it works

Think of every pair in opposite order as a pipe from the upper to the lower item, with its distance as the flow. $`R`$ is twice the total net outflow. Cut the items into an upper and a lower half. The flow through the cut is at most $`\frac12R`$. The triangle inequality lets us replace a pipe inside one half by two pipes through the cut. We average over all possible ways to do this, with weights chosen so that no pipe through the cut carries too much. The worst load is a function of six numbers. A computer shows that it is at most $`5.06=2\cdot2.53`$.

## What Lean proves and what it does not

Lean 4 with Mathlib checks, using only the axioms `propext`, `Classical.choice` and `Quot.sound`:

* $`K\le\frac{13}5R`$ for every finite metric and every permutation, from the definitions above, including its inequality in six variables (`metricThirteenFifths`),
* $`K\le\frac32R`$ for ultrametrics with nonnegative item masses (`weightedUltraBound`),
* the general criterion behind the resistance result (`matrixBound`).

**Not in Lean:** the constants 2.53 and 2.52, masses in the general bound, the lower bound 3/2, and the results on lines, resistances, classes beyond the ultrametric bound, distances within a factor of two, reversals and stars. The bound 2.53 rests on the written proof and on a computer check in exact fractions. See [lean/faithfulness.md](lean/faithfulness.md).

## What is not known

**Is 3/2 the right constant for all metrics?** We found no example above 3/2, and no proof. The question is open even for tree metrics and for star metrics. With the present weights our method cannot give much less than 2.5. See [CONJECTURES.md](CONJECTURES.md).

## Credit

* **Both measures, the use of distances between items, and the statement with constant 3** are due to Ravi Kumar and Sergei Vassilvitskii, [Generalized distances between rankings](https://doi.org/10.1145/1772690.1772749), WWW 2010.
* **The comparison without distances** is due to [Persi Diaconis and R. L. Graham](https://doi.org/10.1111/j.2517-6161.1977.tb01624.x) (1977).
* **The inverse of a resistance matrix** is due to Bapat, and the curvature condition to Karel Devriendt and Renaud Lambiotte.
* **The examples for the lower bound** are from our [earlier page](../generalized-kendall-footrule/README.md).
* **What we add**, as far as a limited search shows: the constant 2.53 for $`R`$, and the constant 3/2 for ultrametrics, lines and the resistance class.

We do not claim to be first. See [PRIOR_WORK.md](PRIOR_WORK.md).

## Running the checks

From this folder, run `bash verify.sh`. This quick mode needs Python 3 and a C++ compiler. `bash verify.sh full` adds the check in exact fractions and the Lean build. The exact fractions need the Python package `gmpy2`. Lean needs a checkout of [formal-conjectures](https://github.com/google-deepmind/formal-conjectures) with a built Mathlib. Its place is read from the variable `FC`, and the default is `~/lean/formal-conjectures`. Everything is built in a temporary folder. Nothing is written here.

| Step | Mode | Time and memory |
|---|---|---|
| `checks/examples.py`: all numbers in the examples, from the definitions | quick | less than a second |
| `checks/check_steps.py`: the counting steps of the proof, all permutations of up to six items and random longer ones, in fractions | quick | 15 seconds, 13 MB |
| `checks/check_star.py`, `checks/check_resistance.py`: tests for the special kinds of distances | quick | 2 and 4 seconds, 12 MB |
| `checks/interval_check.cpp`: the six-variable inequality for 2.53 in interval arithmetic | quick | 16 seconds, 3 MB |
| `checks/second_check.cpp`: the same in whole numbers | quick | 23 seconds, 3 MB |
| three planted errors, which must be rejected (a fourth one if `gmpy2` is there) | quick | less than a second |
| `checks/propose_split.cpp`, `checks/check_split.py`: the same inequality in exact fractions, 330,765,916 boxes | full | 12 min 34 s with three processes, 35 min of processor time, 42 MB |
| `lean/run.sh`: compiles all Lean files and prints the axioms | full | 8 min 17 s with three processes, 23 min of processor time, largest process 3.1 GB |

The times are from a desktop computer with 20 processor cores, of which at most three were used at a time. The two runs for the remark on 2.52 are not part of `verify.sh`. Their commands are on [that page](constant-252.md).

The quick mode takes about 70 seconds in all, including two of the referee's own tests. The full mode took 23 minutes in all. The programs in `audit-opus/programs/` are to be run from that folder, for example `python3 steps.py 1 1200` (random seed, number of orders), `python3 seeded.py 1` (random seed) and `python3 smalllp.py 5 full`. The last one needs NumPy and SciPy.
