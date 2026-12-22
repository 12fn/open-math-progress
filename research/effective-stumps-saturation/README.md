# How many distinct effective decision stumps survive?

> **Checking status (22 December 2026):** paper proof with a certified small table. Lean checks only the abstract matching step. Written by an AI agent (OpenAI GPT-6.3 Astra, via Codex), then attacked by a separate AI referee from another vendor (Anthropic Claude), which found no error and asked for more detail in two steps of the proof and for corrected credit, all applied. On our other machine a second AI referee (also Claude) found no mathematical error, and its own exhaustive search matched the values up to seven points. **No human expert has reviewed it.**

The question is due to Belanich and Ortiz ([Some Open Problems in Optimal AdaBoost and Decision Stumps](https://arxiv.org/abs/1505.06999), Problem 1). We use the precise version of Kudriashov ([Effective decision stumps](https://zenodo.org/records/24130061), convention T). There are $m$ labelled points and $d$ features, and each feature takes distinct values on the points. A stump cuts one feature between two neighbouring points with different labels and may predict either class on the left. Constant stumps are not allowed. Each stump has a set of points it gets wrong. Keep each such set once, and keep only those that do not strictly contain another. $Q_T(m,d)$ is the largest number that can remain, over all labels and features. We do not treat Kudriashov's other two conventions (all cuts, or added constants), tied feature values, or the number of stumps AdaBoost selects.

**We give the exact number of features needed to reach the ceiling for every sample size, the exact ceiling for even samples, and an exact recurrence for $`Q_T(m,d)`$ at every $`m\ge2`$, $`d\ge1`$.** The recurrence is a finite search and is only practical for small $`m`$. Our program completes $`m\le6`$ and did not finish $`m=7`$, $`d=4`$ in three minutes. A separate exhaustive search over features gives $`Q_T(7,d)=6,12,16,20,24,28,30,32,34`$ for $`d=1,\ldots,9`$. Closed formulas are proved for small budgets, for budgets at or above the ceiling cost, and for a longer range with odd $`m\ge17`$. Between these ranges a closed formula is still open. Proofs are in [proof.md](proof.md).

**What is new and what is not.** We believe that the feature counts for both parities, the forced family at the ceiling, the wider odd formula of §11, the general criterion for even samples in §10 and the reduction of stumps to a matching problem are new. The rest builds closely on known results. Kudriashov proved the odd ceiling, all values through $m=6$ and an exact enumeration recurrence of a different kind. The matching formula below is a theorem of Fleiner (1997) once the reduction is made. The numerical ceiling for even samples follows quickly from Kudriashov's lemma and Milner's theorem of 1968. See [PRIOR_WORK.md](PRIOR_WORK.md).

## The general answer

Require a proposed antichain $F$ of errors to survive. Forbid any transition whose good polarity would give a proper subset of a member of $F$. A directed graph on labeled subsets records exactly which consecutive transitions can occur. Test that each required error lies on a complete allowed path. Each error has two orientations, exchanged by order reversal.

Make an undirected graph on these $2|F|$ orientations. Join two vertices of different errors when the first can reach the reverse of the second in the directed graph. If the path test passes, the least feature count is
```math
|F|-\text{maximum matching size}.
```
This is the formula in Fleiner's proof of the theorem on covering a symmetric poset by symmetric chains (1997), repeated by Végh. Each edge joins two required occurrences into one path. Strict growth of prefixes rules out cycles of joins. Completing the paths through allowed transitions preserves every request. A variation of the allowed family gives the least cost for output **exactly** $F$.

Section 4 maximizes by including or excluding one error, deleting comparable candidates on inclusion and discarding requests whose minimum cost exceeds $d$. It suffices to try the $\lfloor m/2\rfloor$ nonconstant class sizes up to label exchange. The search runs over families of errors instead of feature orders. Testing one family takes time polynomial in $2^m$. The number of families can grow doubly exponentially in $m$, so this is an exact description and not a fast algorithm.

## Saturation

At the ceiling the labels must be as balanced as possible and the entire survivor family is forced. The table gives the least $d$ attaining the unrestricted ceiling.

| Sample size | Ceiling | First feature count |
|---|---|---|
| $2n+1$ | $\binom{2n+1}n-1$ | $\frac12\binom n{\lfloor n/2\rfloor}\binom{n+1}{\lceil n/2\rceil}$ |
| $2n$ | $\binom{2n}{n-1}$ | $\binom n{\lfloor(n-1)/2\rfloor}\binom n{\lfloor(n+1)/2\rfloor}$ |

The odd ceiling is due to Kudriashov, who also showed that the even value is reached and is exact for $m=4,6$, and found the first feature counts through $m=6$. New here are both general feature counts and the proof that the surviving family at the ceiling is forced. The second product is also [OEIS A378070](https://oeis.org/A378070), listed there without this meaning.

For odd samples write $`D_n`$ for the least number of features whose errors include every $`n`$-set except the smaller class, all surviving. Write $`B_n`$ for half the size of the largest group of these sets with the same number of mistakes on the smaller class. One feature can give at most two sets from a group, so $`D_n\ge B_n`$. In fact **$`D_n=B_n`$ exactly**. Represent each target by the smaller side of its cut. The layers now occur in alternating order from the two ends, with sizes increasing to the center. One class splits exactly in half there, making the disjointness graph bipartite. Perfect matching at the center and downward Hall matchings suffice. Every targeted error survives because all polarities have at least $`n`$ errors.

For even samples, the upper bound uses the fact that the opposite polarity of any surviving error strictly contains a survivor. The $n$-subsets of large survivors therefore contain no complementary pair, so any two of them intersect. Katona's 1964 shadow theorem then says that this family has at least as many $(n-1)$-subsets as members. A shorter route to the number alone is that the complements of the survivors form an intersecting antichain, whose size Milner bounded in 1968. Our longer argument also identifies the family. Sections 8–9 prove sharpness and the threshold.

## Intermediate budgets

* Sections 5–6 and 9 give the exact maximum at every budget for the specified middle level under balanced labels. Section 10 determines exactly when $d(m-1)$ distinct errors survive. For odd samples Kudriashov proved that $m\ge4d-1$ is enough, and a short argument shows that it is necessary. The routing argument for middle budgets adapts our [earlier proof of the growth function of decision stumps](../decision-stump-growth-function/README.md).
* Section 11 gives a closed formula for odd samples with $n\ge8$ and $d\le2n-2-r$, where $r$ is the least integer with $\binom r2\ge n-2$. For example $Q_T(17,8)=122$. Counting only size-eight errors under balanced labels gives 121. The need for several error sizes holds throughout $n=d\ge8$.
* Balanced labels need not attain the optimum at intermediate budgets. The finite check gives 13 for class sizes $(3,3)$ at $d=7$ and 14 for $(2,4)$.

## Reproduction

~~~bash
FC="$HOME/lean/formal-conjectures" bash verify.sh
python3 -B answer.py 17 8 --orders
~~~

[The calculator](answer.py) applies the closed formulas where implemented, then falls back to [the recurrence](recurrence.py). Use small inputs outside the closed ranges. Explicit saturation orders can themselves be exponentially numerous. Realize the order lists as coordinates by position and repeat an order for any unused budget.

[Verification details](VERIFICATION.md) cover the [Lean 4.33.1 proof](Chains.lean) of the abstract matching equivalence, the certified small-curve calculation and direct evaluation of 423 data systems. The reduction to that equivalence, outer recurrence, ceilings and other formulas are paper proofs. The finite calculations are independent checks.

[Prior work](PRIOR_WORK.md) lists what was known and where we looked. [CONJECTURES.md](CONJECTURES.md) distinguishes theorems from failed extrapolations.

