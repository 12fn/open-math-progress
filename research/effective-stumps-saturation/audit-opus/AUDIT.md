# Referee audit: distinct effective decision stumps

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*

Referee: Claude Opus 5.6, 22 December 2026. Files audited: README.md, proof.md, VERIFICATION.md, PRIOR_WORK.md, CONJECTURES.md, Chains.lean and the Python code.

## Verdict: SOUND WITH FIXES

I found no mathematical error. I read every step of proof.md and could not break any of it, and my own code agrees everywhere it reached. The fixes concern what the write-up says. It never states the convention or the source on the front page, its headline oversells the recurrence, and it presents a 1964 theorem of Katona and parts of Kudriashov's paper as if they were new here.

What is new and holds up, as far as I can tell:

* the exact cost of forcing a given family of errors (size minus maximum matching)
* the exact number of features at the ceiling, for odd and for even samples
* the exact even ceiling
* the exact end of the range where nothing is lost
* the longer odd range of section 11

## Issues

### Fatal

None.

### Must fix

**M1. README.md never says what is being counted or whose question it is.** The source (Kudriashov, Zenodo 24130061, section 2) has three conventions, A, T and C, with different answers. At m=6, d=6 they give 15, 13 and 13. This work settles T only. It also needs distinct values within each feature. README.md mentions none of this and does not name Kudriashov, Belanich or Ortiz. It also uses D_n and B_n without defining them. Insert directly under the title:

> The question is due to Belanich and Ortiz ([Some Open Problems in Optimal AdaBoost and Decision Stumps](https://arxiv.org/abs/1505.06999), Problem 1). We use the precise version of Kudriashov ([Effective decision stumps](https://zenodo.org/records/24130061), convention T). There are m labelled points and d features, and each feature takes distinct values on the points. A stump cuts one feature between two neighbouring points with different labels and may predict either class on the left. Constant stumps are not allowed. Each stump has a set of points it gets wrong. Keep each such set once, and keep only those that do not strictly contain another. $Q_T(m,d)$ is the largest number that can remain, over all labels and features. We do not treat Kudriashov's other two conventions (all cuts, or added constants), tied feature values, or the number of stumps AdaBoost selects.

Replace the sentence beginning "For odd samples, **$D_n=B_n$ exactly**." with:

> For odd samples write $D_n$ for the least number of features whose errors include every $n$-set except the smaller class, all surviving. Write $B_n$ for half the size of the largest group of these sets with the same number of mistakes on the smaller class. One feature can give at most two sets from a group, so $D_n\ge B_n$. In fact **$D_n=B_n$ exactly**.

**M2. The headline oversells the recurrence.** "Solved by an exact structural recurrence for all m, d" suggests that the open formula has been found. The recurrence is a search over antichains of up to (2^p-1)(2^(m-p)-1) sets, so its cost can be doubly exponential in m. An exact finite procedure for each m already existed: Kudriashov closes the set of possible outputs under adding a feature. My version of that needed 42,889 states and 115 distinct features at m=6 with balanced labels, while the recurrence visits 438,203 requests. The author's own answer.py did not finish (7,4), (7,8) or (8,4) in 3 minutes each (author_scaling.log). No closed formula is given for the remaining middle budgets. Replace the first paragraph of README.md, "**Solved by ... for each parity.**", with:

> **We give the exact number of features needed to reach the ceiling for every sample size, the exact ceiling for even samples, and an exact recurrence for $Q_T(m,d)$ at every $m\ge2$, $d\ge1$.** The recurrence is a finite search and is only practical for small $m$. Our program completes $m\le6$ and did not finish $m=7$, $d=4$ in three minutes. Closed formulas are proved for small budgets, for budgets at or above the ceiling cost, and for a longer range with odd $m\ge17$. Between these ranges a closed formula is still open. Proofs are in [proof.md](../proof.md).

Replace "This avoids permutation search. The fixed-request test takes polynomial time in $2^m$, while the outer search can take exponential time in the number of possible errors." with:

> The search runs over families of errors instead of feature orders. Testing one family takes time polynomial in $2^m$. The number of families can grow doubly exponentially in $m$, so this is an exact description and not a fast algorithm.

In ESCALATION.md and CHECKPOINT.md the claim that the success rule is met is internal and can stay. Do not publish those two files.

**M3. The shadow estimate in section 8 is Katona's theorem.** Two n-subsets of a 2n-set are disjoint exactly when they are complementary. So a "family with no complementary pair" is an intersecting family, and |shadow of K| >= |K| is Katona's intersecting shadow theorem of 1964 with t=1 and shadow depth one. The cyclic interval count is Katona's cycle method. README.md calls this "the key upper bound" with no credit, and no file mentions Katona. In proof.md section 8, insert after "Equality with $K\ne\varnothing$ requires $|K|=\tfrac12\binom{2n}n$.":

> Two $n$-sets here are disjoint exactly when they are complementary, so $K$ is an intersecting family. The estimate is therefore a case of Katona's shadow theorem for intersecting families (G. Katona, Intersection theorems for systems of finite sets, Acta Math. Acad. Sci. Hungar. 15 (1964), 329–337). We include a short proof by Katona's cycle method.

In README.md replace "The $n$-subsets of large survivors therefore contain no complementary pair. A cyclic interval count bounds that family's size by the size of its lower shadow." with:

> The $n$-subsets of large survivors therefore contain no complementary pair, so any two of them intersect. Katona's 1964 shadow theorem then says that this family has at least as many $(n-1)$-subsets as members.

**M4. Kudriashov's share of the table and of the no-loss range is not marked.** That paper already proves the odd ceiling, attains the even value C(2n,n-1) as a lower bound and proves it exact for m=4 and 6. It also proves Q_T = d(m-1) for odd m >= 4d-1, which is exactly 2d <= n+1. In README.md insert after the saturation table:

> The odd ceiling is due to Kudriashov, who also showed that the even value is reached and is exact for $m=4,6$. New here are the upper bound for all even samples, both feature counts, and the proof that the surviving family at the ceiling is forced.

In README.md replace "Section 10 determines exactly when $d(m-1)$ distinct errors survive." with:

> Section 10 determines exactly when $d(m-1)$ distinct errors survive. For odd samples Kudriashov proved that $m\ge4d-1$ is enough, and we show that it is necessary.

In proof.md section 10 replace "Sufficiency follows from §5." with:

> Sufficiency is due to Kudriashov (Kudriashov's condition $m\ge4d-1$ is the same) and also follows from §5.

At the start of proof.md section 8 add after "and the full $(n-1)$-level.":

> Kudriashov proved that this value is attained and that it is exact for $m=4,6$.

### Optional

**O1.** proof.md section 9 ends the threshold proof too quickly, because one feature can hit a single layer twice when i != n-1-i. The needed step is there, but say it. After "This locates the maximum and proves the threshold using §8." add: "For the lower bound, covering layers $i$ and $n-1-i$ together needs $2d\ge2V_i$, or $d\ge V_i$ when the two layers coincide."

**O2.** proof.md section 11, case c=n-1. The last inequality uses 2s <= a_c <= a_b, a_b >= 4 and d-b >= 1+s. Add: "Here $1+s\le1+a_b/2\le a_b$, and $d-b\ge1+s$ since $s\le d-c=d-b-1$."

**O3.** README.md could credit the source of the weighted matching argument in section 6, as proof.md does: "The routing argument for middle budgets adapts our earlier proof of the growth function of decision stumps."

**O4.** In PRIOR_WORK.md add the line: "Katona's 1964 shadow theorem for intersecting families covers the estimate used in section 8. The rest of the even argument was not found in the literature we checked."

**O5.** TARGET.md is a planning note with an internal "TAKEN" label. proof.md links to it for the problem statement. Point that link at the new opening of README.md and leave TARGET.md out of a public copy.

## What I checked

**1. Definition.** I read the Zenodo PDF and its proofs file, the rStation and aiXiv pages, and the statement of Problem 1 in arXiv 1505.06999. The model in proof.md section 1 matches convention T: distinct values within each feature, both polarities, cuts only between opposite labels, no constants, repeated features allowed, equal error sets counted once, strict inclusion for removal. Constant labels give no stumps in T, and section 4 drops them correctly.

**2. Proof, line by line.**

* *Section 2.* The wrong polarity at a cut strictly contains a good error on the same feature, including the first cut, the last cut and a single cut. The graph paths match the features, and reversal works.
* *Section 3, matching equivalence.* Both directions hold. Assigning each required error once makes the links a matching. In the other direction a cycle would force prefix sizes to grow forever, so all components are paths. The number of paths is |F| minus the matching size. Extra errors picked up on the way are allowed ones, so they cannot remove a requested error.
* *Section 4.* The include or exclude recursion is correct, and so is pruning, because a larger request never costs less.
* *Sections 5 and 6.* The folding of layers, the growing layer sizes, the perfect matching at the centre and the downward Hall matchings hold. All good errors there have size n and all other errors have size n+1, so every target survives. In section 6 I checked the edge weights, both uncrossing cases, the case of disjoint images, the parity of the graph and the use of Tutte's theorem.
* *Section 7.* The strict growth of shadows and the uniqueness at the ceiling hold.
* *Section 8, cyclic count.* A nonempty set of at most n starting points on a cycle of length 2n gives at least one more shadow interval than it has points. The averaging and the equality case hold, including n=2. The step ruling out complementary pairs and the disjointness of J and the shadow of K hold.
* *Sections 9 and 10.* The integral flow, the threshold, the exception at n=3, d=2 and the cyclic construction hold.
* *Section 11.* I checked all cases of the upper bound, including c=n-1, the choice of the largest c, and every containment test in the construction.

**3. My own computations** (ref_brute.cpp, ref_eval.py, ref_ceiling.py, ref_climb.cpp, sharing no code with the author).

| Check | Outcome |
|---|---|
| Full closure over all features, every d, for m=2 to 6 (curves.log) | Matches the claimed curves and the source. It also matches the separate curves for each class size. Thresholds 1, 2, 3, 9 at m=3, 4, 5, 6 are exact, with 1 less feature giving 3, 7, 14 at m=4, 5, 6 |
| All first, second and third features at m=7 (three.log) | 6, 12, 16. Matches the source and the section 5 formula |
| Matching formula against exact set cover by raw orders, both "contain F" and "equal F" (match.log) | 38,686 tests, 0 mismatches. This covers every antichain for m up to 5 and samples at m=6 |
| Recurrence rewritten from the text, m=2 to 6 (rec.log) | Same curves as the closure |
| m=7 ceiling (ceiling.log) | Largest antichain of allowed errors is 20, 30, 34 for class sizes 1, 2, 3, and the one of size 34 is unique. One feature gives at most 2 of its widest layer of 18, so 8 features cannot reach 34 and 9 can |
| m=8 layers (ceiling.log) | One feature gives at most 2 of the 48 sets in the two widest layers, so the full level needs 24 features |
| Shadow estimate | True for all families at n=2 and 3, with equality only at half the level. No failure in random families at n=4 and 5 |
| All 407 systems in orders.txt and all 16 in small.json, from the raw definition (eval.log) | 0 mismatches with my own version of each formula. The full range of section 11 is covered for n=8 to 19 |
| Annealing to beat the claims at m=7, 8, 9, 17, 19 (climb.log) | Nothing beats them. This is weak evidence only. It also misses the section 11 optimum by one |

**4. Lean.** A copy of Chains.lean compiles with Lean 4.33.1 against the formal-conjectures build (lean.log). It has no sorry, no added axioms and no native_decide. All three theorems use only propext, Classical.choice and Quot.sound. It proves the abstract statement: chains partition the required errors in k pieces exactly when a matching leaves 2k ends free. It does not cover the link to stumps, the recurrence, the ceilings, the thresholds or the formulas. VERIFICATION.md and README.md say so clearly, so Lean is not oversold.

**5. Author's own verification.** verify.sh passes in a scratch copy (author_verify_replay.log).

## What I could not check

* The even ceiling 56 at m=8 for all label sizes by exact computation. It rests on the section 8 proof, the exact m=4 and 6 results and annealing.
* The section 11 upper bound by exact computation. Its smallest case is m=17. It rests on the proof, which I read in full.
* Q_T at m=7 for d=4 to 8. No value is claimed there beyond the recurrence, and I only have lower bounds.
* Katona's 1964 paper itself. I relied on its statement as Theorem 1.2 in Liu and Mubayi, arXiv 2005.06999.
* Priority. My web search found no earlier solution, but it was brief. I did not check citing papers. I read only the record page of the second deposit, Zenodo 24139696, which describes its stump item as the same result. I did not open its zip file.
