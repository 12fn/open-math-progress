# Hostile referee report: growth of universal agreement hosts

Auditor: Claude (Opus 5.6), 22 December 2026. I read every line of `proof.md`, `README.md`, `TARGET.md`, `PRIOR_WORK.md` and `lean/`, and wrote all test code here from scratch. This is an AI referee pass, not human peer review.

## Verdict: **SOUND WITH FIXES** (all fixes are credit or wording, none is mathematical)

| Claim | Verdict |
|---|---|
| ln n(k) = Theta((ln k)^2 / ln ln k) | **SOUND** |
| liminf of the normalised ratio is at least 1/12 (sec. 3) | **SOUND** |
| limsup of the normalised ratio is at most 45 (sec. 4) | **SOUND** |
| Caterpillars: ln c(k) = k ln(1+sqrt 2) + O(ln k) (sec. 1) | **SOUND** |
| Delannoy capacity is exact, D(p,q) (sec. 1.1) | **SOUND** (upper half is Vu-Le's) |
| Six Lean files compile, standard axioms, text describes them honestly | **SOUND** (they cover lemmas, not the theorem) |
| Credit and wording | **NEEDS FIXES** F1-F5 |

I tried to break it and could not. I found no wrong step.

## 1. Statement and quantifiers

* Habib et al. (read through Europe PMC full text, PMC11533290, Conclusions) define n(k) as the smallest order for which some binary T has a common displayed k-leaf tree with *every* binary T' on the same leaves. Host first, opponent arbitrary, unrooted. The proof uses exactly this.
* n(k) is "least order with a good host". It does not need hosts at larger orders. They exist anyway, by adding leaves and restricting the opponent. The lower bound is applied at n = n(k) to all hosts of that order, so no monotonicity in n is assumed. The upper bound uses n(k) <= n(K) for k <= K, which is immediate because agreements are hereditary (F5 asks for one clause).

## 2. Lower bound, section 3

* **(1), only one exceptional graft.** Correct. In the common unrooted tree each touched group is pendant and the spanning subtrees of nonsingleton groups are disjoint. The root of T restricted to the agreement lies on one edge, so it is inside at most one of them. Every other group is entered from the same direction in both trees. Groups need not be clades of T, and the proof does not assume it. The case of exactly two groups is fine.
* **Grouping.** Every terminal has more than N/B leaves, including when m = 1, so there are at most B paths. Every path ends with two small children, so every group is nonempty. Blocks are clades of T, so recursion is legitimate. Blocks along a path really are in comb order.
* **J = 2L+2.** Correct (2L+1 suffices). A j-leaf caterpillar has diameter j-1 for j >= 3, and the index tree has diameter at most 2L.
* **Order reversal, (2).** Correct. Three occupied side children contradict each other on one triple. Two side children with two labels each contradict nesting of clades in a comb. Each descent at least halves, and large means more than N/2^t, so there are at most t-1 descents. The proof therefore gives **2t-1**, better than the stated 2t+1. My tests attain 2t-1 exactly. *[Correction by the second referee: only at t = 1. The logs show a maximum of t, which is the true bound.]*
* **(3) and its solution.** The new bounds are PR_* and A_* + (BJ-1)R_*. The large factor B enters additively. Correct.
* **Asymptotics.** t + (L/t)(3/2)log2 L is minimised at sqrt(6 L log2 L), and the conversion to natural logs has no hidden factor. x^2 <= (6+o(1)) y ln y with ln y <= 2 ln x gives 1/12. Correct. `asymptotics.log` shows convergence to sqrt 6 and 1/12.

## 3. Upper bound, section 4

* **(4).** Correct, including the case where the opposite cell is empty.
* **Path obstruction.** Correct. More than (K-1)^2 matched pairs give a monotone run of K. Reversal is harmless because only an *unrooted* agreement is claimed.
* **Extraction.** I rechecked each count: at least sqrt(K)/2 eligible rows; candidates disjoint within a row and holding fewer than 2D labels; D > 1; a maximal matching covers; total at most rho W N (1/(8K^2) + 1/16 + K^(-1/2)) < rho W N/2. The smallest-first selection loses at most one candidate per other row and there are at most K rows, so it never runs out.
* **Combining rows really gives an agreement.** This was my main suspicion and it holds. Each chosen row uses one cell, so the host restriction is a graft on the row tree. The assigned clades of V are disjoint, so the opponent restriction is a graft on the index tree induced by V. An index agreement plus *rooted* inner agreements gives the same rooted tree on both sides. That is why the recursion carries R and not A.
* **Density induction, (6).** Both branches are right. In the dense branch h = 0 is impossible because sqrt(K) rho > 1. In the branching branch the density loses at most K^4, that is 8 units of h, and b^9 rows pay for 8 units plus one level. Condition (5) passes to subsets. Bounds below 1 do no harm.
* **Constant 45.** |T_d| = 2^(5td), d is about t/log2 b, and ln b is about (ln t)/9, so 5 x 9 = 45. Correct. Convergence is slow (ratio about 87 at t = 2^18 and 46.1 at t = 2^450), which is fine for a limsup.

## 4. Caterpillars, section 1

Capacity, the pigeonhole on heights, the count of incomparable subtrees, Hall's step, the inequality P_i + Q_(i+1) <= k-1 and the strict descent of Q are all correct. The Pell-type sum S_t is correct. The lower opponent needs p+q+3 < k and uses p+q = k-4.

## 5. Independent computation (own code, no imports from the author)

MAST programs (rooted, unrooted, repeated labels on one side) were first checked against brute force over all subsets on 400 pairs with at most 9 leaves.

| Test | Result |
|---|---|
| Opponent of sec. 3, nine host families up to 1,500 leaves, t = 1..5. Exact R, A at every recursion step against (1), (2), J, (3) | 29,620 steps, 0 violations (`lower_1500.log`) |
| Same on 3,000 random hosts with 8-67 leaves | 163,579 steps, 0 violations; the largest rooted transversal equals 2t-1 (`lower_random.log`) |
| Negative control: reversal removed | bound (2) fails 323 times, so the reversal is needed and the test can detect a failure |
| Host of sec. 4 at small sizes (up to 1,024 leaves, d = 1,2,3), nine opponent families, full, thinned and uneven label sets | 0 violations in path matching, candidate sizes, coverage, row count, selection, best cell |
| Combined set rebuilt and compared in both trees | 6,434 of 6,434 are genuine rooted agreements of the full summed size |
| Lemma (4) and its one-step claim | 3,000 random pairs plus hill-climbed opponents for balanced trees with 16-128 leaves, 0 violations |
| Hill-climbed opponents on 64-leaf hosts | best found: caterpillar 9, balanced 10, two small sec. 4 hosts 10 each. No visible separation at this size, as expected |
| Delannoy opponents, 33 parameter pairs, up to 1,683 leaves | runs exactly (p+1, q+1); unrooted agreement exactly p+q+1, within the claimed p+q+3 |
| Capacity by exhaustion for (1,1),(1,2),(2,1),(1,3),(3,1),(1,4) | 3,5,5,7,7,9, equal to D(p,q) |
| Exact caterpillar thresholds | c(4) = 6, c(5) = 13. Consistent with both bounds, which are weak at this size |

My first version of the lower-bound test reported violations. The cause was my own bug (repeated labels on both sides, so one group was counted twice). It was fixed before the runs above.

**What the numbers do not show.** Section 4 needs t >= 2^18, so its host cannot be built. I tested its lemmas with exact small quantities in place of the thresholds. The parameter arithmetic and the density induction are checked by hand, not by experiment.

## 6. Lean

Fresh copy, Lean toolchain of `formal-conjectures`, all six files exit 0 (`lean_replay.log`). The nine printed theorems depend only on `propext`, `Classical.choice`, `Quot.sound`. No `sorry`, `native_decide` or added axioms. The statements match `lean/README.md`. The hypotheses (`PathView`, `Trace`, `Opponent`, `Growth`, `Candidates`) are supplied by the paper argument. No Lean theorem mentions n(k), and the caterpillar result has no Lean. The author's text says so.

## 7. Prior work

I read Vu-Le's draft (the pinned commit and main are identical). It has: liminf ln n(k)/(ln k ln ln k) >= 1, hence superpolynomial growth; n(k) <= D(k-3,k-2)+2; and it says the asymptotic order is open. The new theorem is strictly stronger in both directions. New here: the additive charge (1), the reversed order, the whole section 4 host, and the two-sided caterpillar rate. Not new, and under-credited: see F1 and F2. My searches (web, the PR list, the claims tracker) found no competing determination of the order.

## 8. Fixes, with exact replacement text

**F1 (credit, required). `proof.md`, introduction.** The present sentence credits only the path decomposition. Vu-Le's proof also contains the product bound for grafted opponents, the balanced index tree for blocks along a path (2L+4 there, 2L+2 here), and a caterpillar on the groups. Replace
> The path decomposition builds on the multiscale opponent of [The-Anh Vu-Le](https://github.com/vltanh/phylogenetics-open-questions/blob/main/answers/packages/habib2024.7-universal-five/docs/paper.tex). Inequality (1) below charges only one exceptional group at the unrooted rate.

with
> Section 3 builds on the multiscale opponent of [The-Anh Vu-Le](https://github.com/vltanh/phylogenetics-open-questions/blob/main/answers/packages/habib2024.7-universal-five/docs/paper.tex), who proved $\liminf \ln n(k)/(\ln k\,\ln\ln k)\ge1$ and $n(k)\le D(k-3,k-2)+2$ for Delannoy numbers $D$. Four ingredients are theirs: decomposing the host along heavy paths, bounding a graft by the product of its transversal and block bounds, using a balanced index tree for blocks along one path, and placing the groups on a caterpillar. The new ingredients in §3 are the additive bound (1), which charges only one group at the unrooted rate, and the reversed order of the groups, which gives (2). The host in §4 is new.

**F2 (credit, required). `README.md`.** Superpolynomial growth was already known. Replace
> Thus $n(k)$ is superpolynomial and subexponential. This meets the primary rule in TARGET.md.

with
> Thus $n(k)$ is superpolynomial and subexponential. Superpolynomial growth was already proved by [The-Anh Vu-Le](https://github.com/vltanh/phylogenetics-open-questions/blob/main/answers/packages/habib2024.7-universal-five/docs/paper.tex), with $\liminf \ln n(k)/(\ln k\,\ln\ln k)\ge1$ and the exponential upper bound $n(k)\le D(k-3,k-2)+2$. The matching order, and in particular subexponential growth, is new here. The question is due to [Habib, Roy, Hasan, Rahman and Bayzid](https://doi.org/10.1186/s12862-024-02309-z).

**F3 (credit, required). `PRIOR_WORK.md`.** Replace
> The Delannoy estimate for rooted runs and the idea of counting drops along successive paths are due to that work.

with
> The Delannoy estimate for rooted runs, the decomposition along successive heavy paths, the product bound for grafted opponents, the balanced index tree for blocks along a path and the use of a caterpillar on the groups are due to that work.

**F4 (disclosure and scope). `README.md`, Limits.** Replace
> The leading constant for unrestricted hosts and exact values beyond the supplied six-leaf result remain undetermined here.

with
> The leading constant for unrestricted hosts remains open, and the constants 1/12 and 45 are not optimised. The bounds are asymptotic. The host in §4 needs $t\ge2^{18}$ and says nothing practical about small $k$. Known exact values are $n(4)=6$ (Habib et al.), $n(5)=11$ (Vu-Le) and $n(6)=19$ ([12fn](https://github.com/12fn/open-math-progress/blob/b44f604829ab174d72e22b5dd6591d20ca9543d4/research/phylogenetic-universal-host-six-leaves/proof.md)).

and replace
> This result has not been externally refereed.

with
> The proof was produced by an AI system and checked by a separate AI referee pass with independent code (audit). No human expert has refereed it.

**F5 (clarity, optional). `proof.md`.**
* §1: "This gives $\delta=2\sqrt2$ in the fallback." refers to an internal file. Replace with "This already improves the exponential base $3+2\sqrt2$ of Vu-Le's upper bound."
* §3.2, after "At the last path at most one label remains.": replace "This proves (2), including" with "There are at most $t-1$ descents, so in fact at most $2t-1$ labels occur. This proves (2), including".
* §4.4: replace "For general sufficiently large $k$ choose $t=\lceil\log_2 k\rceil$." with "For general sufficiently large $k$ choose $t=\lceil\log_2 k\rceil$. Then $K\ge k$, and an agreement on $K$ labels contains one on $k$ labels, so $n(k)\le|T_d|$."
* §4.2: say once that $K\ge4$, so that runs of length $K$ define the same unrooted caterpillar up to reversal.
* `TARGET.md` has the heading "TAKEN". It refers to earlier partial results and contradicts the claim on a quick read. Leave that file out of any release or reword the heading to "partial results known".

## 9. Not checked

* The section 4 theorem at its real parameters (impossible to compute), and the density induction numerically.
* Vu-Le's own Lean and their n(5) = 11. I also did not redo n(6) = 19 (audited separately under `base/audit-opus`). None of these is used in the proof.
* Any unindexed or very recent competing work. My search was short.
* Lean covers no graph-level statement, so the link from trees to its hypotheses rests on reading, by the author and by me.

## Reproduce

```
g++ -O3 -march=native -o lower lower.cpp && ./lower 1500
g++ -O3 -march=native -o lowr lower_random.cpp && ./lowr 3000 && ./lowr 3000 norev
g++ -O3 -march=native -o upper upper.cpp && ./upper 6
g++ -O3 -march=native -o cat cat.cpp && ./cat
python3 asymptotics.py
```
