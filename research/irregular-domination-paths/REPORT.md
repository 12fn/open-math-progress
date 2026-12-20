# Mella–Pasotti Conjecture 11 (arXiv:2410.04782 Conj. 6.2): γ_e(P_n)

Updated 2026-12-20.

**Trust labels.** [Lean] = kernel-checked, axioms `propext, Classical.choice, Quot.sound` only. [2 programs] = two
independently written programs agree. [1 program]. [witness] = explicit labelling, re-verified against Definition 1.1.
[conjecture] = supported by data only.

## 1. Results

Let LB(n) = n − max{ g ≥ 0 : g² + 6(n+1)g + 2 ≤ 3n² }.

1. **[Lean] Lower bound for every n.** If P_n has an extended irregular dominating set of k vertices and
   g = n − k ≥ 1, then g² + 6(n+1)g + 2 ≤ 3n². So γ_e(P_n) ≥ LB(n), and γ_e(P_n) > (4 − 2√3)·n ≈ 0.5359·n.
   The label 0 is optional in the Lean statement, so the bound also holds for γ_i(P_n).
   File `lean/MomentBound.lean`, theorems `moment_bound` and `card_gt_const_mul`. The distance is Mathlib's
   `SimpleGraph.dist` on `SimpleGraph.pathGraph n`.
2. **[Lean] Conjecture 11 fails for every n ≥ 45 and every odd n ≥ 31** (`conjecture_fails`,
   `conjecture_fails_odd`). The excess over ⌈(n+3)/2⌉ is unbounded: it is ≥ 2 for all n ≥ 73, ≥ 3 for all n ≥ 101
   and ≥ 4 for all n ≥ 129 (arithmetic from LB, `moment_bound.py`). So ⌈(n+5)/2⌉ is not the eventual answer either.
3. **[Lean + 2 programs] Exactly where Conjecture 11 is true.** With the paper's convention (one vertex labelled 0) it
   holds for 4 ≤ n ≤ 26 and n = 28, 30, 32, 34, 36, 38, and fails for every other n ≥ 4. The failures at
   n = 27, 29, 40, 42, 44 rest on two programs; all others follow from item 2. The conjectured value is ⌈(n+3)/2⌉ for n ≥ 4,
   except 4 at n = 6 and 6 at n = 10.
   Under the literal Definition 1.1 (0 optional), n = 40 and n = 44 are not failures: 22 and 24 labels suffice without a 0.
   But n = 4 becomes one, because 3 labels suffice there.
4. **[2 programs] Exact values for n ≤ 52; n = 53 and 54 from one program and the Lean bound** (Section 3). γ_e(P_n) = LB(n) for 17 ≤ n ≤ 54 except n = 27, 29, 40, 42,
   44, where it is LB(n) + 1.
5. **Not proved: an exact formula for all n.** [conjecture] γ_e(P_n) ∈ {LB(n), LB(n) + 1} for all n ≥ 4. What is missing is
   a construction for general n. Evidence beyond n = 54 is in Section 3.

**Prior work.** See README.md. The refutation at n = 27, computed failures up to n = 44 and the prediction for all larger n
are due to trureturing issue #9490 (22 September 2026) and PR #38870 (3 December 2026). What is new here is the inequality and
the proof of the infinite families.

## 2. Proof of the lower bound

Give each vertex w one labelled vertex φ(w) at distance L(φ(w)). Each labelled vertex serves at most two vertices, so
at least g = n − k labelled vertices serve exactly two. Let G be the set of those and t = |G| ≥ g. A vertex c ∈ G with
label ℓ ≥ 1 serves c − ℓ and c + ℓ, and these 2t served vertices are all distinct.

Measure positions from the centre of the path.
- The squares of the two served positions add up to 2c² + 2ℓ². The c are distinct and the ℓ are distinct positive
  integers, so the total over G is at least 2·(t³ − t)/12 + 2·t(t+1)(2t+1)/6.
- The squares of all n positions add up to (n³ − n)/12. The n − 2t vertices not served by G contribute at least
  ((n−2t)³ − (n−2t))/12, so the total over G is at most the difference.

Comparing the two and dividing by 2t gives t² + 6(n+1)t + 2 ≤ 3n². The left side increases with t, so it holds for g. ∎

Dropping lower-order terms gives (g + 3n)² < 12n², that is k > (4 − 2√3)n.

## 3. Computed values

| n | γ_e (one 0 required) | 0 optional | LB(n) |
|---|---|---|---|
| 4 | 4 | 3 | 3 |
| 5–26 | ⌈(n+3)/2⌉ (one less at 6, 10) | same | equal, except one lower at n = 8, 12, 14, 16 |
| 27, 29 | 16, 17 | 16, 17 | 15, 16 |
| 28, 30, 32, 34, 36, 38 | 16, 17, 18, 19, 20, 21 | same | equal |
| 31, 33, 35, 37, 39 | 18, 19, 20, 21, 22 | same | equal |
| 40 | 23 | 22 | 22 |
| 41, 43, 45 | 23, 24, 25 | same | equal |
| 42 | 24 | 24 | 23 |
| 44 | 25 | 24 | 24 |
| 46–52 | 26, 26, 27, 27, 28, 28, 29 | same | equal |
| 53, 54 | 29, 30 | not run | equal |

- "0 required" column: `evd.c` (exhaustive search) for n ≤ 52 and `ilp.py` (SCIP, solved to optimality) for n ≤ 54.
  At n = 53, 54 the second support is the Lean bound.
- "0 optional" column: `evd.c` for n ≤ 52. Spot checks with SCIP agreed, but their logs are not included.
- The referee's separate exhaustive search (`audit-astra/search.tsv`) covers n ≤ 58 under both conventions and agrees.

**Beyond n = 54** (`pairs.py`, `sweep.py`; every witness re-checked against Definition 1.1 by a separate script; all contain
a 0, so they count under both conventions). Combined with the Lean lower bound:

- γ_e(P_n) = LB(n) for n = 56, 58, 59, 61 and 63 (our witnesses). The referee found witnesses that settle many more
  values: see `audit-astra/values.csv`.
- γ_e(P_n) is LB(n) or LB(n) + 1 for every other n from 55 to 119 except 109, 113 and 118, where the referee's witnesses give the same conclusion.
- Our own search found no witness within LB + 1 for n = 109, 113, 118, 120 in 120 s each.

Every miss is a solver timeout in a search restricted to a window, so it says nothing about non-existence. The sweep
at k = LB was still unfinished for n = 83–100 when this was written (job paused). Its time limits are
wall-clock, so a timeout there may also just be a pause.

**Why the bound may be sharp asymptotically** (`lp.py`, `lp.out`, [1 program]). The LP relaxation of the pairing problem has
value within 0.002 of the real root of g² + 6(n+1)g + 2 = 3n² at n = 100, and its floor equals the moment
bound at all nine n tried (27 to 150). So this LP cannot improve the bound there. A possible route to
γ_e(P_n) = (4 − 2√3 + o(1))n is a near-perfect matching theorem for hypergraphs with small codegree (Kahn), applied to
the hypergraph {centre, label, two targets}. This needs a continuous optimal LP solution and an argument for the leftover
vertices. I have not carried it out.

## 4. Faithfulness

- Definition 1.1 and the conjecture were re-read in both versions. Coverage is at distance exactly the label, label 0
  covers only its own vertex, labels are distinct, and labelled vertices must be covered too. The paper adds "in the
  following we always assume that there exists a vertex v ∈ S labeled by 0".
- The programs reproduce the paper's values for every n ∈ [4, 26].
- The printed labellings for P23, P24 and P25 are misprinted in both versions (each is one entry short). The values
  claimed for them are right.

## 5. The other conjecture (Conj. 10 / 6.1: C_{4n} has an optimal labelling for all n ≥ 3)

I found no proof or disproof; arXiv:2611.35827 settles odd v and 2v only. I did not work on it beyond reading. We have verified
labellings for 4n = 12, 16, …, 64, 72, 80. The second-moment method does not transfer, because a cycle has no centre.
A proof needs infinite families of starter type; I have no concrete route.

## 6. Literature search

A separate audit on 19 December 2026 covered the papers citing the source, related work by Broe, Chartrand, Mays and Zhang,
and public AI proof repositories. Its result is the credit given in README.md.

## 7. Files

- `lean/MomentBound.lean`: the proof.
- `evd.c`, `ilp.py`, `table.sh`, `paper_table.py`, `moment_bound.py`: values, paper check, comparison with LB.
- `pairs.py`, `sweep.py`, `pairs_*.out`: structured search for n ≥ 55. `lp.py`: LP relaxation.

