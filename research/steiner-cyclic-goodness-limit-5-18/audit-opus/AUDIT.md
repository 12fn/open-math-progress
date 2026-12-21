# Hostile referee audit: cyclic Steiner sequencings, limit 5/18

Auditor: Opus (independent). Date: 2026-12-20. Target folder: `..` (steiner-cyclic-5-18).

## Verdict: **SOUND**

The headline claims hold up: the upper bound for arbitrary systems and orderings at
every admissible v >= 37, the lower bound U(v)-2 at every admissible v >= 37,
L_c(18t+7) = 5t+3 for t >= 2, and lim L_c(v)/v = 5/18 over all admissible v
(both residue classes mod 6). Together these answer Blackburn–Etzion Question 5
as stated in the local copy of arXiv:2001.09103. I tried to break each step, by hand,
with my own code, and by recompiling the Lean proof. Nothing broke. The issues
below are presentation, scope, or hygiene items. None of them is mathematical.

## 1. Definitions

* Blackburn–Etzion (local text `novelty/prepub-fields42/.audit/2001.09103.txt`, §2 and §8)
  say that a sequencing is ℓ-good if "all segments of length ℓ or less" contain no
  block. Cyclic means that segments wrap around. Question 5 asks for
  "the maximum value of ℓ such that there exists an n-point STS with a cyclic ℓ-good
  sequencing" and for lim L_cyc(n)/n, with known bounds 1/4 <= ... <= 0.329.
  The claim's L_c is the same quantity: a maximum over all systems *and* all
  orderings, with cyclic windows. Goodness is monotone in k, so "every k
  consecutive" and "every segment of length <= k" agree.
* Lean `Good S e k` is `∀ s, ∀ b ∈ blocks, ¬ ∀ x ∈ b, steps s (e x) < k`, i.e. no
  block lies inside the window {s,…,s+k−1} mod v. That is correct.
  `STS V` encodes a set of 3-sets with each pair of distinct points in exactly one block.
  `feasible v` ranges over all STS on `Fin v` and all `e : Fin v ≃ Fin v`, and
  `Lc v = sSup (feasible v)`. `upper` is stated for an arbitrary point type V. This is faithful.
* base/ (STS(21), max 6) uses the same cyclic-window notion. My exact computation
  below reproduces L_c(21) = 6.

## 2. Upper bound (weighting argument)

Re-derived by hand:
* Sorted gaps a <= b <= c with a+b+c = v. The shortest containing window has a+b+1 points.
  So K-good means a+b >= K. Since c >= v/3 >= K (this needs K <= (5v+37)/18 <= v/3, i.e. v >= 37),
  the third distance d = min(c, a+b) is >= K. Also b <= (v−1)/2, so a and b are the true shorter distances.
* If b >= K, then w(b), w(d) >= C/2 and w(a) >= −C, so the sum is >= 0. If b < K, the three linear
  minorants give (6a−B)+(6b−B)+(2B−6d) = 6(a+b−d) >= 0. Both cases are correct. The breakpoints
  6t−B = −C and 2B−6M = C/2 are correct, so w is piecewise as claimed when t < K <= M.
* Each shorter distance i in [1,H] occurs on exactly v unordered pairs (odd v). Summing over
  blocks counts each pair once, which gives 0 <= vS < 0.

My own code (`upper.py`) evaluates w directly from the definition. I did not use their
closed form.
* S matches all six residue formulas (−12(t−1), −2(t−1), −18t, −8t−4, −6t−6, −14t−16)
  and is negative for **every admissible v in [37, 6000)**.
* t < K <= M, 3K <= v and C > 0 hold throughout.
* The block inequality was checked **exhaustively over all gap triples for every admissible v <= 400**,
  with no violations.
* The distance multiplicity v was checked by brute force.

As an independent cross-check (`lp.py`), I solved the full distance-weight LP: minimise the sum of
w subject to every k-allowed triangle having weight >= 0. The LP threshold equals U(v) exactly for
every admissible v from 19 to 99. So the authors' weight is optimal among distance weights.
A corollary: the unequal rows of their table cannot be closed by any distance-only weighting.

## 3. Small cases (my own SAT and exact LP)

WLOG the ordering is 0..v−1, by relabelling. The SAT model has one variable per triple not inside any
k-window, with exactly-one coverage per pair (CaDiCaL, `one.py`/`small.py`). Every SAT model was
re-verified for pair coverage and by brute force over all windows. The upper bounds for v <= 33
come from exact rational certificates (`lpexact.py`): the LP solution was rounded to fractions
and checked exactly.

| v | U(v) | L_c(v) found | evidence |
|---|---|---|---|
| 7 | 3 | 3 | SAT k=3, UNSAT k=4 |
| 9 | 3 | 3 | SAT k=3, UNSAT k=4 |
| 13 | 4 | 4 | SAT k=4, UNSAT k=5 |
| 15 | 5 | 5 | SAT k=5, UNSAT k=6 |
| 19 | 6 | 6 | SAT k=6, exact LP cert k=7 |
| 21 | 6 | 6 | SAT k=6, exact LP cert k=7 (matches base/) |
| 25 | 8 | 7 or 8 (undecided) | k=8 SAT timed out at 25 min; exact LP cert k=9 gives <= 8 |
| 27 | 8 | 8 | SAT k=8 (91 s), exact LP cert k=9 |
| 31 | 9 | 9 | SAT k=9 (470 s), exact LP cert k=10 |
| 33 | 10 | <= 10 | exact LP cert k=11 (no SAT run) |
| 37 | 11 | 10 or 11 (undecided) | k=11 SAT timed out at 25 min (open row r=1: 10 <= L_c <= 11); not a counterexample either way |

So L_c(v) = U(v) at v = 7, 9, 13, 15, 19, 21, 27, 31, and U(v) is respected at every small order I could decide. This holds even
below the claimed range v >= 37. Nothing contradicts the theorem.

## 4. Construction

* `construct.py` is my own code for v = 18t+7, t = 2..8 (v = 43, 61, …, 151). It uses the
  middle starters {0, x, x+y} as specified, plus **my own backtracking Skolem / hooked Skolem
  sequences** (hooked when t ≡ 2,3 mod 4) with starters {0, i, M+b_i}. The authors'
  `endpoints.py` is not used. All v(v−1)/6 developed blocks were checked: every pair is covered
  exactly once, and a brute force over all v windows shows the natural ordering is (5t+3)-good
  and not (5t+4)-good. So the result is exactly sharp against U.
* `theirs.py` checks the authors' explicit position formulas: `positions(s)` is a valid Skolem
  (s ≡ 0,1 mod 4) or hooked Skolem sequence for every s <= 3000. Their generator was checked at
  **every admissible v from 37 to 177**, all six residues and both parities of t, including the
  special cases 9E at t = 2, 4 (v = 45, 81). The check used my independent pair-coverage and
  brute-force window code. Every case gives a genuine STS, cyclically k-good, with k >= U(v)−2.
  The k values match the RESULT table: r=1: 5t; r=3: 5t+1; r=7: 5t+3; r=9: 5t+1+[t odd];
  r=13: 5t+3+[t odd]; r=15: 5t+3.
* The authors' own checks were re-run and pass: `check.py` (1188 orders, 37..3597),
  `certify.py` and `check_text.py`.
* Lean covers the infinite families symbolically (§6), so the finite checks are corroboration,
  not the proof.

## 5. Limit

U(v)−2 <= L_c(v) <= U(v) holds for every admissible v >= 37, both mod 6 classes and all six
residues mod 18. So |L_c(v)/v − 5/18| <= (19+36)/(18v) → 0. The liminf and limsup through
**all** admissible v are both justified. Lean `full_limit` states exactly this, with an
ε–N definition quantified over all admissible v. The proof is a two-line squeeze from `bounds`.

## 6. Lean

* I rebuilt `lean/Main.lean` (Lean 4.33.1, prebuilt Mathlib from formal-conjectures) with
  `-DwarningAsError=true` under MemoryMax=6G and 4 cores. It took 31 s and exited 0. All eight
  `#print axioms` reports show only `propext, Classical.choice, Quot.sound`, identical to
  `verified.txt`.
* A grep for `sorry/admit/axiom/native_decide/implemented_by/extern/unsafe/opaque/macro/elab/
  notation/instance` found none. The only option is `maxHeartbeats`.
* The statements were read and judged faithful: `upper` (arbitrary V, e, k), `attained`,
  `bounds`, `exact_progression : Lc (18t+7) = 5t+3` (t >= 2), `exact_three`,
  `exact_thirteen` (odd t), and `full_limit`.
* I did not read the ~900 lines of construction lemmas (`Pack`, `runRows`, the `case*`
  lemmas). They are kernel-checked, and their conclusions feed only into the faithful
  statements above, so this costs no trust.

## Issue table

| # | Severity | Issue |
|---|---|---|
| 1 | Minor (scope) | Four of the six residue rows are not exact: r=1 (gap 1), r=9 (gap 1–2), r=13 even t (gap 1), r=15 (gap 2). RESULT says so honestly. My LP shows that no distance-weight argument can close them. Any headline must say "limit 5/18 and exact on 18t+7, 18t+3 and 18t+13 (odd t)", not "L_c determined". |
| 2 | Minor (presentation) | proof.md §3 (tables of omitted and inserted rows) is very dense. A human reader would struggle to verify it unaided. Correctness rests on Lean plus computation, which is fine, but a paper version needs a cleaner exposition or an explicit "verified by machine" statement. |
| 3 | Minor (hygiene) | `scope.sh` uses MemoryMax=8G, not the house 6G cap. `lean/check.sh` sets TMPDIR to `lean/`. Both are harmless. |
| 4 | Minor (stale ref) | TARGET.md refers to `probes.py`, which does not exist. The checks were renamed (`check.py`). This matters only if TARGET ships. |
| 5 | Unverified (novelty) | The prior-work search is self-described as "quick, incomplete". I had no network, so priority is unchecked. Per the novelty-gate policy, re-audit before publishing. Blackburn–Etzion is 2020, and later AI-math groups could have hit this. |
| 6 | Note | The upper bound is a clean LP-duality argument, and the construction builds on Skolem's classical cyclic STS (as in B–E Theorem 12). The novelty is the sharp weight and the starter family. Low conceptual risk, but frame it as such. |

## Verified vs unverified

Verified by me (independently):
* The definitions match B–E §2 and §8 (local text) and the Lean `Good`, `STS`, `feasible` and `Lc`.
* Every case of the block-weight inequality, by hand and exhaustively for v <= 400.
* The six S formulas and S < 0 for all admissible 37 <= v < 6000, and distance multiplicity v.
* Optimality of the distance LP: the LP threshold equals U(v) for 19 <= v <= 99.
* Exact small values, by SAT plus exact certificates (table in §3).
* The 18t+7 construction, my own build with my own Skolem sequences, t = 2..8: a genuine STS,
  exactly (5t+3)-good.
* Their generator is a genuine STS and k-good with k >= U−2 at every admissible 37 <= v <= 177,
  and their Skolem formulas are valid for s <= 3000.
* The Lean rebuild (31 s, exit 0), the axioms, and faithful top-level statements. The limit
  argument covers both residue classes.
* Their `check.py`, `certify.py` and `check_text.py` pass.

Not verified:
* A line-by-line hand check of proof.md §3's replacement tables for general t. I rely on
  Lean plus finite brute force to v = 177.
* The internals of the Lean construction lemmas (kernel-checked, statements reviewed).
* Novelty and priority (no network).
* The Skolem citation (1303.3421 Thms 2.1–2.2). It is not needed, because the explicit appendix
  formulas are verified.

Artifacts in this folder: `upper.py`, `small.py`, `one.py`, `lp.py`, `lpexact.py`, `construct.py`, `theirs.py`, `sat.log`, `lean.log`. The venv was deleted after the run.
