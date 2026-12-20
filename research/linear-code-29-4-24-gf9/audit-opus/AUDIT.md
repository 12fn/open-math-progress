# Adversarial audit: no [29,4,24] code over GF(9) (Opus referee, 2026-12-19)

## Verdict: SOUND

I checked the paper proof (Sections 1–5) line by line and found no mathematical error. The planar claim (Section 7) is confirmed by my own exhaustive search, which shares no code, normalisation or case split with the authors'. Attainment and Griesmer are confirmed by my own arithmetic. The Lean development rebuilds cleanly, and the main theorems use only the standard three axioms, with no planar premise.

## 1. Paper proof, line by line

**§1 Columns and projections.** Correct.
- A hyperplane is a word's zero set, and d ≥ 24 at length 29 means at most 5 zeros.
- The 2-space count `10b + (29−b) ≤ 50` gives b ≤ 2. This kills zero columns and proportional pairs, and makes every triple independent (no three collinear).
- Projecting from P gives 28 distinct points with at most 4 per line.
- The all-good contradiction: every triple would lie in a 5-point plane, so 10 | C(29,3) = 3654. It doesn't. ✓

**§2 Local counts.** I re-solved the three equations by hand: b2 = 3k−6f, b3 = 8f−3k, b4 = 63+k−3f, b1 = 28−k. All three identities check.
- The per-point deficiency Σ(4−j) = 3 forces at most one tangent or 2-secant per point. That gives b1+2b2 ≤ 28, hence k ≤ 12f/5. Together with b2 ≥ 0, this proves (1).
- H's values are 1−j mod 3. So p = f+b3, m = b2, support 3f, and p > m whenever f > 0. ✓
- Dual-line sums: each v ≠ Q contributes 9 ≡ 0. ✓

**§3 Small support (f ≥ 7 for bad points).** Checked every step:
- There is no line with exactly one support point, and some line has three or more (otherwise all pairs would have opposite signs).
- An empty parallel class exists in both sub-cases.
- Degree division gives a polynomial of degree ≤ t−1, and it is nonzero on occupied lines because h(c,·) ≠ 0 there. So W ≥ t(10−t) ≥ 16 for 2 ≤ t ≤ 8, which forces t = 1.
- The two-line endgame forces 9 points of each sign, so p = m, a contradiction.
- One step is left implicit: a supported point of L outside M exists. It does, since L has ≥ 3 support points and only one lies on M. ✓

**§4 Global moments.** The combination 10,−6,3,−1 has coefficients 10, 4, 1, 0, 0, 0 for i = 0..5, and the right-hand side is 8200−15834+12180−3654 = 892. ✓
- a1 = F and 2a2 = 812−D, so 10a0 = 486−4F+D/2 ≤ 486−14F/5.
- That gives F ≤ 173, at most 24 bad points, and at least 5 good ones. ✓

**§5 Five good points.**
- The restriction of G to x(P) = 0 is H_P. Functional vanishing implies polynomial vanishing because each individual degree is ≤ 8 < 9.
- The monomial shape `x_i x_j x_k^3 x_l^3` follows from ℓ^8 = ℓ^2(ℓ^3)^2 and Frobenius.
- Independent case: G = x1x2x3x4·Σc_ij x_i²x_j². The fifth point has ≥ 3 nonzero coordinates (no three collinear), so the relabeling with ab ≠ 0 is legitimate. The coefficient extraction x2⁴ → c12, x3⁴ → c13, x2x3x4² → 2ab·c14 is correct.
- Coplanar case: u appears in at most one slot, giving exactly the displayed u- and u³-terms. The 4th point has all three coefficients nonzero, so x = ay+bz with ab ≠ 0. B = C = A = 0 and D' = E = J = 0, so G is independent of u.
- The 24 outer points then have identical (p,m), hence identical (f,k) via p+m = 3f. With 24f ≤ 173 this forces f = 7, then k ∈ {14,15,16}, and 10a0 = 12k−186 ∈ {−18,−6,6}. None is a nonnegative multiple of 10. ✓

**§7 counting lemmas, used by the planar route.**
- f > 0 ⇒ k ≥ f+7 ⇒ f ≥ 5. ✓
- The f = 5 equality case: every positive pair lies on a dual line with exactly 3 positives and no negatives. A non-empty-line positive completes at most 2 pairs of the 5 empty-line points (completed pairs are disjoint), and 8 < 10. So with no three empty lines concurrent, f ≥ 6. ✓

## 2. Independent planar exhaustion (`plane.c`, my own code)

Claim verified: **no 28-set in PG(2,9) with ≤ 4 points per line has an empty line.** This uses f > 0 ⇒ f ≥ 5 from §7 counting and, in general position, f ≥ 6.

- **Construction from scratch.** My own GF(9) = F3[i] (I verified the inverses, i² = −1, and that 2+i has order 8). I built the 91 points and 91 lines and asserted 10 points per line, 10 lines per point, and exactly one line through each pair of points.
- **My own normalisation**, which differs from the authors'. Any 3 of the empty lines are either concurrent or a triangle.
  - Type C: some three are concurrent. Normalise their normals to (100),(010),(110).
    - If a 4th empty line passes through the same point (7 choices), take every 5th line: 609 configs, all immediately infeasible since the capacity is 24 < 28.
    - Otherwise, dual translations fixing the dual line n3 = 0 pointwise are transitive on the rest, so n4 = (001) and the 5th line is arbitrary: 87 configs.
  - Type F6: no three concurrent. Normalise to a frame (100),(010),(001),(111). Then take every unordered pair {x,y} keeping all six lines in general position: 441 configs.
- **Search.** Bitset DFS over the remaining points. Pruning is Σ over each pencil of min(room, free points), applied at every pencil centred on a removed point.
- **Result:** 1,137 configurations, about 9.98 × 10⁹ nodes, **0 solutions** (`run28_shard{0..3}.log`).
- **Positive and negative controls on the search engine.**
  - CAP=5 finds and independently re-verifies 28-point solutions.
  - Pruned and unpruned runs give identical solution counts: 785,844 for target 7, cap 2, on a test config.
- This confirms the planar statement independently of `cert/plane.txt`, `check/plane.py` and `leaves.cpp`. My leaf counts are much larger than theirs because I use less symmetry. That's expected and not a discrepancy.

## 3. Attainment and Griesmer (`code_check.py`)

- I enumerated all 9⁴−1 messages against `cert/generator.txt`, with my own F3[i] arithmetic and the digit convention a+3b ↦ a+bi.
  - Minimum weight over all 30 columns: **24**, so this is a [30,4,24] code.
  - Minimum weight over the first 29 columns: **23**, so this is a [29,4,23] code.
  - Weight distribution at length 29: A23 = 624, A24 = 992, A25 = 1384, A26 = 1296, A27 = 1008, A28 = 968, A29 = 288. These sum to 6560 = 9⁴−1.
  - Positive minimum weight implies rank 4.
- Griesmer: Σ⌈24/9^i⌉ = 24+3+1+1 = 29. So n_9(4,24) ∈ {29,30} a priori, and the exclusion plus the [30,4,24] code gives 30. d_9(29,4) = 23 follows from the [29,4,23] code. ✓

## 4. Lean

- I copied all 15 modules into `leanbuild/` and rebuilt them against FC Mathlib (Lean 4.33.1). All compile with no errors; `Witness` takes 62 s, the rest under 10 s each.
- `Nine.exact_bounds`, `Nine.no_29_4_24` and `Nine.upper_bound` depend only on `[propext, Classical.choice, Quot.sound]`. There is no sorry, native_decide, axiom, implemented_by/extern/opaque, or kernel-skip option.
- **Statement fidelity.** `exactCode K n d` means a 4-dimensional submodule of K^n whose nonzero words all have weight ≥ d, with one of weight exactly d. `exact_bounds` says IsGreatest {d | exactCode K 29 d} = 23 and IsLeast {n | exactCode K n 24} = 30, for every field with 9 elements. That is the claim.
- `upper_bound` takes 29 arbitrary functionals on any 4-dimensional space and has **no planar hypothesis**. `Reduction.exclusion (planar : Planar K)` is a separate, unused route.

## Issues

| # | Location | Severity | Issue |
|---|---|---|---|
| 1 | `lean/Reduction.lean` lines 3–4 | Cosmetic | The header comment still says "The planar predicate is checked outside Lean", but the main theorem doesn't use `Planar`. This is a stale comment that could mislead a reader about the trust base. |
| 2 | `lean/Exact.lean` `no_29_4_24` | Low (wording) | It is literally ¬(min distance *exactly* 24). The stronger "no code with d ≥ 24 at length 29" follows immediately from `code_upper`, which is proved, but it isn't stated as a separate theorem. This is fine mathematically. |
| 3 | `proof.md` §3, two-line endgame | Low (exposition) | The existence of a supported point of L outside M (L has ≥ 3 support points, M meets L once) is used without comment. |
| 4 | `proof.md` §7 | Low (exposition) | The coverage of the six-line frame extensions is justified by the verifier's closure computation, not by a written argument. My search makes this moot because I enumerate all extensions without reduction. |
| 5 | `lean/run`, RESULT reproduction | Cosmetic | `$FC/.lake/build/lib/lean` doesn't exist on this machine (only the packages are built). The path entry is harmless. `check.sh` and `verify.sh` create build directories inside the result folder. I didn't run them, so I left the folder untouched, and rebuilt and checked in `audit-opus/` instead. |
| 6 | Provenance (Kumegawa–Okazaki–Maruta table, Grassl entry) | Not checked | I had no network, so I couldn't confirm that the literature listed this as open. That affects novelty, not correctness. |

## Files

- `plane.c` → `plane`: independent planar exhaustion. Logs in `run28_shard*.log`. Run as `./plane 28 4 <shard> <nshards>`.
- `code_check.py`: generator weights and Griesmer.
- `leanbuild/`: rebuilt Lean copy, `build.sh`, `build.log`.
