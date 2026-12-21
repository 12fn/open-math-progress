# Hostile audit: self-testing classification of the 39 Werner–Wolf four-party orbits

Auditor: Opus 5.5 (independent referee pass), 21 Dec 2026. Scope: README.md, proof.md, geometry.md, verify.py, walsh.py, stabilizers.py, and the base cross-checks. All of my own computations are in this folder (`indep.py`, `flat.py`, `check383.py`, `dim.py`, with logs). None of them imports project code.

## Verdict: **SOUND WITH GAPS**

The classification (15 exact, 14 second-order robust, 24 not self-tests), the 2-point, 4-point and continuous structure of the maximum sets, the Hessian ranks and the word counts 24,608 and 24,352 all reproduce in a from-scratch computation. I could not break any row. The gaps are about the **source and framing**, not the numbers:

* I could not consult the Miller–Shi text, because network access was not allowed.
* The robustness criterion is stated as an equivalence without justification.
* The exact modular certificates were replayed, but I did not re-derive them independently.

## 1. Criteria (Miller–Shi, arXiv:1207.1819)

What the project uses, restated from TARGET.md and proof §1, is a criterion for n-player XOR games with **binary inputs** (two settings per party) and the game polynomial $P(z)=\sum_s\beta_s z^s$:

* **Exact self-test** holds iff $\max|P|$ on the torus is attained at exactly one conjugate pair $\pm\theta$ (mod $2\pi$), with every local $\theta_k\notin\pi\mathbb Z$.
* **Robust (second-order)** means, in addition, a nonsingular Hessian at the maximum.

My assessment of each point:

* **Coverage of 4-party, 2-setting games.** Miller–Shi treat n-player binary-input XOR games for general n, so n = 4 with 2 settings is in scope. A full-correlation inequality with real coefficients $\beta_s$ (zeros allowed) is an XOR game: the distribution is $|\beta_s|/\sum|\beta|$ and the parity is $\operatorname{sgn}\beta_s$. A positive rescaling changes nothing. **OK.**
* **Standard notion.** "Self-test" here means the usual Miller–Shi notion: the optimal strategy is unique up to local isometry. For an optimal GHZ/XY-plane strategy, $\cos\theta_k$ is a local invariant, because $\{A_0,A_1\}=2\cos\theta_k$. So two non-conjugate maximizers really are inequivalent strategies. An axis ($\theta_k\in\pi\mathbb Z$) lets party k play deterministically while the others share a 3-qubit GHZ state, which is a second optimal strategy. Both exclusion mechanisms are therefore genuine. **OK.**
* **The 5-angle form.** The project's 5-angle $Z=\Re(e^{i\theta_0}P)$ is equivalent to the 4-angle $|P|$ formulation. At a maximum $Z_{00}=-|P|\neq0$, and the Schur complement gives $\operatorname{rank}H_5=1+\operatorname{rank}H_4(|P|)$. The maximum sets are in bijection. **OK.**
* **Unverified against the source.** I could not check the exact proposition numbers or wording. Proof §1 says "These are equivalences" for both conditions. As I recall Miller–Shi, the Hessian condition is a *sufficient* condition for $O(\sqrt\varepsilon)$ robustness, not a characterization. TARGET.md *defines* "second-order robust" as Hessian nonsingularity, so the table is correct by definition. The "equivalence" sentence should still be softened or sourced. Proof §7 partly backs up the 383 "No": the score loss is quartic along a line, so near-optimal angle deviations scale as $\varepsilon^{1/4}$. I confirmed the sharp constant numerically (below).

## 2. My own checks (independent code)

`indep.py` enumerates the orbits from scratch under input swaps, output-flip characters, negation and party permutations. It finds 39 orbits covering 65,536 words, with the same minima as README.md. It then ran 3,000 BFGS multistarts per row on $|P|^2$, clustered the maxima on the torus, and computed the 5×5 Hessian of $Z$ at each one.

| Row | Class claimed | My result |
|---|---|---|
| 1, 7, 22, 23, 278, 279, 280, 283, 286, 287, 318, 319, 360, 6014 (**all 14**) | Yes/Yes | Exactly 2 clusters (±θ) each, no local angle in πℤ, rank 5. M matches the base table, e.g. 6014: 2√2, 23 and 278: √5, 318: 2. |
| 383 | Yes/No | 2 clusters at ±(π/2)(1,1,1,1); spread of near-max points is 2e-4 after polishing. Exact sympy Hessian at ±(π/2)·1₅: char. poly λ(2λ+1)²(λ²+4λ+1)/4, **rank 4**, kernel (0,1,1,1,−1). Profile along the kernel is (sin²h+2)cos h = 3cos h − cos³h ✓. On spheres of radius r = 0.2…0.02 the minimum loss/r⁴ is 0.0469, which equals 3/64, the straight-line value (r = 2h). So the maximum is **isolated, with quartic flatness**. |
| 318 (control) | Yes/Yes | Same maxima as 383, rank 5 exactly; char. poly (2λ+1)²(4λ³+20λ²+9λ+1)/16. Profile 2cos h ✓. |
| 24 | No | Unique pair at (π/2, π/2, −π/2, **0**): physical axis in party 3. Exact rank 4. The exclusion is genuine (axis). |
| 300, 317 | No | 2 clusters, each with a physical axis (θ₁ = 0 and θ₀ = 0 respectively), rank 5 ✓. |
| 25, 27, 30, 281, 282, 303, 363, 367, 854 | No | 4 clusters (two non-conjugate pairs), rank 5, no axis. **Witnesses:** 25 has \|θ₀\| = 1.3400 vs 2.3872, so cos θ₀ differs and the strategies are inequivalent. 27 has \|θ₁\| = π/4 vs 3π/4. 281 has \|θ₀\| = 0.9067 vs 2.2349. 854 has θ = (π/2)(1,−1,−1,1) vs (π/2)(1,1,1,1). |
| 874 | No | 4 clusters, each with an axis (θ₀ ∈ {0, π}) ✓. |
| 3, 6, 301, 831, 1647 | No | Thousands of distinct maximizers, rank 4 everywhere, local PCA dimension 1 ✓. |
| 15, 60, 105, 857, 1632 | No | Thousands of distinct maximizers, rank 3, so the nullity is 2. Too sparse for PCA at radius 0.15, but they are consistent with the support reduction in geometry §3. |
| 0 | No | P = 1, a 4-torus, rank 1 ✓. |

Supplementary tallies also check out: 18 rows have 2 maxima, 10 have 4 and 11 are infinite.

## 3. Sign-word counts

These come from my own orbit enumeration (`orbits.json`):

* exact = Σ sizes of the 15 rows = **24,608** ✓
* robust = Σ sizes of the 14 rows = **24,352** ✓
* 383 has an orbit of 256 words.

## 4. Their verifiers

All of these pass (logs in this folder):

* `verify.py` (2.8 s)
* `walsh.py` (1.9 s)
* `stabilizers.py`: 10,196 signed maps
* base `crosscheck.py` and `mutate.py`: 6,120 minors and 972 evaluations; 864 Gram edits were rejected.

## Issue table

| # | Severity | Issue |
|---|---|---|
| 1 | Medium (framing) | Proof §1 says the Miller–Shi conditions "are equivalences" for robustness too. As far as I recall, the Hessian condition is sufficient for O(√ε) robustness but not necessary. "Second-order robust" is the TARGET's definition (Hessian nonsingular), so the table is right, but the text should say "fails the Hessian criterion" and not imply 383 is provably non-robust in the Miller–Shi sense. §7 (ε^{1/4} angle deviations) is a heuristic in the right direction, not a theorem about strategy robustness. |
| 2 | Medium (unverified) | I could not check the proposition numbers or wording of Miller–Shi (no network). The criterion as used is the standard one I recall, but it has not been checked against the text. |
| 3 | Low | The modular determinant certificates (proof §4) and the codimension bounds mod 101 (geometry §1) were replayed through the project's own code. I did not independently re-derive them. My numerics agree with every conclusion they support. |
| 4 | Low | The dimension-2 sets (15, 60, 105, 857, 1632) were confirmed only through rank 3 / nullity 2 plus non-isolation, not through a full PCA. These rows are excluded either way. |
| 5 | Low | PRIOR.md cites arXiv 2608.11139 and 2612.25647; I did not screen them. The novelty gate still applies before publication. |
| 6 | Info | Despite the 30-minute red flag, I found no curated tests, no fake passes and no mismatch between the claims and the computations. The component lemma (proof §2) is correct: the cross term with the rest of the block is linear in q, so strict convexity survives. |

## Verified vs unverified

**Verified (independently):**

* The orbit partition and its 39 minima.
* The word counts.
* All 39 maximum values.
* The maximum-set structure (2, 4 or continuous) for every row.
* Axis status at the maxima.
* Hessian ranks for all rows (exactly for 24, 318 and 383).
* 383's flat direction, its quartic profile and its isolation.
* Explicit inequivalent witnesses for 25, 27, 281 and 854.
* Their verifier suite passes.
* The component lemma.

**Unverified:**

* The Miller–Shi text: proposition numbers, and whether the robustness condition is iff or only sufficient.
* An independent re-derivation of the modular and mod-101 certificates (only replayed).
* Full proof-reading of geometry §4 (the 301 curve and the 857 surface); only numerical dimension and rank agree.
* Prior-work novelty.
