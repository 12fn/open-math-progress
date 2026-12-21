# Hostile referee audit: limit law for random signed genome k-break distances

Auditor: Opus (independent code, written from the statement only. Nothing was imported from the grind). Date: 2026-12-21.
Target: `../proof.md` §§1–6 and appendix, `../README.md`, `../TARGET.md`.

## Verdict: SOUND WITH GAPS (mathematics checks out; gaps are significance and compression, not correctness)

I tried to break the cycle-type CLT, the conditioning transfer, the distance formula and the face formula. None of them broke. The architecture is short and every link checks:
1. A uniform matching gives an exact Ewens(1/2) cycle type.
2. A fixed h is handled by a two-step symmetrization plus a C(n,2) multiplicity bound, giving TV = O(n^{-1/2}). That is enough for weak convergence and moments.
3. The residue counts satisfy a joint CLT via truncated factorial moments.
4. d_k = ⌈(n−s)/q⌉, with s a disjoint packing of good groups.
5. LP duality on a single face Y_q, plus O(q) rounding.

The k=2 Gaussian case is completely classical once (3) is in hand, since the cycle count is exactly a sum of independent Bernoulli(1/(2i+1)) variables.

The gaps are about practical meaning and proof compression, not correctness. The biggest point a hostile referee should raise is that **the proved non-Gaussianity is numerically invisible**. At k=5 the limit L₄ has skewness −0.040, excess kurtosis +0.028, and Kolmogorov distance 0.0025 from its best-fitting normal. The finite-n corrections are O(1/√log n) and dominate by an order of magnitude at every realistic n, including n = 10^15. The TARGET's "value" pitch ("tells researchers when a normal approximation fails") is therefore oversold. The theorem is true, but it is irrelevant for practical genome sizes.

## What I did

1. **Read §§1–6 line by line** and re-derived the key steps (notes below).
2. **Brute-force BFS check of the distance formula (9)** (`bfs_check.py`, my own code). I computed the exact k-break distance by BFS over *all* perfect matchings, with moves = replace ≤k edges by any matching on their endpoints. I compared it with ⌈(n−s)/q⌉, with s found by brute-force maximum packing into good groups. Results (`bfs.log`): n=3,4 k=2; n=4,5,6,7 k=3; n=5,6 k=4; n=5,6 k=5. That is **0 failures out of 168,000+ matchings**. (The (3,3,3) group at q=4 needs n ≥ 9, so it is not covered by BFS.)
3. **Literal genome sampler** (`gsim.c`). This builds the actual adjacency matching on 2n extremities against the single-circle reference, either uniform over all matchings or uniform over one-circular-chromosome genomes (a random signed circular order), and traverses the alternating cycles. I also wrote an **exact Ewens(1/2) sampler** using the Feller coupling with geometric skipping, which reaches n = 10^15.
   - At n=1000 the literal mean cycle count is 4.4343 ± 0.0040 (uniform) and 4.4283 ± 0.0040 (h=1), against the exact Σ1/(2i+1) = 4.4356. The variances are 3.195/3.198 against the exact 3.202. ✓
   - Literal (uniform and h=1) vs Ewens at n = 10^4, 10^5, 10^6, for the distance statistics k=2,3,4,5: every two-sample KS ≤ 0.027, with all p > 0.2 (`compare.log`). The model is Ewens(1/2), and conditioning on h=1 has no visible effect. ✓
4. **Trend toward the claimed limits** (Ewens, 200k samples per n, `analyze_feller.log`). Here m₁ = (log n)/2.

| n | k=2 mean / var | k=3 var | k=4 var (limit 1.25) | k=5 mean / var (limit −0.377 / 1.638) |
|---|---|---|---|---|
| 1e3 | +0.527 / 0.931 | 1.251 | 1.558 | −1.05 / 2.85 |
| 1e6 | +0.373 / 0.965 | 1.099 | 1.662 | −0.72 / 2.70 |
| 1e9 | +0.307 / 0.976 | 1.073 | 1.509 | −0.63 / 2.05 |
| 1e12 | +0.263 / 0.978 | 1.051 | 1.436 | −0.61 / 1.92 |
| 1e15 | +0.236 / 0.987 | 1.039 | 1.402 | −0.59 / 1.88 |

   - **k=2 (checked most carefully).** The mean offset equals (log 2 + γ/2)/√m₁ to 3 digits at every n: 0.9817/1.858 = 0.528 and 0.9817/4.156 = 0.236. This is exactly the known O(1) term in E c = H_{2n} − H_n/2. The variance → 1 and the skewness decays like the Poisson 1/√λ. Fully consistent with N(0,1).
   - **k=4.** The variance excess times m₃ is 0.89, 0.86 and 0.88 at n = 1e9, 1e12 and 1e15, so var = 1.25 + 0.87/m. That is consistent with the limit 5/4, with the expected O(1/m) rounding term from ⌊b₂/2⌋ and the ceiling.
   - **k=5.** The variance excess times m₄ is 1.07, 0.99 and 1.03. The mean offset times √m₄ is ≈ −0.40 to −0.44. Both are consistent with the claimed limit (−0.376, 1.638) plus O(1/√m) and O(1/m) corrections. The non-Gaussian *shape* cannot be resolved by simulation, for the reason given above.
5. **Exact certificate data.** I spot-checked `certificates/types.tsv`. The n=16 and n=20, h=1 TV values are 0.009985 and 0.007909, against the appendix prediction e^{-1/2}/(4n) of 0.009477 and 0.007582. The ratios are 1.054 and 1.043 and decreasing, which is plausible.

## Issue table

| # | Severity | Location | Issue |
|---|---|---|---|
| 1 | Significance | §6, TARGET "value" | The non-Gaussianity for k ≥ 5 is proved correctly (the two-exponent variance trick is right), but it is quantitatively tiny. L₄ has KS distance 0.0025 from a normal, skewness −0.04 and excess kurtosis +0.03. Finite-n deviations are ~0.2–0.5 in normalized mean and ~15–25% in variance even at n = 10^15. Any claim of practical relevance to genome comparison should be dropped or heavily qualified. The real practically visible effect is the −E\|G₀−G₊\|/2 ≈ −0.376·√m mean shift, and even that is swamped by O(1) terms at real n. |
| 2 | Gap (convergence rate) | (1), RESULT | Convergence is logarithmic with O(1/√log n) mean offsets. The k=2 offset alone is 0.236 SD at n = 10^15. No rate or Berry–Esseen-type bound is given or claimed, so no error is found, but a user could misread the result as usable for normal approximations at finite n. Recommend stating the explicit k=2 centering E c = H_{2n} − H_n/2 and noting the slow rate. |
| 3 | Gap (dependency) | §4, (9) | The distance formula comes from the supplied base proof and Alekseyev–Pevzner duality. I re-derived both directions on paper: the lower bound via the pooled-group argument, s ↑ ≤ q per move, and the upper bound via sorting ⌈(M−1)/q⌉ per group, with the ceiling bookkeeping checked. BFS agrees on all matchings for n ≤ 7. Groups needing n ≥ 9 (e.g. (3,3,3) at q=4) are verified only on paper. |
| 4 | Expository | §2, multiplicity bound | The swap-functional proof that invariant subspaces containing a nonconstant function have dim ≥ C(n,2) is correct but compressed. Two points are left implicit: the transport of f to each pair-set p uses a fixed partition of vertices into n pairs, and T_i,T_j commute. I checked both. |
| 5 | Expository | §3 | "Exponentiating preserves coefficientwise convergence" is fine because the cumulant series are entire in z, being Poisson. Method of moments + Cramér–Wold ✓. The congruence Σ r b_r ≡ n is correctly noted as harmless. |
| 6 | Minor | §1 (3)–(4) | "E H^d = O((1+log n)^d)" and the asymptotic p_h/p_1 are standard ✓. (5) requires only n ≥ 2 and fixed h. The h-uniform claim is not made, which is correct. |
| 7 | Unverified extra | Appendix (16) | The sharp TV ~ e^{-1/2}/(4n) is not needed for the theorem. I spot-checked it only against the exact n ≤ 20 tables (ratio 1.04–1.05, trending to 1). I did not re-derive the fourth-order dimension bound or the edge-indicator projection in detail. |

## Key steps checked

- **Ewens(1/2):** the count n!/∏(j!)^{a_j}a_j! · ∏(2^{j−1}(j−1)!)^{a_j} gives weights w_j = 1/(2j) and normalizer a(n) = C(2n,n)4^{−n} ✓. H = Σ Bernoulli(1/(2i+1)) ✓, and the simulation matches exactly.
- **Symmetrization:** the stabilizer of B acts transitively on {J : c(B,J)=1}. So the conditional type law is row B of P₁P_h ✓. ‖P_h−Π‖²_F = 1/p_h − 1 ✓. ‖P₁−Π‖²_op ≤ (1/p₁−1)/C(n,2) ✓. Cauchy–Schwarz gives (5) ✓. ε_{n,h} = Θ_h(n^{-1/2}(log n)^{-(h−1)/2}) → 0 ✓.
- **Means:** λ_r = Σ_{j≤J, j≡r (q)} 1/(2j) = (log n)/(2q) + O(1+t) ⇒ m = (log n)/(2q) ✓. b₀ is irrelevant, b₁ enters with coefficient 1, and the residues in R enter via the face. The centering q·m/2 = m + m(q−2)/2 uses Σ_{y∈Y_q} y = (q−2)/2 ✓.
- **Face:** pair constraints y_r + y_{1−r} ≥ 1 together with y⁰ = ½ feasible give Y_q = {pairs tight} ✓. Domination of D_q by Y_q (lowering via subadditivity, dividing a slack pair) ✓. Hence F(b) = min_{Y_q} b·y for *every* b ≥ 0. This is the step that makes the min-over-face formula exact, not just local, and it's right. The integer loss is ≤ q−2 (Carathéodory) and the ceiling loss ≤ q−1 ⇒ (14) ✓. The q=4 face is the segment (0,1)–(2/3,1/3), giving L₄ = Z₁ + min(Z₃, (2Z₂+Z₃)/3) ✓.
- **Non-Gaussian:** y⁺ = y⁰ + (e₂ − e_{q−1})/6 ∈ Y_q for q ≥ 4 (all coordinates ≥ 1/3, so groups of length ≥ 3 cost ≥ 1) ✓. v₊ − v₀ = 1/18 ✓. The exponential-moment contradiction is valid ✓.
- **Moments:** the 1-Lipschitz map plus moment bounds (6) transferred through (5) with F = ‖W‖^d, then UI ✓.

## Verified vs unverified

**Verified (independently):**
- Distance formula (9) by exhaustive BFS for n ≤ 7 (k=3), n ≤ 6 (k=4,5) and n ≤ 4 (k=2).
- Literal uniform and one-chromosome random genomes have the Ewens(1/2) type law, and the distance statistics match Ewens at n up to 10^6.
- Exact first two moments of the k=2 cycle count. The k=2 mean offset is quantitatively explained by log 2 + γ/2.
- The trend of mean, variance and skewness toward the claimed limits for k=2,3,4,5, out to n = 10^15. The k=4 and k=5 variance excess scales as 1/m.
- Limit constants: Var L₃ = 5/4. For L₄, mean −0.3761 (formula) against −0.3755 (MC), and variance 1.635.
- Proof logic of §§1–6.

**Unverified:**
- The appendix's sharp TV and χ² asymptotics, beyond a spot-check of n ≤ 20.
- The Lean files (not rebuilt).
- The vertex certificates for q ≥ 6. I hand-checked only q = 4 and 5.
- The distance formula for packings needing n ≥ 8 (paper only).
- Non-Gaussian shape at k ≥ 5 cannot be confirmed by simulation (see issue 1). It rests on the proof, which I checked.

## Files

- `gsim.c`: literal and Feller samplers
- `bfs_check.py`, `bfs.log`
- `analyze.py`, `analyze_feller.log`
- `compare.py`, `compare.log`

The raw sample files, binaries and venv were deleted. They are regenerable from `gsim.c` with the seeds in the commands (Feller seed = n; literal seeds 21/22/23).
