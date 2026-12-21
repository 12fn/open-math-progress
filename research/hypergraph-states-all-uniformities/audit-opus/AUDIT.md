# Hostile referee audit: complete k-uniform hypergraph states, unrestricted product overlap

Auditor: Claude Opus 5.5 (independent referee pass), 2026-12-21.
Object: `README.md` and `proof.md` in this folder. Claim: let M_N be the maximum of
|⟨φ_1⊗…⊗φ_N|H_N⟩| over arbitrary complex product states, where H_N = 2^{-N/2}Σ_x(−1)^{C(|x|,k)}|x⟩.
Then k = 2 is the only plateau, with M_N = 1/√2 for every N ≥ 2. Every k > 2 has a nonzero algebraic
first correction M_N − C ~ a N^b λ^N in every class N mod 2D, given by the closed rule in README.md.

## Verdict: **SOUND**

I tested the closed rule numerically. My code builds H_N directly from binomial signs and does not
use the proof's Fourier formulas. I compared M_N from high-precision symmetric optimisation, and from
unrestricted product optimisation with many starts, against the rule. It matched in every residue
class I tested, and the sign of every correction matched. I read the proof in full and checked the
key steps. I found no gap that affects the classification. One additional claim (§9, uniform cutoff)
is only spot-checked, and its convergence is logarithmically slow. That is flagged below but is not
an error.

## 1. k = 2 (checked analytically and numerically)

For k = 2 the sign pattern is (+,+,−,−) with period 4. The Fourier coefficients are c_1 = (1−i)/2 and
c_3 = (1+i)/2, with c_0 = c_2 = 0. So H_N = c_1u_1^{⊗N} + c_3u_3^{⊗N}, where u_1 ⊥ u_3. For any product
bra, |overlap| ≤ (1/√2)(∏|α_n| + ∏|β_n|) ≤ (1/√2)(|α_1||α_2| + |β_1||β_2|) ≤ 1/√2 by Cauchy–Schwarz,
and equality holds at u_1. So **M_N = 1/√2 exactly for every N ≥ 2**. Numerically, unrestricted ALS
gives 0.70710678118654(7±1) for N = 2…40 (`work/als.txt`).

## 2. Independent numerics

* **Symmetric optimum** (`work/hg.py: sym_max`). I maximised over φ^{⊗N} with
  φ = (cos a, e^{ib} sin a), evaluating the overlap as 2^{-N/2}Σ_t C(N,t)s(t)x_1^{N−t}x_2^t. I used a
  global grid, then damped Newton at 30–80 digits from every near-maximal grid peak.
* **Unrestricted products** (`general_max_ALS2`). I ran alternating maximisation over N independent
  complex qubit bras, using an exact Hamming-weight transfer with no symmetric assumption, from 12
  random starts at each (k, N). The run covered k ∈ {2,3,4,5,6,9} and N ∈ {2,…,40} (14 lengths).
  **ALS never exceeded the symmetric optimum.** The largest excess was 1.2e-15, which is rounding.
  One start got stuck lower at k = 6, N = 16, which is a local maximum. This supports the
  symmetric-product reduction of §2.
* **Rule vs numerics.** I implemented the rule from README.md myself (`rule()` in `hg.py`) and report
  the ratio (M_N − C)/(a N^b λ^N), taken at the largest N per class:

| k | type | D | classes tested | N range | ratio at largest N per class |
|---|---|---:|---|---|---|
| 3 | h+1, all 4 rays tie | 4 | all 8 | 3–120 | 1.0000000 in all classes (b=1 classes 0,4 included) |
| 4 | power of two | 8 | all 16 | 4–120 | b=0 classes: 1.000000. b=1 classes (1,5,9,13): 1.05, converging like 1 + 5.8/N (1.119 at N=49 → 1.052 at N=113) |
| 5 | h+1 | 8 | all 16 | 5–120 | 1.000–1.007. b=1 classes 0,8: 0.99999 |
| 6 | w=2, F={1} | 8 | all 16 | 6–120 | 0.991–1.005. b=1 classes 1,9: 0.99999. Negative classes 0,10–15 negative, as predicted |
| 7 | w=3 | 8 | all 16 | 7–40, 200–215 | 0.999997–1.000003. b=1 classes 2,10: 1.0000 |
| 8 | power of two | 16 | all 32 at N ≤ 40; classes 16–31 at N = 400–415 | 8–40, 400–415 | at N ≤ 40 not asymptotic (ratios 0.05–4.3). At N = 400–415: b=0 classes 1.000000 with the predicted signs, b=1 classes 19 and 27 give 1.06 |
| 9 | h+1 | 16 | all 32, at N ≤ 40 and again at N = 320–351 | 9–40, 320–351 | at N ≤ 40 ratios 0.69–2.3 (pre-asymptotic). At N = 320–351 ratios 0.9996–1.08 (worst in classes 1, 15 and 17, next to cancellation), b=1 classes 0 and 16 give 0.9997 |

The README's example for k = 6 also holds: class 0 approaches 1/2 from below at rate cos^N(π/8), and
class 1 approaches from above with an N cos^{2N}(π/8) term. **No class for k > 2 had
M_N − C ≈ 0** (no plateau). The sign predicted by the rule matched the numerics in every class at
large N.

Caveat, which is expected but worth stating: for D = 16 (k = 8…15), N ≤ 40 is far from asymptotic.
At k = 8, N = 12 the correction even has the opposite sign to the rule. The theorem is only
asymptotic ("eventual"), so this is not a counterexample. Anyone quoting the rule at moderate N
should take note of it.

## 3. Proof review

* **§2 symmetric reduction.** This is the polarization T(u,v) = p_+T(w_+,w_+) − p_−T(w_−,w_−) with
  p_+ + p_− = 1, combined with an auxiliary maximisation of Σ|⟨φ_a,φ_b⟩|² and the parallelogram law.
  I checked it: it is a correct, self-contained proof valid for N ≥ 2. It does not depend on the
  stabilizer.
* **Fourier rays.** s(t) depends on t mod D by Lucas. Formula (9) and its phase
  e^{-ij(D+k−1)θ} and prefactor p = 2^{1−w} are correct (re-derived). c_1 = R e^{-i(k−1)θ}, using
  e^{-iDθ} = −1. The tie sets J in §5 are correct.
* **§3 localization and peak estimate.** The second-largest one-site modulus is at most
  √((1+ρ)/2), which forces the maximiser into a 1/N-disk around a ray in J. Strict concavity plus
  the quadratic comparison give |M² − |A|² − N|B|²| ≤ 2N|B|²T/|A|², with T = O(Nρ^N). This error
  vanishes when B = 0, as TARGET.md requires. I read it and the inequalities chain correctly (Lean
  also claims this step).
* **§6–7 leading terms.** A_0 = C + 2R cos x ρ^N + O(cos^N 2θ). b = 1 is needed exactly when
  cos x = 0, and then |A|² − C² = O(cos^N 2θ) = o(Nρ^{2N}) because cos 2θ < cos²θ. Hence a = g²/(2C).
  For k = h+1, the relation A_h = 1 − A_0 gives the |cos x|. The power-of-two expansion (13) has
  nonzero slope since m < 1. All of this is confirmed by the numerics above.
* **"Nonzero in every class".** In each branch the coefficient is either 2R|v| or ±C(1−m)cos y with
  the cosine nonzero, or, when the cosine vanishes, a positive square g²/(2C) times N. R > 0 because
  h ∉ F. So the correction is nonzero in every class for k > 2. Correct.
* **§4 plateau test.** Eventual equality forces the Fourier support onto one antipodal pair, which
  happens only for k = 2. Correct by the smallest-base argument.
* **§9 uniform cutoff (an additional claim, not part of the target).** I spot-checked (15) for
  k = h+1, N ≡ 1 mod 2D, with D = 16…256 (`work/unif.py`). The measured ratio Q matches the
  finite-D quantity 1 + NHτ to 4–5 digits (for example D = 256 gives 1.51742 vs 1.51754). That
  quantity tends to 1 + (4/π²)e^{−z} only at rate (log log D + z)/log D. At D = 256, z ≈ 0, the value
  is still 1.517 against the limit 1.394. The limit statement is consistent, but convergence is very
  slow, and §9 is otherwise unverified.

## Issue table

| # | Severity | Location | Issue |
|---|---|---|---|
| 1 | Minor (presentation) | README.md | The rule is purely asymptotic per class, and for D ≥ 16 the onset is at N in the hundreds. At N ≤ 40, k = 8 has ratios from 0.05 to 4.3 and one sign reversal. No effective onset is stated. Scope says so, but the headline doesn't. |
| 2 | Minor | proof §9 (15) | The boundary limit is approached only logarithmically: 1.517 vs 1.394 at D = 256. The claim is correct as a limit, but numerical illustrations of it would mislead. It is extra to the target and only partially verified. |
| 3 | Minor | proof §4 | "Exact zero testing" in Q(ξ) is only described. Their `checks/` implements it, but I did not re-run it. The closed rule makes this moot for the binary sign problem. |
| 4 | Info | lean/ | Lean covers only the local disk estimate and the limit. The global reduction, the Fourier calculation and the classification are paper proofs, and I verified those by reading and numerics. |
| 5 | Info | — | Priority and novelty were not assessed. |

## Verified vs unverified

**Verified (by me):**
- k = 2: M_N = 1/√2 exactly for N ≥ 2 (analytic proof plus ALS at N = 2–40).
- The symmetric reduction holds: unrestricted ALS never beat the symmetric optimum, at k ∈ {2,3,4,5,6,9}
  and N ≤ 40. The polarization proof also checks out.
- The closed rule's leading term (a, b, λ) and its sign in every residue class for k = 3, 4, 5, 6, 7
  (N up to 120 or 215), k = 9 in all 32 classes at N = 320–351, and k = 8 in classes 16–31 at
  N = 400–415.
- There is no plateau for any k > 2 tested.
- The Fourier formula (9), the tie sets J and the expansions (11) and (13), by hand.
- The §9 (15) mechanism Q ≈ 1 + NHτ, for D ≤ 256.

**Unverified:**
- The k = 8 classes 0–15 at large N, and k = 12 (both cut for time).
- The authors' 2 ≤ k ≤ 32 exact table was not re-run.
- The Lean files were not re-run.
- The full §9 proof, including the second obstruction.
- Novelty.

Work files are in `audit-opus/work/`. The venv was deleted after the run.
