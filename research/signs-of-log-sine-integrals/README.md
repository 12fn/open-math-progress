# Signs of the integrals of (ln t)^j sin t / t

**In short.** The curve sin t / t runs in waves that get smaller and smaller, and the area under it from 0 to infinity (parts below the axis count as negative) is π/2. Now multiply it by the natural logarithm of t, once, twice, three times, … The areas become −0.9067, 1.8153, −6.3156, 23.589, … **Do the signs alternate for ever?** Jun-Lei Li, Chun-Ying He and Feng Qi conjectured this in 2026, after they had computed the first eight areas. **Yes.** The idea: between 0 and 1 the logarithm is negative, so this part has the wanted sign, and it is large. The waves after 1 cancel in part, and what is left is too small to change the sign.

> **Status (23 December 2026):** Theorem 1 is proved in [Lean 4](lean/README.md). An AI session refereed the first proof, with the gamma function, and found the one below; the AI session that wrote this page checked it again. Another AI session refereed this page and compared the Lean statements with the paper. No human expert has checked anything. It is a short exercise with standard tools, and it may be known. More: [checking](#checking), [prior work](#prior-work).

## The statement

For j = 0, 1, 2, … let I_j = ∫₀^∞ (ln t)^j (sin t / t) dt. This means the limit of the integrals over (0, R) for R → ∞; the integral does not converge absolutely.

**Theorem 1.** (−1)^j I_j > 0 for every j ≥ 0. If j ≥ 1, then in fact (−1)^j I_j > 0.24 · j!.

## The proof

**j = 0.** I₀ = π/2 is well known. From here on let j ≥ 1.

**The part on (0, 1).** Here −ln t > 0, and sin t ≥ t − t³/6. With t = e^(−u) one gets ∫₀¹ tⁿ(−ln t)^j dt = j!/(n+1)^(j+1). So

(−1)^j ∫₀¹ (ln t)^j (sin t / t) dt ≥ ∫₀¹ (1 − t²/6)(−ln t)^j dt = j! (1 − 1/(6·3^(j+1))) ≥ (53/54) j!.

**The part after 1.** Put g(t) = (ln t)^j / t. Then g′(t) = (ln t)^(j−1) (j − ln t)/t². So g rises from 0 at t = 1 to its maximum M = (j/e)^j at t = e^j, and then falls to 0. For R ≥ e^j integration by parts gives

∫₁^R g(t) sin t dt = −g(R) cos R + ∫₁^R g′(t) cos t dt.

The size of the right side is at most g(R) + ∫₁^R |g′| dt = g(R) + M + (M − g(R)) = 2M. The integral of |g′| over (1, ∞) is finite and g(R) → 0, so the limit for R → ∞ exists. Its size is at most 2M.

**M is small: e·(j/e)^j ≤ j!.** For j = 1 both sides are 1. From j to j + 1 the left side is multiplied by (j+1)(1 + 1/j)^j / e, which is at most j + 1, and the right side by j + 1.

**Together.** (−1)^j I_j ≥ (53/54) j! − 2M ≥ (53/54 − 2/e) j! > 0.24 · j!. ∎

## Remarks

The bound in Remark 1 is proved in Lean. Everything else here is by hand.

1. **The size.** As sin t ≤ t, the part on (0, 1) is at most j!. So for j ≥ 1 the number (−1)^j I_j differs from j! by at most j!/(6·3^(j+1)) + 2(j/e)^j. By Stirling's formula (j/e)^j / j! ≤ 1/√(2πj), so (−1)^j I_j / j! → 1. This fits the value I₇ = −5038.98… in the paper; −7! is −5040.
2. **The first proof, in short.** The paper uses the classical formula ∫₀^∞ t^(z−1) sin t dt = Γ(z) sin(πz/2) for −1 < z < 1 (at z = 0 the value is π/2). Put z = −s and expand t^(−s) = e^(−s ln t) in powers of s. (We leave out why this may be done term by term.) So for |s| < 1 the sum of all (−1)^j I_j s^j / j! is (π/2) · Γ(1−s) · sin(πs/2)/(πs/2). In the logarithm of the last two factors the coefficient of s is Euler's constant. That of s^k is ζ(k)/k for odd k ≥ 3 and (1 − 2/2^k) ζ(k)/k for even k. All are positive, so the sum has only positive coefficients.
3. **What is not treated.** The paper also suggests to study I(z) = ∫₀^∞ (sin t / t)(ln t)^z dt for complex z. We do not treat this second question.

## Prior work

**The source:** J.-L. Li, C.-Y. He, F. Qi, *A new determinantal formula and a new recursive relation for coefficients in the Maclaurin expansion of the reciprocal of the gamma function*, J. Math. Inequal. 20 (2026), no. 3, 967–978, [doi 10.7153/jmi-2026-20-57](https://doi.org/10.7153/jmi-2026-20-57). Remark 3 on page 974, after the numbers I₁ to I₈:

> These values motivate us to conjecture that (−1)^j I_j > 0, j ∈ N₀.

I₀ and the formula behind Remark 2 are classical. For I₁ and I₂ the paper gives closed forms and cites a table of integrals.

We found no proof of the conjecture on 23 December 2026. We looked with a few web searches, with DataCite, and in some public lists of results by other AI-assisted projects. One small arXiv query gave nothing either. **Not looked up:** later papers that cite the source, and the tables of integrals.

## Checking

Lean proves Theorem 1 and the bounds of Remark 1, with I_j as the limit above. One AI session found the first proof, a second one refereed it and found the proof on this page, a third one wrote the Lean proof and this page, a fourth one refereed the page and read the Lean statements. There has been no peer review.

```sh
sh check.sh        # about a second, needs Python 3.9
```

[check.py](check.py) computes I₁ to I₈ again and compares them with the numbers in the paper. It tests all bounds for j up to 60 and Remark 2 for j up to 30 ([check.out](check.out)). These are floating point tests, not a proof. The Lean proof has its own check, see [lean/README.md](lean/README.md).

## Use of AI

The proofs, the Lean file, the program, the search for prior work and the text of this page were made by Claude models (Anthropic). The work was directed by Finnegan Norris. Please cite Li, He and Qi for the conjecture.
