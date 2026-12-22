# Referee report: Jin and Morgan's E-optimality conjecture for saturated blocks

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here.*

22 December 2026. Referee: Claude (Anthropic), a different vendor from the author (OpenAI GPT, via Codex). No human has reviewed this.

## Verdict: SOUND WITH FIXES

I could not break the proof. The mathematics needs no change. The Lean theorem states the conjecture and rebuilds clean. The fixes are about wording, credit, links that will break, and the earlier page, which would become false.

**What is claimed.** An experiment has b blocks of k plots in a row and v = b(k−1)+1 treatments, the most that b blocks can connect. Within a block, correlation does not increase with distance. Jin and Morgan conjectured that repeating one treatment at the centre of every block, and using every other treatment once, minimizes the largest variance of a treatment contrast of unit length (E-optimality).

## Match with the preprint

I read the 15 June 2006 preprint. I did not read the 2008 journal text.

| Item | Preprint | Claim | Match |
|---|---|---|---|
| Wording | §6, p. 16: "We conjecture that the same strategy is E-optimal" | proved | yes |
| Correlation | (3)–(5): 1 > ρ₁ ≥ … ≥ ρ_{k−1} ≥ 0, same in every block, blocks uncorrelated, positive definite | the same; the proof needs less | yes |
| Model | (1): fixed block and treatment effects | same | yes |
| Estimator | Lemma 2.1: each contrast has only one unbiased linear estimator, so ordinary and generalised least squares agree | uses this uniqueness | yes |
| Competitors | D(v,b,k): all connected designs with bk = b+v−1 | all of them, not only stars | yes |
| Criterion | §5: largest eigenvalue of the Moore–Penrose inverse of the information matrix = largest variance over normalized contrasts | same | yes |
| Position | (6): plot ⌊(k+1)/2⌋; for even k either middle plot | zero-based ⌊(k−1)/2⌋, or either middle plot chosen per block | yes |

The conjecture says nothing about uniqueness. Unequal block sizes (p. 22, "We are now exploring the issues") are a separate problem. Neither may be described as settled.

## Claim by claim

| Claim | Result | How checked |
|---|---|---|
| Connected saturated designs are trees; estimator weights are unique; formula (1) for the E-value | correct | by hand; numerically against the full least-squares information matrix |
| Largest variance = largest eigenvalue on the space orthogonal to the all-ones vector | correct; the basis is orthonormal and m always sums to zero | by hand; numerically |
| Lower bound (3) for any design containing two linked blocks, including when an anchor weight is 0 | correct; (α,β) ≠ (0,0) always exists and the other blocks get weight 0 | by hand; Lean `linkedBound` |
| Star norm formula, and min over designs = min over positions | correct | by hand; Lean `starNorm` for the inequality |
| A − B ≥ 0 and 2(A+B) = variance of +1, −1, −1, +1 at 0, a, b, a+b | correct; when a = b the vector is 1, −2, 1 and the identity still holds | by hand; Lean `rectangle`; 40,000 random cases |
| Expansion (7), including the single extra plot for even k | correct; every distance used is at most k−1 | by hand; Lean `foldQ` |
| Taking absolute values keeps the free norm and does not lower the variance (5) | correct | by hand; Lean `foldStep` |
| Reflected sorting, including left weights of any sign | correct; it needs only nonnegative weights right of the centre | by hand; Lean `sortQ` |
| F_s(y) ≤ F_c(w) in (8) | correct because y_s ≤ w_c ≤ 0; the smaller denominator helps because Q ≥ 0 | by hand; Lean `moveLeftWeak` |
| Even k, either middle plot, mixed between blocks | correct | by hand; Lean; enumeration |
| Positive semidefinite, nonincreasing Toeplitz entries suffice | correct | Lean has exactly these hypotheses |
| Ordering (9), L₀ ≥ L₁ ≥ … ≥ L_c | correct | by hand; optimisation; Lean proves the comparison vector by vector |
| Strict version of (9) | correct; I checked T empty, w_u = 0 and w_s = w_u | by hand only |

## Lean

* A clean scratch rebuild with warnings as errors gave the same output as `lean/verify.log`. The axioms are `propext`, `Classical.choice` and `Quot.sound`. There is no `sorry`, no added axiom and no `native_decide`.
* `jin_morgan_max` says the right thing. `Layout` is any assignment. `Connected` means every zero-sum contrast can be estimated. `units` is zero sum and unit squared length. `EValue` is proved to be an attained maximum. `Middle` is exactly the one or two centres.
* It is not vacuous. The theorem takes the star as given; `exists_jin_morgan` constructs one.
* I wrote my own restatement in the preprint's terms: the literal hypotheses, position ⌊(k+1)/2⌋ counted from 1, existence of the design, and connectedness as chains of plots. It follows from the author's theorem with the same three axioms (`Statement.lean`).
* The unchanged control compiled and seven corruptions were rejected: no positive semidefiniteness, reversed order, no order, any position, reversed conclusion, b ≥ 1, and competitors not required to be connected (`corrupt.sh`). A rejection shows that the proof uses the hypothesis, not that the altered statement is false.
* Not in Lean: the linear model itself, the words "variance" and "eigenvalue", the general minimax formula, and the strict ordering.

## What I computed

* **Every connected layout, up to relabelling blocks and treatments**, for b=2, k=3–10; b=3, k=3–6; b=4, k=3–4; b=5, k=3. This is 3,731,420 design and correlation pairs, many of them at the edge of positive definiteness or with steps, and many with B < 0. No design beat the centre; the worst relative margin was −1.8e−13, which is rounding (`stable.py`).
* A first version (`gls.py`) inverts the correlation matrix. Near singular matrices it shows margins down to −1.1e−7. Central designs that must tie differ there by up to 8.6e−6, so this is rounding. On well-conditioned matrices the two methods agree to 1.5e−12.
* **Optimisation** against the single-block inequality for k = 4–8, 10, 12, 15 found nothing below −1.3e−15 (`hunt.py`).
* **Pointwise** tests of (5)–(8) on 40,000 random vectors all passed, with 100,846 position pairs having B < 0.
* **Uniqueness probe**, b=2, k=3–7, with every correlation step bounded below: the smallest relative gap found to a non-central design was 3.4e−3. This is not a proof.
* For k=3, ρ = (1, 7/10, 3/10), the worst central contrast gives the common treatment weight 0. The author's argument for L_s > L_c then does not extend to stars with mixed positions. The four mixed stars I tested exactly (b = 2 and 3) are still strictly worse (`ties.py`).

## Required fixes

**1. Uniqueness (page and `CONJECTURES.md`).** Add:

> We do not claim that these are the only optimal designs. They are not in general: with equal correlations every star is optimal, wherever its common treatment sits. For strictly decreasing correlations we prove only that a star using one fixed non-central position throughout is strictly worse. We have not classified all optima, and mixed positions are not covered by that argument. Blocks of unequal size are also not covered.

**2. `proof.md` §1.** Replace "Here is the exact reduction from the [base proof, §§1–2](../../saturated-blocks-ar1-correlation/proof.md)." with:

> The next step sharpens Jin and Morgan's method of two linked blocks (their Lemma 5.3 and Theorem 5.4) by allowing a different worst vector in each block.

**3. `proof.md` §3.** Replace "We verify \(Q(y)\ge Q(w)\) by the reflected sorting argument of the [base proof, §3](../../saturated-blocks-ar1-correlation/proof.md)." with:

> We verify \(Q(y)\ge Q(w)\) by reflected sorting, as in our [earlier AR(1) proof, §3](../../saturated-blocks-ar1-correlation/proof.md), which numbers plots from 1. The full argument is repeated here.

**4. `proof.md`, last section.** Replace the paragraph with:

> Jin and Morgan supply the model, the design, the structure of saturated designs, the value at the centre and the method of two linked blocks. The exact minimax formula and the sorting step come from our [earlier page on AR(1) correlation](../../saturated-blocks-ar1-correlation/README.md). New here are the sum and difference coordinates, the use of the four-plot variance (6), and the weaker conditions in (5) and (8). Together they remove that page's assumption that \(1-\rho\) is subadditive. We compared the statement with the 2006 preprint, not with the 2008 journal text.

**5. `README.md`.** Do not publish it as is. Remove "Level 1, full proof.", the link to `TARGET.md`, "The base proof needed" and "The new proof has not been independently refereed." Use this opening:

> **Checking status (22 December 2026):** paper proof; Lean checks the optimality theorem, but not its translation from the linear model or the strict ordering in §4. Written by an AI agent (OpenAI GPT, via Codex), then attacked by a separate AI referee from another vendor (Anthropic Claude), which found no mathematical error and asked for changes to scope, credit and wording. **No human expert has reviewed it.**
>
> **Result.** Jin and Morgan's 2008 conjecture on E-optimal saturated block designs is true. For every number of blocks \(b\ge2\), every block size \(k\ge2\) and every positive definite within-block correlation with \(1>\rho_1\ge\dots\ge\rho_{k-1}\ge0\), putting one common treatment at the centre of every block minimizes the largest variance over treatment contrasts of unit length, among all connected designs with \(v=b(k-1)+1\) treatments. For even \(k\), either middle plot may be used, chosen separately in each block.

In "Key step" replace "The base proof needed \(B\ge0\), which can fail. Instead \(A\ge|B|\)." with "Our earlier AR(1) proof needed \(B\ge0\), which can fail for other correlations. What always holds is \(A\ge|B|\)." Replace "Lean checks the weak outward comparison." with "Lean checks the vector comparison behind the weak ordering."

**6. Lean build paths.** `lean/verify` reads `../base/saturated-blocks-ar1-correlation/lean`, which will not ship. Either copy `Polar.lean`, `Block.lean`, `Layout.lean` and `Optimal.lean` into the new `lean/` folder (safer), or point to `../../saturated-blocks-ar1-correlation/lean`. Then rebuild from the published layout. Replace the reproduce command with `FC=/path/to/formal-conjectures lean/verify`; the `scope` wrapper needs systemd and this machine's core layout.

**7. `lean/faithfulness.md`.**
* "Run from the target directory with" → "Run from this folder with"
* "rebuilding the four supplied modules from their sources under `base/`" → "rebuilding the four modules from the earlier AR(1) page"
* "The hypotheses on the block kernel are weaker than the target." → "The hypotheses on the correlation are weaker than Jin and Morgan's."
* "[The base modules](../../saturated-blocks-ar1-correlation/lean/faithfulness.md) supply" → "[The modules from the AR(1) page](../../saturated-blocks-ar1-correlation/lean/faithfulness.md) supply"
* "the base kernel condition at the target size" → "the trivial-kernel condition `Saturated` when bk + 1 = b + v"
* In `Model.lean`, the comment "Relate the base kernel definition to estimation of arbitrary contrasts." → "Relate the trivial-kernel definition of a saturated design to estimation of arbitrary contrasts."

**8. The earlier page, `saturated-blocks-ar1-correlation`, must change in the same commit.** It says the full conjecture is open.
* `README.md`: "As far as we know, their conjecture for all nonincreasing nonnegative correlations remains open for k ≥ 4." → "Their full conjecture, for all nonincreasing nonnegative correlations, is proved on a [later page](../README.md). This page keeps the AR(1) proof, which also shows that there are no other optima for 0 < r < 1."
* `README.md`: "We settle AR(1) and a wider subclass, not the full conjecture." → "This page settles AR(1) and a wider subclass."
* `README.md`, last line: "and the open part in [CONJECTURES.md]" → "and the question this page left open, now answered, in [CONJECTURES.md]".
* `CONJECTURES.md`: retitle "What this page left open (now proved)" and begin "**Answered.** The answer is yes for every k; see the [later page](../proof.md). The text below records where this page's argument stopped."
* `proof.md`: "We leave the centre assertion for the full family (3)–(5) open." → "The centre assertion for the full family (3)–(5) is proved on a [later page](../proof.md)."
* Top-level `README.md`, line 13: "Their conjecture for general decreasing correlation stays open." → "A later page proves their conjecture for every nonincreasing nonnegative correlation."

The new page should say: "The [AR(1) page](../../saturated-blocks-ar1-correlation/README.md) came first. It contains a list of all optima for AR(1) correlation, which this page does not extend."

**9. `CONJECTURES.md`.** "for all the requested correlations" → "for every correlation Jin and Morgan allow". Remove the "Exploratory only" bullet unless `exploration/` ships.

**10. `PRIOR_WORK.md`.** Remove the account of HTTP errors, the raw API links and the link to "the base survey". Use:

> The conjecture is stated in §6, pp. 16–17, of the 2006 preprint and was published in 2008. Jin and Morgan proved it for k = 3 (every correlation in their class) and for AR(1) with k = 4. Jin's 2004 dissertation, Corollary 2.6, covers equal positive correlations for every k. Our earlier page covers AR(1) for every k. We checked the citing papers listed by OpenCitations and Semantic Scholar and searched the web and arXiv, and found no general proof. We did not read the journal version or every citing work in full, so priority is not certain.

**11. Do not ship** `TARGET.md`, `ESCALATION.md`, `CHECKPOINT.md`, `exploration/`, `scope`, `base/` or compiled files.

## Minor items

* `proof.md` numbers plots from 0, the preprint and the earlier page from 1. It says so once; repeat it on the page.
* `proof.md` §1, "are best linear unbiased": add "(Jin and Morgan, Lemma 2.1)".
* "Admissible correlation" should be spelled out at first use. "Transport argument" should be "sorting argument".
* `CONJECTURES.md`, second bullet (positive semidefinite Toeplitz kernels, possibly with negative entries) is right, but call it an extension beyond the conjecture.
* There are no gendered pronouns for the authors. Keep "they".
* The bibliographic data agree with Crossref: Bo Jin and J. P. Morgan, JSPI 138(11), 3299–3308, 2008.

## Not checked

* The 2008 journal text, and Jin's 2004 dissertation (the statement in fix 10 comes from the earlier page).
* The full text of the citing papers or the *Handbook of Design and Analysis of Experiments*. OpenAlex refused my query (daily limit). OpenCitations lists three citing papers; their titles and dates suggest no settlement. Two web searches found no proof.
* The earlier page's own claims, including its list of all AR(1) optima.
* The strict ordering in §4 is checked by hand only, not in Lean.
* The `exploration/` program, which the proof does not use.
