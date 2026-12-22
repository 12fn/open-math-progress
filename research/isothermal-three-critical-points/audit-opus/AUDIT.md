SOUND WITH FIXES

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*

The mathematics is right. The write-up misses the one thing the authors would care about: the exact wedge disagrees with the left edge and the tip they printed and drew, and no choice of temperature conversion removes the disagreement. One statement about temperature in the earlier draft points the reader to a different conversion.

## What was checked

**Model.** `ref_fig.py` starts from the paper's own first integral (Eq. 53) and accretion rates (Eqs. 56 and 61), with area factor r^k, and differentiates. It gives u_c^2 = s and

r^3 - L(r-2)^2 = s(1-2k+kr)(r^3 - L(r-2)).

Expanded, this is exactly half of Eq. 60 (k=1, p. 20) and half of Eq. 65 (k=2, p. 21). The coefficients (A,B,C,D,E) in [RESULT.md](../README.md) match term by term.

* Angular momentum: lambda = -u_phi/u_t (Eq. 5) with G = c = 1 and black hole mass 1. So lambda is in units of GM/c and r in GM/c^2.
* Sound speed: s is in units of c^2, constant along the flow. The paper writes p = s*epsilon in Eq. 9 and p/rho = s before Eq. 55. The critical condition depends only on s, so this does not matter to the result.
* Quotation in the earlier draft about region OAB: present on [p. 20](https://arxiv.org/pdf/2111.13592v2#page=20) and [p. 22](https://arxiv.org/pdf/2111.13592v2#page=22). Correct.

**Proof.** Every displayed identity in [proof.md](../proof.md) was re-derived (`ref_proof.py`): quartic in x, H from F', both regroupings of H, H(1), the edge identity, disc_x H = 4(1-s)(1-(k+1)s)^2 T_k, disc_r P = L^2 Q, disc at L=27 equal to 19683 E_k, F_s, and the rank determinant modulo P and P_x. The inequalities (a > 6b, M > 1, W < (1-M)^2, signs of H on [1,4], bounds on T_k', limits as s -> 0) were checked by hand. The two H_s bounds were checked on a grid here and are proved in [Rank.lean](../lean/Rank.lean). No gap found.

**Numbers.** Tips and edge crossings recomputed at 40 digits. All displayed decimals are correct lower endpoints.

| | s* | L* | lambda* | r* | edge s |
|---|---|---|---|---|---|
| k=1 | 0.03433777335011719728 | 11.230505875172207 | 3.351194693713304 | 9.548505932289388 | 0.010415607094758048 |
| k=2 | 0.01754858856767042441 | 11.388917201555945 | 3.374746983339039 | 9.507203563706655 | 0.005266241583920613 |

**Counts.** My own exact rational Sturm program (`ref_count.py`), written before reading their code or proof, compared 12,000 random rational pairs per model with the sign of 4I^3-J^2: no mismatch.

**Author programs.** Rerun in a scratch copy. check.py, mutate.py (68 rejected), test_query.py and both classify.py examples pass.

**Lean.** Rebuilt from source in a scratch copy. No sorry; only propext, Classical.choice, Quot.sound. It proves: the match to the paper's quartics; positivity of r^3-L(r-2); the count 1/2/3 for every 0<s<1/20, 0<L<27, relative to the two fold levels; the 18-digit tip enclosure in s; the triple radius and its level; the order tests; and the rank inequality. It does **not** prove the I, J sign test (claim 2), the decimals for L*, lambda* and r*, the monotone motion of the folds, or the level-27 crossings. RESULT.md and [faithfulness.md](../lean/faithfulness.md) say this accurately.

## Comparison with the paper's figures and printed numbers

The arXiv source has Figs. 5 and 6 as vector files, so the drawn curves can be read to about 0.001 in lambda (`ref_fig.py`).

* **Right edge OB agrees.** One conversion, T = 5.44e12 K * s, fits all of OB in both figures to about 0.4% on most of the curve and 0.8% near the tip. That is mean molecular weight 1/2, the value for ionised hydrogen. The paper does not print this value; it is inferred from the curve.
* **Left edge OA does not agree.** With that conversion OA is drawn about 0.015 too far right in lambda along nearly all of its length, in both figures. On OA the implied molecular weight would have to vary from about 0.5 to 2.
* **The tip does not agree, and this needs no conversion.** The wedge is drawn starting at lambda = 3.38 (Fig. 5) and 3.39 (Fig. 6). The exact tips are at 3.3512 and 3.3747. At lambda = 3.37 and s = 0.0333 the constant-height quartic has exterior roots 7.778, 9.517, 12.257. At lambda = 3.385 and s = 0.01725 the conical quartic has 8.088, 9.594, 11.332. Neither drawn wedge contains any point at that lambda. With weight 1/2 the exact tip temperatures are 1.869e11 K and 9.55e10 K; the drawn ones are 1.790e11 K and 9.30e10 K.
* **The printed ranges are inconsistent, again with no conversion.**

| | printed range | s forced by the upper value +-0.005 | exact lower value | printed lower value |
|---|---|---|---|---|
| Constant height, 1.4e11 K | 3.48 to 3.63 | 0.02572 to 0.02594 | 3.457 to 3.460 | 3.48 |
| Conical, 7.0e10 K | 3.50 to 3.67 | 0.01284 to 0.01295 | 3.480 to 3.482 | 3.50 |

  With weight 1/2 the exact ranges are 3.460 to 3.635 and 3.482 to 3.673. So lambda = 3.47 at 1.4e11 K, which the paper calls mono-critical, has three critical points (6.401, 8.137, 23.885 at s = 0.0257).
* No fixed cut-off in radius explains the shift: the outer root is present on both sides of the left edge, and the paper says there is one root, not two, before it. The shift is about one and a half steps of a 0.01 grid in lambda. The cause is unknown and should not be guessed in public.
* Table 2's lower entries (3.67 and 3.66) are the foot A of the drawn left edge at the bottom of each plot. They are not claimed minima.
* An earlier drawing of the same two regions (arXiv:1305.7134v4, Fig. 8, p. 30) starts at about (3.38, 1.65e11 K) and (3.42, 8.0e10 K). The two published pictures therefore also differ from each other.

## The box

* **L < 27 is natural.** It is exactly the condition that r^3-L(r-2) > 0 for every r > 2, so that u_t is real everywhere outside the horizon. The paper's own window is lambda <= 4 (p. 12), or L <= 16, which is inside the box.
* **s < 1/20 is not natural,** but it hides nothing. For every 1/20 <= s <= 1/3 there is exactly one exterior root ([higher-sound.md](../higher-sound.md)). For 1/3 < s < 1, 12,000 samples per model across 1/20 <= s < 1 gave only one root.
* The level L = 27 crossings are outside anything the paper plots. The crossing at the paper's limit lambda = 4 is more useful: s = 0.019638 and s = 0.010047.

## Required fixes

**1. RESULT.md, "Scope and credit".** The present text suggests a conversion of 7e12 K, which contradicts the paper's curves. Replace from "Equation 55 gives a Kelvin scale" to "[Table 2](https://arxiv.org/pdf/2111.13592v2#page=27)." with:

> Equation 55 gives $`T=C_Ts`$ with $`C_T=\mu m_Hc_{\rm light}^2/k_B`$. The paper does not print the molecular weight $`\mu`$. The right edges drawn in its Figs. 5 and 6 match the exact upper fold with $`\mu=1/2`$, that is $`C_T\approx5.44\times10^{12}`$ K. We use that value only for comparison. The test slices at $`s=1/50`$ and $`1/100`$ are convenient rational values. They are not the paper's example temperatures. The lower entries of [Table 2](https://arxiv.org/pdf/2111.13592v2#page=27) are the foot of the drawn left edge, not the smallest angular momentum of the wedge.

**2. RESULT.md, new section straight after the tip table.**

> ## Difference from the published figures
>
> Figures 5 and 6 draw the wedge starting at $`\lambda\approx3.38`$ and $`3.39`$. The exact tips are at $`3.3512`$ and $`3.3747`$. This difference does not depend on how sound speed is converted to temperature. For example, the constant-height quartic with $`\lambda=3.37,\ s=0.0333`$ has exterior roots near 7.778, 9.517 and 12.257, and the conical quartic with $`\lambda=3.385,\ s=0.01725`$ has exterior roots near 8.088, 9.594 and 11.332.
>
> The printed left edges also move. The paper gives the ranges 3.48–3.63 (constant height, $`1.4\times10^{11}`$ K) and 3.50–3.67 (conical, $`7\times10^{10}`$ K). If the upper values are right to two decimals, the exact lower values are about 3.46 and 3.48. The drawn right edges agree with the exact curves for $`\mu=1/2`$. The drawn left edges sit about 0.015 too far right along most of their length. We do not know why. The shape and the paper's qualitative description are unchanged.

**3. RESULT.md, first paragraph.** Replace "**Verdict — proved on the proposed open box.**" with:

> **Verdict: proved for $`0<s<1/20`$ and $`0<L<27`$.** The bound $`L<27`$ is exactly the condition $`r^3-L(r-2)>0`$ for all $`r>2`$, so the flow is defined everywhere outside the horizon. The bound on $`s`$ is a convenience of the proof and lies above both tips.

If [higher-sound.md](../higher-sound.md) is reviewed and adopted, replace the last sentence by "The bound on $`s`$ is a convenience: for $`1/20\le s\le1/3`$ there is always exactly one exterior root."

**4. proof.md, "Temperature and scope".** Replace "The test slices are at" through "We do not assume a numerical molecular weight." with:

> The test slices $`s=1/50`$ and $`1/100`$ are rational test values and are not identified with the paper's example temperatures. The drawn right edges of Figs. 5 and 6 match the upper fold for $`\mu=1/2`$, or $`C_T\approx5.44\times10^{12}`$ K. No proof step uses this value.

In the next paragraph replace "Those entries cannot serve as universal lower bounds for the exterior-root criterion described by the examples." with:

> Those entries are the foot of the drawn left edge, not lower bounds over the whole wedge.

**5. PRIOR_WORK.md, second bullet group.** Replace "The two examples already include 3.6 and already conflict with interpreting the tabulated angular lower entries as minima." with:

> The printed examples 3.48–3.63 and 3.50–3.67 have right edges that match the exact folds and left edges about 0.02 too high.

After "Neither the wedge shape nor analytic solvability by quartic methods is claimed here." add:

> Fig. 8 of Tarafdar and Das (p. 30; the quartics are on p. 43) draws the same two wedges with tips near (3.38, 1.65e11 K) and (3.42, 8.0e10 K). These differ from the exact tips and from the later Figs. 5 and 6.

## How much it adds, and what should lead

It is a small result. The quartics, the wedge and quartic solvability are all in earlier papers, and the discriminant of a quartic is textbook material. The missing sliver is only about 0.03 wide in lambda, and nothing here says which local radii lie on a global flow or a shock. As "more digits for the tip" it is too small for a page.

The comparison with the figures makes it worth a **short** page, because it changes numbers the authors printed and gives them a one-line test to use instead of a scan. Lead with the wedge location and the correction. Put the sign test second, as the tool. The closed forms and the L = 27 crossings belong in a table at the end. Suggested opening:

> For isothermal flow onto a Schwarzschild black hole, three critical points first appear at specific angular momentum 3.3512 (constant-height disc) and 3.3747 (conical disc), in units of GM/c. The published diagrams start the region at about 3.38 and 3.39, and place its left edge about 0.015 too far right. A single discriminant gives the count for any input.

Any message to the authors should ask whether their left boundary came from a grid step, and say that their right boundary agrees.

## Not checked

* No new literature or priority search. The novelty claim in PRIOR_WORK.md rests on the author's search. arXiv:1410.8254 was only skimmed.
* The published journal version was not opened; all quotations and figures are from arXiv v2.
* Curve readings depend on the axis ticks in the EPS files. The conversion-free examples do not depend on them, apart from where the drawn wedge starts.
* Section 5.3 (vertical equilibrium) models were not tested.
* No global solutions, shocks or stability.
* github.com was not read.

Reproduce: `ref_fig.py DIR` and `ref_fig8.py FILE` need the EPS files from the arXiv sources of 2111.13592v2 and 1305.7134; `ref_proof.py`, `ref_count.py` and `ref_ext.py` need no input.
