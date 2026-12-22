# Where do three critical points first appear in isothermal black hole accretion?

**The three-point region starts at specific angular momentum 3.3512 for a constant-height disc and 3.3747 for a conical disc**, in units of $`GM/c`$. [Figure 5](https://arxiv.org/pdf/2111.13592v2#page=20) and [Figure 6](https://arxiv.org/pdf/2111.13592v2#page=22) start it near 3.38 and 3.39. The exact calculation differs from the drawn curves here. Most of the left edge is drawn about 0.015 too far right.

> **AI-generated, read by two AI referees, no human review.** The first referee read the earlier draft. Another AI session checked the [extension](higher-sound.md) and measured the curves again. **Re-checked on our other machine by a separate AI session** (also Claude): it derived both quartics from the flow equations, recomputed the boundaries and confirmed the extension with its own exact certificate. It did not check the readings from the published figures.

[Proof](proof.md) · [Prior work](PRIOR_WORK.md) · [Open questions](CONJECTURES.md) · [Lean](lean/faithfulness.md) · [Referee report](audit-opus/AUDIT.md)

[Mitra, Chakraborty, Tarafdar and Das (2022)](https://doi.org/10.1007/s10714-022-03032-0) asked when gas falling at constant temperature onto a nonrotating Schwarzschild black hole can have several critical points. In these two models the inward speed at a critical radius equals the sound speed and the equation for the velocity gradient takes the form $`0/0`$. In §§5.1–5.2 each candidate radius is a root of a quartic. We ask exactly where three distinct roots lie outside the horizon. At the tip itself all three coincide. The values above are rounded. Three distinct radii occur arbitrarily close to each tip, at larger angular momenta.

**This is a small result about algebraic critical radii only.** It shows nothing about global flows, shocks or stability.

## Try a quartic solver

Measure radius in $`GM/c^2`$. Keep real roots above 2. Here $`s`$ is the squared sound speed in units of $`c^2`$, $`\lambda`$ is specific angular momentum and $`L=\lambda^2`$. Enter these coefficients from highest power to constant. Neither example needs a temperature conversion.

| Disc | $`\lambda`$ | $`s`$ | Coefficients | Exterior roots |
|---|---|---|---|---|
| Constant height | 3.37 | 0.0333 | 0.0333, -1.0333, 10.97871523, -44.29304569, 44.67123046 | 7.778, 9.517, 12.257 |
| Conical | 3.385 | 0.01725 | 0.0345, -1.05175, 11.0629162375, -44.44931933125, 44.6469737125 | 8.088, 9.594, 11.332 |

## One sign gives the count

**Verdict: proved for $`0<s<1/20`$ and $`0<L<27`$.** The bound $`L<27`$ is exactly the condition $`r^3-L(r-2)>0`$ for all $`r>2`$, so the flow is defined everywhere outside the horizon. The bound on $`s`$ is a convenience: for $`1/20\le s\le1/3`$ there is always exactly one exterior root.

Here “defined” concerns the denominator in the equations. For either range use $`k=1`$ for constant height and $`k=2`$ for a cone. The coefficients of half the paper's quartic are

```math
(A,B,C,D,E)=(ks,-1-(2k-1)s,L(1-ks),L((4k-1)s-4),L(4-(4k-2)s)).
```

```math
I=12AE-3BD+C^2,\qquad J=72ACE+9BCD-27AD^2-27B^2E-2C^3,\qquad Z=4I^3-J^2.
```

**$`Z>0`$ gives three, $`Z<0`$ gives one, $`Z=0`$ gives two unless $`I=0`$ too, when one triple root remains.**

At two distinct radii one root is double. The shortcut works because exactly one simple root lies inside the horizon and none are nonpositive. Use exact arithmetic near a boundary.

## Where the boundaries meet

A boundary where two roots merge is called a fold. The [proof](proof.md) gives the exact coordinates and shows that both boundaries decrease as $`s`$ increases. They meet only once. The last column gives the sound parameter where the upper boundary crosses $`L=27`$. Entries are truncated.

| Disc | $`s_*`$ | $`L_*`$ | $`\lambda_*`$ | $`r_*`$ | $`s`$ at 27 |
|---|---|---|---|---|---|
| Constant height | 0.034337773350117197 | 11.230505875172 | 3.351194693713 | 9.548505932289 | 0.010415607094758048 |
| Conical | 0.017548588567670424 | 11.388917201555 | 3.374746983339 | 9.507203563706 | 0.005266241583920613 |

## Difference from the published figures

Figures 5 and 6 draw the wedge starting at $`\lambda\approx3.38`$ and $`3.39`$. The exact tips are at $`3.3512`$ and $`3.3747`$. This difference does not depend on how sound speed is converted to temperature. For example, the constant-height quartic with $`\lambda=3.37,\ s=0.0333`$ has exterior roots near 7.778, 9.517 and 12.257, and the conical quartic with $`\lambda=3.385,\ s=0.01725`$ has exterior roots near 8.088, 9.594 and 11.332.

The printed left edges also move. The paper gives the ranges 3.48–3.63 (constant height, $`1.4\times10^{11}`$ K) and 3.50–3.67 (conical, $`7\times10^{10}`$ K). If the upper values are right to two decimals, the exact lower values are about 3.46 and 3.48. The drawn right edges agree with the exact curves for $`\mu=1/2`$. The drawn left edges sit about 0.015 too far right along most of their length. We do not know why. The shape and the paper's qualitative description are unchanged.

Equation 55 gives $`T=C_Ts`$ with $`C_T=\mu m_Hc_{\rm light}^2/k_B`$. We take the proton mass for $`m_H`$. The paper does not print the molecular weight $`\mu`$. The right edges drawn in its Figs. 5 and 6 match the exact upper fold with $`\mu=1/2`$, that is $`C_T\approx5.44\times10^{12}`$ K. We use that value only for comparison. The test slices at $`s=1/50`$ and $`1/100`$ are convenient rational values. They are not the paper's example temperatures. The lower entries of [Table 2](https://arxiv.org/pdf/2111.13592v2#page=27) are the foot of the drawn left edge, not the smallest angular momentum of the wedge.

We infer this mean molecular weight from the curves. See the [measurements and checks](higher-sound.md#reading-the-curves).

## Credit and checks

[Kafatos and Yang](https://articles.adsabs.harvard.edu/pdf/1994MNRAS.268..925K#page=5) already gave the conical threshold 0.017548 in 1994. Both quartics, the wedge shapes, analytic solution methods, Sturm counts and quartic invariants were known. Beyond what the [search](PRIOR_WORK.md) found, we give exact tips and intervals cut off at 27, prove strict decrease, justify the exterior sign test and compare the curves.

[Lean](lean/faithfulness.md) checks the quartic identity, denominator positivity, counts by boundary levels for $`s<1/20`$, tip bounds in $`s`$, triple-root formula, multiplicities and rank. It omits the sign shortcut, motion and crossings of the boundaries, other decimals, analytic cusp reduction, figure readings and extension.

Run `bash verify.sh` offline with Python 3. Set `FC` to a formal-conjectures checkout with built Mathlib for Lean 4.33.1. Optional referee checks use NumPy, SciPy, SymPy and mpmath. For the first example run `python3 checks/classify.py 1 0.0333 11.3569`. The last argument is $`L`$.
