# Three random numbers for a limb-darkened star

**Three independent uniform random numbers give an exactly uniform draw from all coefficients of Sing's three-parameter law that meet Kipping's three physical conditions: positive intensity, intensity falling towards the limb, and negative curvature at the limb ($`c_3<0`$).** Without the third condition the allowed volume is 9.6% larger and this map does not cover the extra part. The map needs at most one bisection and rejects nothing. A star looks dimmer at its edge, or limb, than at its centre. The three coefficients describe how its brightness changes along the way.

[David M. Kipping, §4.2](https://arxiv.org/pdf/1509.03483v2#page=7) asked how much of this region survives two simplifying cuts. **About 95%** survives. The exact share for Eq. (28) is **94.8209646…%**, alongside **95.3%** in the simulation of 10,000 accepted points. The difference is consistent with ordinary sampling noise. The unmodified tests keep **100%**.

> **AI-generated, read by two AI referees, no human review.** Claude Opus checked the earlier proof and sampler. The AI session building this page checked the referee’s [extension](extension.md) and changed the sampler’s handling of endpoints. **Re-checked on our other machine by a separate AI session** (also Claude): it checked the final sampler, the extension and the Lean build, and found no mathematical error. Its wording corrections and a stronger test have been applied since.

[Sampler](sing.py) · [Proof and inverse map](proof.md) · [Prior work](PRIOR_WORK.md) · [Open questions](CONJECTURES.md) · [Lean scope](lean/faithfulness.md) · [Referee report](audit-opus/AUDIT.md)

## Using the prior

Uniform means that equal volumes in $`(c_2,c_3,c_4)`$ have equal probability. The [map](proof.md#4-a-three-uniform-transform) splits the region according to where the brightness slope is smallest. At the centre the formula is direct. For a minimum between the centre and the limb, one bisection finds its position.

```python
import sing

c2, c3, c4 = sing.draw()
example = sing.transform(1.5 / sing.D, 0.125, 0.25)
```

**Example.** The second call gives $`(7/8,-1/4,-1/8)`$ up to rounding. The coefficients sum to $`1/2`$, so the limb is half as bright as the centre. The smallest slope, at the centre, is $`7/8-3/8-1/4=1/4`$. This profile passes all three physical conditions. Modified F discards it because $`c_4`$ is negative.

**Python accepts 0 and 1.** It takes one point at a time, not arrays. It moves endpoints just inside the cube and checks the rounded coefficients with exact fractions. If needed, it moves them towards a physical interior point without drawing again. Values outside the cube and nonfinite inputs raise `ValueError`. Exact uniformity refers to real arithmetic on the open cube. The [tests](checks/sampler.py) include all eight corners.

## How much this helps

The gain is modest. The map covers the whole physical set and every exact draw is physical. In our tests Kipping's closed-form cone map gave 97.4% physical draws and reached 94.1% of the set. The map is useful where a sampler needs a transform from the unit cube, as in nested sampling. For MCMC with a flat prior, testing the exact inequalities is enough. For drawing points offline, rejection from a tight box accepts about 0.94% of proposals and is about as fast as this unvectorised code. Average intensity profiles under the two priors differ by about 0.01 of the central intensity, small beside the prior scatter of 0.1 to 0.2. We have not tested the effect on a fitted transit. A flat prior in these coefficients is a convention and is not flat in the intensity profile. It favours dark limbs: the limb intensity is $`1-w^{1/3}`$, with mean 0.25 and median 0.21, and it is below one half in 87.5% of draws. It also spends most of its volume on large coefficients of opposite sign. Only 16% of draws have all three coefficients below 2 in absolute value. Coefficients fitted to real or model stars may occupy a small part of this region, so check the effect of the prior when the light curve constrains limb darkening weakly.

## Which profiles count?

The viewing angle has cosine $`\mu`$, from 0 at the limb to 1 at the centre.

The normalized intensity is $`I(\mu)=1-\sum_{k=2}^4 c_k(1-\mu^{k/2})`$ on $`[0,1]`$. "Physical" means the paper's three conditions: (I) $`I>0`$, (II) $`I'>0`$, (III) negative curvature at the limb, which the paper tests as $`c_3<0`$. Condition III is a modelling assumption of the paper and does not follow from I and II. "Modified criteria" means Eq. (28), where F is $`c_4>0`$ and G is $`c_2>9c_3^2/(32c_4)`$ in all cases. With the paper's unmodified criteria (F is $`c_4>-1`$, and G applies only when $`-1<3c_3/(8c_4)<0`$) the two sets are identical and the completeness is exactly 100%, as the paper's own simulation found. Whether the inequalities are strict, and whether the disc centre is included, changes only sets of volume zero.

These are the seven tests exactly as in [Eq. (28)](https://arxiv.org/pdf/1509.03483v2#page=4), with $`r=c_2+c_3+c_4`$.

```math
\begin{aligned}
\mathrm A&:\ r<1 & \mathrm B&:\ 2c_2+3c_3+4c_4>0\\
\mathrm C&:\ c_2>0 & \mathrm D&:\ r>0\\
\mathrm E&:\ c_3<0 & \mathrm F&:\ c_4>0\\
\mathrm G&:\ c_2>\frac{9c_3^2}{32c_4}.
\end{aligned}
```

For unmodified G, a zero denominator means the test is inactive. The slope is a quadratic in $`\sqrt\mu`$. The unmodified tests check its minimum on the disc. Modified F and G require it to be positive on the entire real line.

## The exact share

With $`\phi=\arctan\sqrt2`$, put $`D=42+27\sqrt2(\pi-\phi)`$ and $`A=12+27\sqrt2(3\pi/2-2\phi)`$. The share is $`A/D`$.

| Set | Volume | Rounded |
|---|---|---|
| Conditions I to III (also the unmodified criteria A to G) | $`D/9`$ | 13.942250328 |
| Modified criteria A to G | $`A/9`$ | 13.220176249 |

The exact value is 94.82%. The reported 95.3% comes from 10,000 accepted points, so its standard error is about 0.22 percentage points and it lies 2.2 standard errors above the exact value. A gap this large in either direction arises by chance about 3% to 6% of the time, allowing for rounding. That is not evidence of a mistake in the simulation. The paper's second simulation (section 4.3: 1,000,000 accepted points in 101,163,869 trials) implies a volume of 13.199 ± 0.013 for criteria A to G, in agreement with the exact 13.2202. The paper's summary "> 95%" is better read as "about 95%". The separate 94.4% figure describes the approximate cone transformation.

The [referee’s calculation](extension.md) splits the loss into 2.39% from F and another 2.79% from G. Dropping III adds $`4/3`$ to the physical volume.

## Credit

[David K. Sing and colleagues](https://arxiv.org/abs/0907.4991) gave the law. [David M. Kipping, *MNRAS* 455 (2016), 1680–1690](https://doi.org/10.1093/mnras/stv2379) gave the tests, simulations and three-input cone map. An earlier AI calculation for this project suggested the split and the percentage. Our contribution relative to the [work found](PRIOR_WORK.md) is the uniform map for the full region and the exact volumes. Priority is uncertain for both.

## What Lean proves and how to check it

Lean checks the reduction to a positive quadratic given the slope formula, containment for Eq. (28), a unique scalar inverse and the integration identity for all nonnegative measurable test functions. Lean proves the volumes and the ratio as exact expressions in arctan and π. The decimal values come from the separate rational-arithmetic checker. Lean does not prove that the map is one-to-one at every point, and it says nothing about the Python code. It also leaves differentiation, continuity, pointwise coverage, unmodified equivalence and the extension to the written proofs.

Run `bash verify.sh` offline with Python 3.11 or later. Set `PYTHON` to choose the interpreter. The standard library suffices for the certificate, damaged copies, fresh draws, cube faces, simulation counts and extension. With mpmath the script also runs the referee’s Jacobian check. For Lean 4.33.1, put `lean` on the path and set `FC` to a formal-conjectures checkout with built Mathlib. Missing Lean dependencies are reported. The referee’s other `ref_*.py` experiments run from `audit-opus/` with NumPy, SciPy and mpmath.
