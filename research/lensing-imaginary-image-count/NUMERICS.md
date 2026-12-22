# Independent ascent tests

**Floating-point evidence only.** Run `python3 -I contours.py` here with NumPy. [Saved output](contours.out) includes the crossing coordinates and, at κ = 1 and β = 100, both endpoints of each pair of arms. Run `python3 -I plot.py` with Pillow and DejaVu Sans for the [plot](stack.png). The code uses one thread. The [proof](PROOF.md) uses none of these numbers.

## Method

[contours.py](contours.py) starts from ψ = N/D and clears denominators in φ′. It removes the known extra factors at multiple poles, finds **all** roots of the resulting polynomial with NumPy, then refines them by Newton steps on φ′. It checks distinctness and residuals, finds one real root in each test, and verifies the sign of h at every nonreal root. Positive h rules out ascent to the axis.

From each remaining saddle s the program starts on both directions of the square root of −i/φ″(s). It integrates the unit ascent field −i conjugate(φ′)/|φ′| directly in the z-plane by classical fourth-order Runge–Kutta. It does not assign saddles to poles, use the polygon rule, or solve for an inverse branch in the value plane.

The step is a fraction η of the smaller of 1 and the distance to the nearest saddle or pole. The initial displacement is η³ times the distance to the nearest pole. Bisection in the last step locates h = 0. A real crossing is recorded for |Im z| < 10⁻⁸. Every other endpoint had |Im z| > 0.3. In particular h = 0 by itself does not identify a real crossing. The two endpoints are checked separately. No saddle in the tests had two real crossings.

The two runs use η = 0.04 and 0.02. In the output, `H drift/b` is the largest sampled change of Re φ divided by β from the saddle along the finer run, including the proposed step just beyond h = 0. `end diff` is the largest distance between corresponding endpoints in the two runs. Across the runs the former was below 2 × 10⁻⁷ and the latter below 5 × 10⁻⁸. These are diagnostics without rigorous error bounds.

## Results

Write U = 1 + z² and V = 4 + z². Entries are effective images divided by lower saddles. The two signs are listed together when both were tested and agreed.

| Profile | ψ | κ | β = 100 | β = 1000 |
|---|---|---|---|---|
| rational | 1/U | ±1 | 2/2 | 2/2 |
| simG | 1/(1 + z²/2 + z⁴/8) | ±1 | 4/4 | 4/4 |
| stack | 4/(UV) | ±1 | 2/4 | 2/4 |
| equal | 1/U + 2/V | 1 | 3/4 | 3/4 |
| wider | 1/U + 4/V | 1 | 4/4 | 4/4 |
| vertical | −2z/U | 1 | 2/2 | 2/2 |
| double | (U − z)/U² | 1 | 3/3 | 3/3 |
| square | 1/U² | 1 | 2/3 | 2/3 |
| mixed | 4/(U²V) | 1 | 2/5 | 2/5 |
| triple | 1/U³ | 1 | 3/4 | 3/4 |

As a finite-offset control the rational lens with κ = −1 gave 1/2 at β = 1 and 2/2 at β = 3. The same κ corresponds to α = 2 in [Feldbrugge et al. (2019), p. 29](https://arxiv.org/pdf/1909.04632#page=29). The test can distinguish a change in relevance with unchanged numbers of real and complex roots. The referee's programs in `audit/` study this lens in detail (see the [README](README.md)).

![Counterexample contours and their images](stack.png)

Left, the two arms of each lower saddle stop at the h = 0 level. Some endpoints lie so close to a pole that they are indistinguishable from it at this scale. Right, both arms from a saddle have the same image under g. The two orange vertical segments cross the dark segment joining the upper pair of critical values. Their real-level endpoints lift to nonreal points near −i and −2i. The green saddles each have one real endpoint, at approximately −0.1210165 and 0.1092550.
