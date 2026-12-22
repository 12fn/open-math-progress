# One exterior radius at higher sound speeds

> **Status — written by an AI referee and checked by one more AI session.** The referee gave the discriminant argument, examples, crossings and curve comparison. The AI session building this page checked the argument line by line, wrote a separate integer certificate, bracketed the numerical examples and read the original vector curves independently. No human review or Lean proof of this extension.

For both models, if $`1/20\le s\le1/3`$ and $`0<L<27`$, there is **one simple root above 2**. Thus the [sign test and region description](proof.md) continue to hold through sound speed $`c/\sqrt3`$.

## Proof

Write $`\operatorname{disc}_r P=L^2Q(s,L)`$ as in the main proof. The referee's [calculation](audit-opus/ref_ext.py) subdivides the closed rectangle into nine pieces for constant height and five for conical flow. All Bernstein coefficients on each piece are nonpositive and the four corner coefficients are negative. The basis functions are nonnegative, and at least one corner basis function is positive even on the boundary. Hence $`Q<0`$.

Here is an independent finite check with a fixed partition. [higher_sound.py](checks/higher_sound.py) gives two integer arrays for $`Q`$, of degrees at most six in $`s`$ and three in $`L`$. It verifies

```math
\operatorname{Res}_r(P,P')=ksL^2Q
```

at all pairs from $`\{1,\ldots,8\}^2`$. This proves the identity by interpolation. The determinant has seven rows with entries of degree at most one in each variable. The other side also has degree at most seven in each. The leading coefficient of the quartic is $`ks`$, so these are the required arrays.

Split $`60s`$ at 3, 5, 20 and $`L`$ at 0, 8, 10, 27. On each of the six rectangles $`[a,b]\times[c,d]`$ expand

```math
60^6(1+X)^6(1+Y)^3\,
Q\left(\frac{a+bX}{60(1+X)},\frac{c+dY}{1+Y}\right).
```

All 28 coefficients on every rectangle are strictly negative, checked by the binomial theorem. Nonnegative $`X,Y`$ cover the rectangle except its upper endpoints. At an upper endpoint use the leading coefficient in the corresponding variable, or the joint leading coefficient at the top corner. Those signs are strict too.

Thus the discriminant is negative for $`L>0`$ in the stated box. A real quartic with negative discriminant has two simple real roots and one nonreal conjugate pair. Since $`P(2)=-8(1-s)<0`$ and $`P(r)\to+\infty`$ as $`r\to+\infty`$, an odd number of simple roots lie above 2. Only one is possible.

## Numerical checks

[examples.py](checks/examples.py) checks the six rounded radii by sign changes within half a unit in the last place. Sturm counts give exactly three simple exterior roots in each case. It also brackets the discriminant zeros in $`s`$ to the rounding shown below. The [strict decrease](proof.md#proof-of-the-fold-geometry) identifies each crossing uniquely.

| Disc | $`\lambda`$ | Open interval in $`s`$ for three radii, rounded | Upper fold at $`\lambda=4`$, rounded $`s`$ |
|---|---|---|---|
| Constant height | 3.37 | (0.033139, 0.033456) | 0.01963827 |
| Conical | 3.385 | (0.017207, 0.017280) | 0.01004664 |

The printed intervals give a second check independent of temperature. Allow $`\pm0.005`$ on each printed right endpoint. The sign test at the two ends of each sound interval below puts the upper fold above the allowed range at the low end and below it at the high end. At both ends the lower fold lies in the last column. Strict decrease then gives these conservative bounds throughout the allowed range.

| Printed right endpoint | Implied $`s`$ within | Implied left endpoint within |
|---|---|---|
| 3.63 | 0.025719–0.025938 | 3.457–3.460 |
| 3.67 | 0.012835–0.012946 | 3.4798–3.4821 |

## Reading the curves

For [Fig. 5](https://arxiv.org/pdf/2111.13592v2#page=20) and [Fig. 6](https://arxiv.org/pdf/2111.13592v2#page=22), [curves.py](checks/curves.py) fits linear scales to all ten horizontal and nine vertical tick positions. The two paths in each file end at the same point. These readings are approximate. The tick positions support about 0.001 in $`\lambda`$.

| Figure | Drawn tip in $`\lambda,T`$ (K) | Median inferred $`\mu`$ on OB | Median drawn minus exact $`\lambda`$ on OA |
|---|---|---|---|
| 5 | 3.380, $`1.790\times10^{11}`$ | 0.4985 | +0.0148 |
| 6 | 3.390, $`9.30\times10^{10}`$ | 0.4989 | +0.0148 |

At each OB vertex solve $`Q(s,\lambda^2)=0`$ for the larger sound parameter below $`1/20`$. The inferred $`\mu=T k_B/(s m_H c^2)`$ differs from 1/2 by less than 0.8% in relative terms. On OA fix $`\mu=1/2`$, convert the temperature to $`s`$ and subtract the smaller positive fold momentum from the drawn value. The offset varies near the tip. These are medians over vertices, without weighting by length. Neither example momentum reaches the smallest horizontal coordinate drawn in its figure.

To repeat, unpack `chiso.eps` and `quiso.eps` from the [arXiv v2 source](https://arxiv.org/src/2111.13592v2) into a separate directory. Run `python3 checks/curves.py DIR` with NumPy, SciPy and SymPy. The referee's `python3 audit-opus/ref_fig.py DIR` instead differentiates the model equations and finds the extrema. For the older [Fig. 8](https://arxiv.org/pdf/1305.7134v4#page=30), pass `isothermal_parameter_space_labeled.eps` from the [v4 source](https://arxiv.org/src/1305.7134v4) to `python3 audit-opus/ref_fig8.py`. No figures are included here.
