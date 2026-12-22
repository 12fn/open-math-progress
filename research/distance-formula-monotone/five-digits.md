# A five-digit formula that keeps the decreasing error

> **Checking status** — written by an AI referee, then checked by one more AI session and by another on a second machine. No human review. This result is outside Lean.

The two small edits in the [main result](README.md) meet the lens limits but lose monotonicity. If all six numbers may change, the following ratio of cubics does both jobs. Use it in place of $`\Phi`$ in [Eqs. (1.1) and (4.2)](https://arxiv.org/pdf/1111.6396).

```math
\Phi_5(x)=
\frac{1+1.0424x+0.24590x^2+0.0089270x^3}
     {1+1.1138x+0.29663x^2+0.014362x^3}.
```

For every $`0<\Omega_m<1`$ and $`0\le z_1<z_2<\infty`$, this formula overestimates the filled-beam distance. Its absolute relative error decreases strictly in each of $`z_1,z_2,\Omega_m`$ separately. The table gives open intervals for the **maximum** percentage error over all allowed lenses at $`\Omega_m=0.3`$.

| Source redshift | Maximum error | Limit |
|---|---:|---:|
| 1 | (0.00628754, 0.00628755)% | 0.02% |
| 3 | (0.00414641, 0.00414642)% | 0.01% |

For luminosity distance at redshift 0.03 and the same density, the error is between 0.02072921% and 0.02072922%. The exact Padé cubic remains better sufficiently close to density one for fixed redshifts. Its local ratio differs from 1 by order $`x^7`$, while this one starts with $`0.0002x`$. Over a fixed pair of redshifts the two endpoints in $`x`$ are positive constant multiples of $`(1-\Omega_m)/\Omega_m`$, so the same orders hold for their weighted averages. No optimality is claimed.

## Sign on the whole positive axis

Use $`P,Q,N,H,R`$ from [§§2–3 of the proof](proof.md) with the coefficients above. The denominator is positive, $`R(0)=1`$ and

```math
R'(x)=\frac{H(x)}{2\sqrt{1+x}\,Q(x)^3},\qquad H(0)=\frac1{2500}.
```

Some coefficients of $`H`$ are negative. To check the sign, divide the range of $`x/(1+x)`$ into eighths. For $`r=0,\ldots,7`$ put $`a=r+(r+1)t`$ and $`b=8-r+(7-r)t`$. Then $`x=a/b`$ covers the corresponding interval as $`t`$ runs from zero to infinity, with the upper endpoint taken as a limit. The next interval contains that endpoint whenever it is finite.

The [independent check](checks/five_digits.py) expands $`b^9 H(a/b)`$ by the binomial theorem. All ten coefficients in each of the eight polynomials are strictly positive in rational arithmetic. Hence $`R`$ increases strictly. By the weighted mean argument of §2 this gives all three comparisons. In particular the largest error for each source is attained at lens zero.

## Independent integral bounds

At lens zero set $`m=3/10`$, $`x_j=(1-m)/(m(1+j)^3)`$ and $`V(j)=2\Phi_5(x_j)/\sqrt{m(1+j)}`$. In redshift coordinates the ratio of approximate to true distance is

```math
\frac{V(0)-V(z)}{\int_0^z g(u)^{-1/2}\,du},\qquad
g(u)=0.7+0.3(1+u)^3.
```

The program integrates directly in redshift, independently of the series used for the main result. On $`[0,3]`$ we have $`g\ge1`$ and the first three derivatives of $`g`$ are bounded by 15, 8 and 2 in magnitude. The fourth derivative vanishes. The chain rule therefore bounds the absolute fourth derivative of $`g^{-1/2}`$ by

```math
\frac{105}{16}15^4+6\frac{15}{8}15^2\cdot8+
\frac34(3\cdot8^2+4\cdot15\cdot2)<10^6.
```

For composite Simpson integration with $`n=32768`$ equal subintervals and $`h=z/n`$, the error is at most $`10^6 z h^4/180`$. At each node the program rounds the integrand down to a multiple of $`10^{-24}`$ by integer square root. The positive quadrature weights sum to $`z`$, so adding $`z\,10^{-24}`$ to the upper endpoint covers that rounding. Widen both ends by the Simpson bound. The same square-root enclosure at the two endpoints bounds $`V`$. Dividing the resulting intervals and subtracting 1 gives the errors above after multiplication by 100. Run `python3 checks/five_digits.py` to check all three intervals and the sign calculation.
