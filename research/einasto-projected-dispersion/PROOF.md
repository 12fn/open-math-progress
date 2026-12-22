# When does an isotropic Einasto sphere have a central depression in projection?

**Result.** For every finite $n>0$ the projected Jeans dispersion strictly decreases from the centre to zero if $`n\le n_*`$, and otherwise strictly increases to one maximum at positive radius and then strictly decreases to zero. The unique transition satisfies
```math
0.627237841009447<n_*<0.627237841009448.
```
In particular $3/5$ is on the decreasing side. Sections 1–4 and 6–7 are hand proofs from the cited definitions. Section 5 proves the error bounds by hand and checks rational inequalities by computer outside Lean. No plotted data enter the proof. For $`n<1/2`$ these are statements about formal Jeans moments, because the isotropic distribution function is then negative somewhere (Baes, §4.2).

The decrease for $n\le1/2$ and the central depression at larger $n$ were already claimed by Baes from numerical models. The [README](README.md) says what is new as far as we found.

## Source and interpretation (citation)

Maarten Baes, [The Einasto model for dark matter haloes](https://doi.org/10.1051/0004-6361/202244567), A&A **667**, A47 (2022), [§4.1, p. 6](https://backoffice.biblio.ugent.be/download/01GQF20SENRN4X20SJNP5WG802/01GQF24QYZ5S91ATY256HMVEQ0#page=6), unnumbered discussion of Fig. 3b (fractions re-typeset) reads

> Models with $n\leq\tfrac12$ have a monotonically decreasing line-of-sight velocity dispersion profile, whereas the profile for models with $n>\tfrac12$ have a central depression.

We take the shape terms from the immediately preceding discussion of intrinsic dispersion on [p. 5](https://backoffice.biblio.ugent.be/download/01GQF20SENRN4X20SJNP5WG802/01GQF24QYZ5S91ATY256HMVEQ0#page=5). In particular a depression starts with an increase, reaches a maximum and gives way to a decline. The other case is monotone over the full radial range. Here the independent variable is projected radius with $n,M,r_h$ fixed. There is no aperture averaging. Fig. 3 samples $n=0.5$ and $n=1$ with nothing between, and all its curves agree with the theorem. The disagreement is only for $`1/2<n\le n_*`$. The paper's **intrinsic** threshold $1/2$ is correct, as confirmed in §7. Below $1/2$ we describe formal Jeans moments only, as in the dashed curves and §4.2, pp. 6–7.

## 1. Projection and units (citation and hand reduction)

Use Baes (2022), §2.1, Eqs. (1), (3), and the paper cited there for the dynamical formulae, Baes, Camps & Vandenbroucke, [SpheCow](https://doi.org/10.1051/0004-6361/202141281), A&A **652**, A36 (2021), [Eqs. (3), (7), (13), (15)–(16), pp. 2–3](https://backoffice.biblio.ugent.be/download/8720626/8720627#page=3). Take length unit $L=r_h/d^n$, where $\Gamma(3n,d)=\Gamma(3n)/2$ with upper incomplete gamma. Take central density $\rho_0$ as density unit and $4\pi G\rho_0 L^2$ as squared speed unit. With dimensionless radii the density, mass divided by $4\pi\rho_0 L^3$, and isotropic pressure in the corresponding units are
```math
\rho(r)=e^{-r^{1/n}},\qquad
m(r)=\int_0^r s^2\rho(s)\,ds,\qquad
p(r)=\int_r^\infty \rho(s)\frac{m(s)}{s^2}\,ds.
```
This is the self-gravitating model with vanishing pressure at infinity. In particular $m(\infty)=n\Gamma(3n)$ and the squared speed unit is $(GM/r_h)d^n/[n\Gamma(3n)]$.

Set $t=R^2$ and $r=\sqrt{t+z^2}$. Isotropy makes $p$ the pressure in the viewing direction as well. Substituting $z=\sqrt{r^2-R^2}$ in the surface density and projected pressure integrals cancels a common factor two in the ratio. Write
```math
D(t)=\int_0^\infty \rho(r)\,dz,\qquad
P(t)=\int_0^\infty p(r)\,dz,\qquad
S(t)=P(t)/D(t)=\sigma_{\rm los}^2(R).
```
Both integrals are positive and finite. Indeed $m(s)\le s^3/3$, so $`p(r)\le\int_r^\infty s\rho(s)\,ds/3`$. Integrating this bound at $r=z$ gives $`\int_0^\infty s^2\rho(s)\,ds/3`$ by Tonelli. Since $r\ge z$, these bounds and $\rho(z)$ dominate the respective projections for all $t\ge0$, giving continuity by dominated convergence. The positive square root and the change from $t$ to $R$ preserve strict order.

## 2. Central coefficient (hand proof)

Let $a=1/(2n)$, $x=r^2$, and
```math
f(x)=e^{-x^a},\qquad
g(x)=m(\sqrt x)/x^{3/2}=\int_0^1 u^2 e^{-u^{1/n}x^a}\,du,\qquad
w(x)=-f'(x)=a x^{a-1}f(x).
```
The integral extends $g$ continuously to $g(0)=1/3$. For $x=t+z^2>0$ the derivatives in $t$ of the pressure and density integrands are $-f(x)g(x)/2$ and $-w(x)$ respectively, by the fundamental theorem of calculus. The former is bounded in absolute value by $\rho(z)/6$. On $0\le t\le T$, for $`0<z\le1`$, the latter is bounded by $C_T(1+z^{2a-2})$, integrable when $`n<1`$. At $z\ge1$ it is bounded by a polynomial in $z$ times $\rho(z)$. These bounds also dominate difference quotients by the mean value theorem for $z>0$. Thus $P'$ for all $n$, and $D'$ for $`n<1`$, extend continuously to the right derivative at zero by dominated convergence. Away from $t=0$ both conclusions hold for every $n$ by bounding $x$ below on compact positive $t$ intervals.

For $`0<n<1`$ substitution of $v=z^{1/n}$ gives $D(0)=n\Gamma(n)$ and $D'(0+)=-\Gamma(1-n)/2$. Define
```math
I_k(n)=\int_0^1 \frac{u^2\,du}{(1+u^{1/n})^{kn}},\qquad J_k=n\Gamma(kn)I_k(n),\quad k=1,3 .
```
Switching the two nonnegative integrals of $P(0)$ by Tonelli gives $`\int_0^\infty \rho(s)m(s)\,ds/s`$. Hence
```math
P(0)=J_3,\qquad P'(0+)=-J_1/2,
\qquad J_k=\int_0^\infty s^{k-1}\rho(s)g(s^2)\,ds .
```
Indeed insert the integral for $g$, apply Tonelli again and set $v=(1+u^{1/n})s^{1/n}$ in the $s$ integral. The bound $g\le 1/3$ ensures finiteness. The quotient rule yields
```math
\boxed{S'(0+)=\frac{J_3\Gamma(1-n)/D(0)-J_1}{2D(0)}
=\frac{I_1(n)}2\,[F(n)-1]},\qquad
F(n)=\frac{\Gamma(3n)\Gamma(1-n)}{n\Gamma(n)^2}\frac{I_3(n)}{I_1(n)} .\qquad\text{(1)}
```
Thus $\sigma_{\rm los}(R)=\sqrt{S(0)}+R^2 S'(0+)/(2\sqrt{S(0)})+o(R^2)$ in this range.

For $n\ge1$, $w$ decreases with $x$ and $`\int_0^1 w(z^2)\,dz=\infty`$. As $t\downarrow0$, monotone convergence gives $-D'(t)\to\infty$. Consequently $S'(t)\to+\infty$, since $P'$ is bounded and $D(0),P(0)>0$. Continuity and the mean value theorem give the same infinite right slope in $t$.

For clarity the ordinary right derivative in **radius** of the dispersion is zero even then. On $0\le R\le1$ the density derivative in $R$ has absolute value $(1/n)r^{1/n-1}\rho(r)R/r$, bounded at $`0<z\le1`$ by $C(1+z^{1/n-1})$, and by a polynomial times $\rho(z)$ at infinity. It tends to zero for each $z>0$. The pressure derivative is bounded by $\rho(z)/3$ and likewise tends to zero. Apply the mean value theorem and dominated convergence as above, followed by the quotient and square root rules.

## 3. A ratio describing the whole profile (hand proof)

Write $q(x)=f(x)g(x)/2$ and
```math
h(x)=q(x)/w(x)=x^{1-a}g(x)/(2a),\quad x>0.
```
Since $`p(\sqrt x)=\int_x^\infty q(v)\,dv`$ and $`f(x)=\int_x^\infty w(v)\,dv`$ (also at zero by limits), integration first in $z$ by Tonelli gives
```math
P(t)=\int_0^\infty y^{1/2}q(t+y)\,dy,\qquad
D(t)=\int_0^\infty y^{1/2}w(t+y)\,dy.\qquad\text{(2)}
```
Here $y=v-t$ and the allowed $z$ interval has length $\sqrt y$. The first derivatives in §2, by the substitution $y=z^2$, are $-1/2$ times the corresponding integrals with $y^{-1/2}$ replacing $y^{1/2}$ wherever finite.

In particular $S(t)$ is a weighted average of $h(t+y)$. Since $g(x)\le m(\infty)x^{-3/2}$ this gives $`0<S(t)\le m(\infty)t^{-1/2-a}/(2a)`$ for $t>0$. Also, for the probability measure with density $y^{1/2} w(t+y)/D(t)$, we have
```math
S'(t)=-\tfrac12\mathrm{Cov}\,\big(h(t+y),1/y\big).\qquad\text{(3)}
```
We use this at $t>0$ or at $t=0$ for $`n<1`$. All moments appearing here are finite by Sections 1–2. Where $h$ strictly decreases throughout $(t,\infty)$ the covariance is strictly positive. Indeed twice the covariance is the expectation of the product of differences of the two functions on two independent draws. Expansion is integrable by the same moments and independence, and the product is positive off the diagonal.

When $a\ge1$, $g$ is strictly decreasing so $h$ is strictly decreasing. This proves strict decrease, including $`S'(0+)<0`$, for $`0<n\le1/2`$. For $`a<1`$, differentiating $m(\sqrt x)x^{-3/2}$ gives
```math
\frac{xh'(x)}{h(x)}=1-a+\tfrac12\big(f(x)/g(x)-3\big).
```
Now $`g/f=\int_0^1 u^2\exp[(1-u^{1/n})x^a]\,du`$ increases strictly from $1/3$ to infinity (restrict to $`1/4<u<1/2`$ for divergence). The derivative with respect to $\log x$ of $\log h$ thus decreases strictly from $1-a$ to $-1/2-a$. Thus $h$ rises from zero to one peak, then decreases to zero. Equation (3) already shows strict decrease of $S$ beyond that peak's abscissa.

## 4. Exact transition equation and uniqueness (hand proof)

The equation is
```math
\boxed{\Gamma(3n)\Gamma(1-n) I_3(n)=n\Gamma(n)^2 I_1(n)},\qquad 0<n<1.\qquad\text{(4)}
```
Section 3 excludes solutions through $1/2$. For $`1/2\le n<1`$, let $\psi=(\log\Gamma)'$. We need only that $\psi$ increases and $\psi(x+1)=\psi(x)+1/x$. Indeed, on compact positive parameter intervals the gamma integral may be differentiated twice by domination with endpoint powers of its variable times $e^{-v}(1+|\log v|^2)$. The second derivative of $\log\Gamma$ is the positive variance of $\log v$ under the normalized gamma density. Integration by parts gives the gamma recurrence, hence the stated identity.

Since $3n\ge n+1$ and $n+1\ge2-n$, the log derivative of the gamma factor in (1) is bounded below by
```math
\begin{aligned}
3[\psi(3n)-\psi(n)]+\psi(n)-\psi(1-n)-1/n
&\ \ge 3/n +1/(1-n)-1/n-1/n\\
&= 1/n+1/(1-n)\ \ge 4 .
\end{aligned}
```
For $`0<u\le1`$, put $b=u^{1/n}$. The derivative of $n\log(1+b)$ is $\log(1+b)-b\log b/(1+b)$, between zero and $\log 2$ because its derivative as a function of $b$ is $-\log b/(1+b)^2\ge0$. Thus the derivative of the integrand of $I_k$ lies between $-k\log 2$ times that integrand and zero. The integrable majorant $k(\log 2)u^2$ justifies differentiation by dominated convergence. We obtain
```math
(\log F)'\ge4-3\log 2>0.
```
Moreover $`F(1/2)<1`$ by (1), (3), and $F\to\infty$ as $n\uparrow1$ by the gamma recurrence and dominated convergence for $I_k$ (majorant $u^2$, positive limits). This proves existence and uniqueness in $(0,1)$ as well as the sign on either side. The infinite derivative case in §2 gives no further reversal.

## 5. Rational certificate (hand bounds and exact computation)

Here are all the estimates used by [certify.py](certify.py). They avoid numerical special functions.

* Set $B(x)=e^{64}\Gamma(x)/64^x$, with $`0<x\le2`$ at every call. On $`0<v<64`$ substitute $v=64s$ and expand $e^{64(1-s)}$. Nonnegative terms allow termwise integration by Tonelli. Integrating $s^{x-1}(1-s)^j$ on $[0,1]$ gives $j!/[x(x+1)\cdots(x+j)]$ by repeated integration by parts. Thus the series starts at $1/x$ with successive ratio $64/(x+j+1)$ from term $j$ to $j+1$, indexing from zero. For the omitted part $v\ge64$, use $v^{x-1}\le v$ and $64^x\ge1$ to bound its contribution to $B$ by $\int_{64}^\infty v e^{64-v}dv=65$.
* Set $A_k=2^{3n}I_k/n$. Substitute $v=u^{1/n}/(1+u^{1/n})$ to obtain $A_k=2^{3n}\int_0^{1/2}v^{3n-1}(1-v)^{-1-(3-k)n}dv$. The binomial series converges here with nonnegative terms, so Tonelli gives a first term $1/(3n)$ and successive ratio
```math
\frac{(j+1+(3-k)n)(3n+j)}{2(j+1)(3n+j+1)}.
```
* Sum terms $0$ through $N-1$, with $N=192$ for $B$ and $96$ for $A_k$. Starting at $j=N$ both ratios are below $2/3$ (the second is at most $(1+2/(j+1))/2$). The missing series is between zero and three times term $N$. Include the separate $65$ upper allowance for $B$.
* All factors are positive in
```math
F=\frac{64 B(3n)B(1-n) A_3}{n B(n)^2 A_1}.
```
  The $64$ comes from $3n+(1-n)-2n=1$. Use lower numerators and upper denominators for a lower bound, and reverse for an upper bound. At $3/5$, also enclose $2^{-9/5}$ by fifth powers to recover $I_1=n2^{-9/5}A_1$. The code multiplies the more negative bound on $F-1$ by the larger positive multiplier for the lower slope bound.

**Exact computation outside Lean.** The script uses Python integers and fractions, decimal strings for rational inputs, and floor and ceiling at output. Running `python3 -I certify.py` gives [certify.out](certify.out). Writing the index as a subscript gives
```math
-0.012188708305122 < S_{3/5}'(0+) < -0.012188708305121 .
```
At the two rational endpoints in the opening bracket, respectively, $10^{18}(F-1)$ lies in $(-877,-876)$ and $(3014,3015)$. This proves the enclosure by §4.

## 6. Why a later rise cannot be hidden (hand proof)

It remains to handle $`a<1`$ globally. Averages of peaked functions need justification here. We prove that **every stationary point at $`t>0`$ satisfies $`S''(t)<0`$**.

Fix such a $t$, let $\lambda=S(t)$ and put $k(x)=q(x)-\lambda w(x)=w(x)(h(x)-\lambda)$. From (2) and its first derivative, $H=P-\lambda D$ has $H(t)=H'(t)=0$, so
```math
\int_0^\infty y^{1/2}k(t+y)\,dy
=\int_0^\infty y^{-1/2}k(t+y)\,dy=0.\qquad\text{(5)}
```
These are absolutely convergent. The single peak of $h$ and $\lambda>0$ allow at most two sign changes, with negative eventual sign. A constant sign is impossible. A single change from positive to negative at $b$ would make the integral of $(y-b)y^{-1/2}k(t+y)$ strictly negative, contradicting (5). Hence there are two crossings $`0<c<b`$, with signs $-,+,-$ in order. In particular $`h(t)<\lambda`$ and $h$ increases up to the first crossing. Since $w$ decreases for $`a<1`$, $k(t+y)>k(t)$ for $`0<y\le c`$.

The second identity in (5) implies $`\int_c^\infty y^{-1/2}k(t+y)\,dy>0`$. The positive portion precedes the negative portion, so
```math
\int_c^\infty y^{-3/2}k(t+y)\,dy
\ \ge\ b^{-1}\int_c^\infty y^{-1/2}k(t+y)\,dy>0 .
```
This and $`k(t)<0`$ yield
```math
\int_0^\infty y^{-3/2}\big[k(t+y)-k(t)\big]\,dy>0 .\qquad\text{(6)}
```
The subtraction makes the integral convergent at zero by smoothness and leaves an integrable tail at infinity.

For $s$ in a compact neighborhood of $t$ inside $(0,\infty)$, $k'(s+y)$ is bounded near $y=0$ and at infinity by a polynomial in $y$ times $e^{-y^a}$. This follows from $q=fg/2$, $2xg'=f-3g$ and the explicit $w$. The same estimates apply separately to $q',w'$. Thus differentiating $H'$ in the translated variable under $y^{-1/2}dy$ is justified by dominated convergence, and $P,D$ are twice continuously differentiable there. Integration by parts gives
```math
H''(t)=-\tfrac12\int_0^\infty y^{-1/2}k'(t+y)\,dy
=-\tfrac14\int_0^\infty y^{-3/2}[k(t+y)-k(t)]\,dy<0 .
```
The boundary term $y^{-1/2}[k(t+y)-k(t)]$ vanishes at both ends. As $H=D(S-\lambda)$, this is $D(t)S''(t)$.

Every interior zero of $S'$ therefore crosses from positive to negative. There cannot be two such zeros, since between them the function would attain an interior minimum. If $S'$ starts negative, it has no zero at all: $S'$ would be positive just before such a zero and negative near $0$, which gives an earlier zero, but there is at most one. If it starts positive, (3) eventually gives a negative value, so exactly one zero occurs. Sections 2–5 settle the initial signs for all $`n\ne n_*`$.

At $`n=n_*`$, take $`n_j\uparrow n_*`$ from the decreasing side, with $n_j\ge1/2$. For each fixed $t$, the integrals (2) converge to their counterparts at $`n_*`$. In detail, $g$ is continuous in $n$ by domination by $u^2$ in its defining integral. For $x=t+y\le1$ the integrands of (2) are bounded by a constant times $\sqrt y(1+x^{-1/2})$, and for $x\ge1$ by a constant times $`\sqrt y\,e^{-\sqrt x}`$ because $`1/2<a\le1`$. These are integrable in $y$. Dominated convergence and positivity of $D$ give pointwise convergence of $S$. Hence $S$ is nonincreasing at $`n_*`$. An interior zero of $S'$ would require an increase just before it by (6), which is impossible. Thus $`S'<0`$ everywhere on $(0,\infty)$ even at this index, where the central coefficient vanishes. Continuity at zero and the tail bound in §3 finish the result.

## 7. Intrinsic comparison and physical range (hand proof)

The intrinsic squared dispersion at $x=r^2$ is $V(x)=p(\sqrt x)/f(x)$. It is the $w$-weighted average of $h$ from $x$ to infinity, with $V'=(w/f)(V-h)$. For $a\ge1$ this gives strict decrease. For $`a<1`$, $V(0)>0=h(0)$ by continuous extension, whereas $`V<h`$ at and after the peak of $h$. Before that peak $`\big[f(V-h)\big]'=-fh'<0`$. This proves precisely one rise and fall for every $n>1/2$, supporting the intrinsic distinction on p. 5. Projection changes the weights through the square root in (2).

For completeness, the example at $3/5$ is in the physically admissible range. In the same units the relative potential is $\Psi(r)=\int_r^\infty m(s)s^{-2}ds$ by spherical gravity, finite even at zero by the mass bounds. For $x>0$, $d\Psi/dx=-g/2$ and
```math
\frac{d\rho}{d\Psi}=2a x^{a-1} f(x)/g(x).
```
For $a\le1$ this is strictly decreasing in $x$, with limit zero at infinity by exponential decay and $m(\infty)>0$. Its derivative is negative at every positive finite $x$ because $(g/f)'>0$ for $x>0$ (differentiate on compact positive intervals under the bounded $u$ integral). Thus $d^2\rho/d\Psi^2>0$ on $`0<\Psi<\Psi(0)`$. **Citation.** The isotropic Eddington inversion in [SpheCow, §2.1.2, Eqs. (17)–(18), p. 3](https://backoffice.biblio.ugent.be/download/8720626/8720627#page=3) integrates this against a positive multiple of $(\mathcal E-\Psi)^{-1/2}$ from zero to $\mathcal E$ with zero outer boundary term. For interior energies it is finite by smoothness at the upper endpoint and the finite change of $d\rho/d\Psi$ near zero. The distribution is positive there. No change to the paper's physical consistency threshold is implied.

**Limiting labels in the figure (citation and hand check).** Baes §3.1, pp. 3–4, treats the uniform ball and the scale-free limit separately. For the formal $n=0$ ball of radius $b$ in units with density one and $4\pi G=1$, $m(r)=r^3/3$ inside and $p(r)=(b^2-r^2)/6$ there, vanishing outside. Averaging over $`0<z<\sqrt{b^2-t}`$ gives $S(t)=(b^2-t)/9$ for $`0\le t<b^2`$. Beyond the edge the projected density vanishes. The $n=\infty$ limiting power law $r^{-3}$ has divergent mass and is outside the finite-mass assertion.
