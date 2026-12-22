# Exact completeness and a continuous uniform transport for the Sing law

## 1. Question and theorem

[Kipping (2016), arXiv v2, §4.2, p. 7](https://arxiv.org/pdf/1509.03483v2#page=7) estimates the share of physically allowed triples retained by Eq. (28). We determine the underlying **continuum** fraction with respect to ordinary Lebesgue measure in $`(c_2,c_3,c_4)`$. The experiment used a grid of $`10^3`$ values of $`\mu`$ and stopped at $`10^4`$ acceptances. Its observed frequency is a separate datum. The later 94.4% concerns the approximate cone sampler.

Normalize the central intensity to one and write
```math
 I(\mu)=1-c_2(1-\mu)-c_3(1-\mu^{3/2})-c_4(1-\mu^2),\qquad 0\le\mu\le1 .
```
Let $`P`$ require positive intensity, positive derivative in $`\mu`$, and $`c_3<0`$ as the negative limb curvature test. We initially use strict positivity on the closed interval, including the one-sided derivative values. Let $`M`$ impose the **modified** Eq. (28) of [§2.8](https://arxiv.org/pdf/1509.03483v2#page=4).

**Theorem.** Define
```math
 L(v)=(v-2/3)^2+1/18,\quad t=\sqrt{18}(v-2/3),\quad
 J(v)=9\sqrt{18}\left(\arctan t+\frac{t}{1+t^2}\right).
```
Put $`J_\infty=9\sqrt{18}\,\pi/2`$, $`D=12+J(1)-J(0)`$ and $`A=J_\infty-J(0)`$, where $`A`$ here is a volume factor. Then
```math
 M\subset P,\qquad |P|=D/9,\qquad |M|=A/9,\qquad
 \frac{|M|}{|P|}=\frac{A}{D}.
```
In percent the answer rounds to **94.820964605824013529%**. Section 4 gives a continuous bijection from the open unit cube onto $`P`$, with absolute Jacobian $`D/9`$ away from a null seam. The normalized uniform measures are therefore transported exactly. Section 5 treats conventions on the boundary.

## 2. Reduction to a positive quadratic

Set $`a=c_2`$, $`b=-3c_3/4`$, $`c=2c_4`$, $`x=\sqrt\mu`$. The absolute Jacobian back to the original coefficients is $`2/3`$. Differentiating and writing $`r=c_2+c_3+c_4`$ gives
```math
 q(x)=I'(\mu)=a-2bx+cx^2,\qquad
 r=a-\tfrac43b+\tfrac12c=\int_0^1 2xq(x)\,dx.
```
Thus $`q>0`$ forces $`r>0`$, and $`I>0`$ is equivalent to $`r<1`$ under that hypothesis. One can also use the exact identity
```math
 I(x^2)=1-r+\frac{x^2}{3}\{2q(x/2)+q(x)\}.
```
The curvature is $`I''(\mu)=3c_3/(4\sqrt\mu)+2c_4`$ for $`\mu>0`$. We use the limiting sign in $`\mu`$ and the operational criterion E from §§2.5 and 4.2. This direct differentiation avoids relying on the printed form of Eq. (13) or on any claim about changes of radial coordinate. Consequently
```math
 P=\{b>0,\ r<1,\ q(x)>0\text{ on }[0,1]\}.
```

For $`c\le b`$ the derivative $`q'(x)=2(cx-b)`$ is nonpositive on $`[0,1]`$, and the minimum is $`q(1)`$. For $`c>b`$ the minimum is $`a-b^2/c`$ at $`v=b/c\in(0,1)`$. This is precisely the distinction in Kipping's conditional test (26) with $`c_3<0`$. In original coordinates test $`8c_4>-3c_3`$ to decide if the interior test is needed.

In order A through G, the modified conditions read
```math
 r<1,\quad q(1)>0,\quad a>0,\quad r>0,\quad b>0,\quad c>0,\quad ac>b^2 .
```
With $`c>0`$ and $`ac>b^2`$, completing the square gives $`q>0`$ on the entire real line. Hence $`M`$ is exactly $`r<1,b>0,c>0,ac>b^2`$, and $`M\subset P`$. Uniform validity of the modified criteria follows immediately. This also explains the loss of physical profiles whose gradient minimum on the stellar disk occurs at its centre.

## 3. Volumes

### Minimum at the endpoint

Write $`m=q(1)`$ and $`d=b-c`$. Then
```math
 a=m+b+d,\quad c=b-d,\quad r=m+b/6+d/2.
```
The absolute determinant from $`(m,b,d)`$ to $`(a,b,c)`$ is one, by expansion in the first column. With $`\alpha=b/6,\ \beta=d/2`$ the region is the simplex
```math
 m>0,\quad\alpha>0,\quad\beta\ge0,\qquad m+\alpha+\beta<1.
```
The volume element in the original coefficients is $`8\,dm\,d\alpha\,d\beta`$ since $`(2/3)6\cdot2=8`$. This part has volume $`8/6=12/9`$. In particular the original lower bound $`c_4>-1`$ follows from $`d<2`$ and $`b>0`$.

**Unmodified A to G.** When $`c>b`$, F holds automatically, and G in Eq. (26) is exactly the strict vertex test. When $`c\le b`$, G is inactive (including $`c_4=0`$), B tests the minimum and the simplex gives F as just shown. In either case the positive slope gives C and D, and A then ensures positive intensity. E is exactly III. Conversely, A, B, E and conditional G already ensure all three physical conditions. This proves pointwise equivalence for the strict convention. The unmodified tests therefore retain 100%.

### Minimum at an interior vertex

Write
```math
 a=m+cv^2,\quad b=cv,\quad c>0,\quad 0<v<1.
```
Now $`q=m+c(x-v)^2`$, $`r=m+cL(v)`$, and the domain is $`m>0`$, $`m+cL(v)<1`$. The determinant from $`(m,v,c)`$ is $`c`$, by triangularity. Setting $`p=cL(v)`$ gives the volume element
```math
 \frac23\frac{p}{L(v)^2}\,dm\,dp\,dv,\qquad
 p>0,\quad m>0,\quad m+p<1.
```
Indeed the determinant for replacing $`c`$ by $`p`$ at fixed $`v`$ contributes $`1/L(v)`$. Integrating $`p`$ over that triangle gives $`\int_0^1 p(1-p)\,dp=1/6`$. Thus the vertex volume is $`\frac19\int_0^1 L(v)^{-2}\,dv`$.

### Modified criteria

For $`M`$, the same vertex representation applies with **all** $`0<v<\infty`$. Here $`m`$ denotes the global minimum over the real line, even if the vertex lies outside the disk. The inequalities in §2 prove both directions of this parametrization. Its inverse is $`v=b/c`$, $`m=a-b^2/c`$. The extension beyond 1 counts just the part of the endpoint region retained by G and F. Hence $`|M|=\frac19\int_0^\infty L(v)^{-2}\,dv`$.

Since $`L=(1+t^2)/18`$ and
```math
 \frac{d}{dt}\left(\arctan t+\frac{t}{1+t^2}\right)=\frac{2}{(1+t^2)^2},
```
we have $`J'=L^{-2}`$ and $`J(+\infty)=J_\infty`$. This proves the volume formulas. The rational enclosures in §6 establish the numerical comparison with 95%.

## 4. A three-uniform transform

Take independent $`u,w,h`$ uniform on $`(0,1)`$ and set
```math
 s=Du,\qquad r=w^{1/3},\qquad p=r\sqrt h,\qquad m=r-p.
```
Use the following two branches.

* **If $`s\le12`$**, put $`\tau=s/12`$, $`\alpha=\tau p`$, $`\beta=(1-\tau)p`$. Set $`b=6\alpha`$ and $`c=b-2\beta`$.
* **If $`s>12`$**, solve
  ```math
  J(v)-J(0)=D(1-u),\qquad 0<v<1.
  ```
  Set $`c=p/L(v)`$ and $`b=cv`$. Existence and uniqueness follow from $`J'>0`$ and $`0<D(1-u)<J(1)-J(0)`$. Bisection starts on $`[0,1]`$.

In both cases return
```math
 y=4b/3,\quad X=c/2,\qquad
 (c_2,c_3,c_4)=(r+y-X,-y,X).
```
Only the vertex branch needs a nonalgebraic inverse. The endpoint probability is $`12/D`$. The other branch has probability $`(J(1)-J(0))/D`$ and conditional density $`L(v)^{-2}/(J(1)-J(0))`$ for its direction.

**Inverse and coverage.** Given a point of $`P`$, recover $`r`$ by summation and take $`m`$ to be the minimum of $`q`$ on the interval. On the endpoint side $`p=b/6+(b-c)/2>0`$, while on the interior side $`p=cL(b/c)>0`$. In either case $`p=r-m<r<1`$. Recover $`w=r^3`$ and $`h=(p/r)^2`$. On the endpoint side recover $`s=12(b/6)/p`$ and on the vertex side recover $`s=12+J(1)-J(b/c)`$. Then $`u=s/D`$. These identities verify both compositions. At $`s=12`$ the two limiting formulas agree because $`L(1)=1/6`$ and $`b=c=6p`$. All operations are continuous on the respective pieces with these shared limits, including the inverse of the strictly increasing continuous $`J`$.

**Density.** In the endpoint simplex put $`\alpha=p\tau,\ \beta=p(1-\tau)`$. The two-dimensional determinant has magnitude $`p`$. Replacing $`m`$ by $`r-p`$ has unit determinant. Thus the volume element is $`8p\,dr\,dp\,d\tau`$. Since $`ds=12\,d\tau`$, this becomes $`(2/3)p\,dr\,dp\,ds`$. In the vertex region $`|ds|=L(v)^{-2}\,dv`$, giving the same element. Also
```math
 \left|\frac{\partial(w,h)}{\partial(r,p)}\right|
 = 3r^2\frac{2p}{r^2}=6p.
```
After substituting $`s=Du`$ the coefficient volume element is $`(D/9)\,du\,dw\,dh`$ on both pieces. By the change-of-variables theorem, for every nonnegative Borel function $`f`$ on coefficient space,
```math
 \int_P f\,d^3c=\frac{D}{9}\int_{(0,1)^3} f(\mathrm{draw}(u,w,h))\,du\,dw\,dh .
```
This proves uniformity with density $`9/D`$ on $`P`$. Equivalently $`(m,p,1-r)`$ has Dirichlet parameters $`(1,2,1)`$ since its density in $`m,p`$ is $`6p`$. Uniformly dividing $`p`$ in the first piece gives Dirichlet $`(1,1,1,1)`$ in $`(m,\alpha,\beta,1-r)`$. No independent fourth uniform is needed.

## 5. Boundaries and scope of the comparison

The seam $`b=c`$ lies in a plane. The possible equalities at the profile endpoints, at the cutoff $`r=1`$, at $`b=0`$ and at $`c=0`$ also lie in planes. A zero interior minimum implies $`ac=b^2`$ with $`c>0`$, a graph in $`a`$ with singleton sections, hence null by Fubini. The cube faces and $`s=12`$ are null as well. Assigning the seam to the first branch gives an actual pointwise inverse there.

The paper states the derivative condition for $`\mu<1`$ but tests the centre too. Omitting that endpoint can add only $`q(1)=0`$ by continuity. Allowing strict monotonicity in place of strictly positive derivative permits isolated zeros, again covered above since a differentiable increasing function has nonnegative derivative. Allowing the negative finite limit when $`c_3=0,c_4<0`$ adds only part of a plane. The same probability law applies under all these conventions. Surjectivity on the open cube refers to the strict definition in §1.

The enlarged proposal cuboid in §4.2 contains $`P`$. On the endpoint side $`0<y\le8p`$, $`-p<X\le3p`$ and $`c_2=r+(1+4\tau)p<6`$. On the vertex side $`X\le9p`$, $`c_2=m+p v^2/L(v)\le9r`$ since $`9L-v^2=8(v-3/4)^2`$, and $`y\le(8+6\sqrt2)p`$ by $`v^2+1/2\ge\sqrt2 v`$. These bounds fit inside $`(-9/2,27/2)`$, $`(-3(4+3\sqrt2),4+3\sqrt2)`$ and $`(-6,14)`$ respectively for $`(c_2,c_3,c_4)`$. Thus passing to the exact physical test in that cuboid would give the ratio above. A grid may miss narrow violations.

The percentage comparison is a scale estimate for ordinary sampling variation. For $`p=A/D`$ and $`n=10^4`$, the standard deviation of a binomial proportion is $`\sqrt{p(1-p)/n}`$. For $`K`$ binomial with these parameters, $`\Pr(|K-np|\ge k-np)`$ is 3.20% for $`k=9530`$ and 5.51% for $`k=9525`$, the lower rounding threshold. These illustrate the nominal and rounded comparisons. For §4.3 multiply $`10^6/101163869`$ by the proposal volume $`81(8+6\sqrt{2})`$. With success rate $`f`$ estimated by that fraction, the relative standard deviation is approximately $`\sqrt{(1-f)/10^6}`$ by the variance of the waiting time for a million successes and linearisation of its reciprocal. See [the calculation](checks/simulations.py).

## 6. Reproducible numerical certification

The proof uses no numerical integration to establish the exact formulas. The separate [checker](checks/check.py) verifies roundings and example draws as follows.

1. The integrand on the unit interval is $`1/L(v)^2`$. The reciprocal substitution $`v=1/z`$ gives the remaining integral from 1 to infinity as $`\int_0^1 z^2/(1-4z/3+z^2/2)^2\,dz`$.
2. In each panel of length $`1/16`$ write the denominator before squaring as $`a+bx+dx^2`$ in the displacement $`x`$ from the midpoint. The checker verifies $`a>0`$ and $`\rho=(|b|/32+d/1024)/a<1`$ on every panel. It multiplies the numerator by the rational polynomial
   ```math
   a^{-2}\sum_{j=0}^{48}(j+1)(-(bx+dx^2)/a)^j.
   ```
   The geometric derivative series converges absolutely. The discarded integrand is bounded by $`50\rho^{49}/(a^2(1-\rho)^2)`$ since $`50+k\le50(k+1)`$ and both numerators are at most one. Integrate the polynomial exactly, multiplying the bound by the length actually used. The same rule checks partial integrals at proposed inverse brackets.
3. Interval arithmetic with positive denominators gives bounds on both volume factors, both volumes, the percentage and the endpoint probability. Each entire interval must lie strictly within half a unit of the final decimal place. For every example, canonical hexadecimal binary64 values are converted to their exact dyadic rationals. The checker proves inclusion of the true direction by testing the two ends. It bounds $`r`$ and $`p`$ by rational bisection of $`r^3=w`$ and $`p^6=w^2h^3`$, then propagates intervals through the chart. It tests the original coefficient inequalities exactly and bounds the absolute error in each coordinate by $`10^{-12}`$ for those records only.
4. The independent [reference routine](checks/certified.py) for generating brackets computes $`J`$ differences over intervals of length at most $`1/8`$. For offsets $`x,y`$ from $`2/3`$, the arctangent difference is $`\arctan(\sqrt{18}\,t)`$ with $`t=(y-x)/(1+18xy)`$. Indeed $`xy\ge-(y-x)^2/4`$, so the denominator is positive and $`\sqrt{18}\,t<1`$. The scaled arctangent has alternating series $`162t\sum_{j\ge0}(-18t^2)^j/(2j+1)`$. The first omitted term bounds the error. Rounding the retained sum down on the grid $`2^{-B-10}`$ and padding one grid unit below and two above gives a valid enclosure at precision $`B`$. At most eight pieces are added. If the inverse residual interval $`[l,h]`$ at a midpoint straddles zero, the mean value theorem and $`J'\ge4`$ on $`[0,1]`$ enclose the root between the midpoint minus $`h/4`$ and the midpoint minus $`l/4`$. The resulting width is at most $`48\cdot2^{-B-10}/4<2^{-B}`$. Otherwise ordinary bisection halves the interval. A branch comparison still unresolved at this precision is reported explicitly.

The [fast implementation](sing.py) uses binary64 comparisons and is subject to rounding. Its last two bisection endpoints need not enclose the real root. The rational reference and the independently checked examples distinguish exact brackets from ordinary numerical bisection.

**Cube faces in Python.** The public transform accepts closed-cube inputs. Zero in the three coordinates is replaced respectively by $`2^{-53},2^{-159},2^{-106}`$, so the corresponding $`u,r,\sqrt h`$ start about $`2^{-53}`$ above zero. One becomes $`1-2^{-53}`$. After rounding, the program checks membership with exact fractions. If that fails, it mixes the result with $`(r/2,-r/8,0)`$ using weights $`2^{-46}`$ and then, if needed, $`2^{-40}`$ on this interior point. It returns the first passing triple, or the interior point itself if both fail. That point has sum $`3r/8`$ and minimum slope $`5r/16`$. No extra random number is used. This is a numerical convention. There is no uniform bound here on the discrepancy for every binary64 input. The independent bracket routine is for open inputs only.
