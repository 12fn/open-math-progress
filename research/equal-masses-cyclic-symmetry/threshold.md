# Smaller sufficient sizes for the pattern 123

> **Checking status** — written by an AI referee and checked by two more AI sessions. No human review. The second reading uses the allowed Fourier modes to sharpen a norm bound, and uses one set of rounded constants for all four cases. This note changes only the sufficient size.

Use [Theorem 1](proof.md) with word 123. Put $`P=6k`$, $`N=k(m-6)`$ and $`L=\log N`$. Any **one** row suffices for a central configuration of $`mk`$ equal masses without a central body and with exact group $`C_k`$.

| Orders | Sufficient size |
|---|---|
| All $`k\ge2`$ | $`N\ge\max\{e^{94},(6k)^{11}\}`$ |
| All $`k\ge2`$ | $`N\ge\max\{e^{110},(6k)^{10}\}`$ |
| $`2\le k\le40`$ | $`N\ge e^{85}`$ |
| $`k=2`$ | $`N\ge e^{76}`$ |

We keep the coordinates, the energy (3) and the form (8) of the main proof. Its estimates assuming $`L\ge10000`$ are replaced below. The word count in Section 8 there still uses the original hypotheses.

## 1. The saddle argument

Use the constants
```math
 c=0.186,\quad \gamma=0.26,\quad \kappa=0.36,\quad
 B=20P\sqrt L,\qquad \delta^{-1}=9P^2L .
```
Here $`c`$ is a lower bound on absolute eigenvalues in the chosen norm. In Section 2 of the main proof it suffices to bound the initial gradient by $`\gamma cB`$ and the Hessian error by $`\kappa c`$ on the product of balls. Require the angular boundary excess to exceed $`\gamma^2 cB^2/(1-\kappa)`$.

Indeed, maximization in the negative ball is strictly concave and its outward derivative on the boundary is at most $`(\gamma+2\kappa-1)cB<0`$, by integrating first the mixed block, then the negative block. At $`z_+=0`$ the maximized value exceeds $`E(a,0)`$ by at most $`\gamma^2 c B^2/(2(1-\kappa))`$. At positive norm $`t`$ its excess is at least
```math
 -\gamma cBt+(1-\kappa)ct^2/2
```
by setting the negative coordinate to zero. Its largest possible drop is thus bounded by the same amount as the rise at zero. This excludes the angular boundary. At $`t=B`$ the lower bound beats the rise since $`\gamma+\gamma^2/(2(1-\kappa))<(1-\kappa)/2`$. The smooth elimination and minimization now work as before.

## 2. The circular well

**Polygon multiplier.** With $`\Lambda=\lambda/N`$ we have
```math
 L/(2\pi)-0.02\le\Lambda\le L/(2\pi)+0.08,
 \qquad 0.1588L<\Lambda<0.1603L .
```
On $`(0,\pi/2]`$ the difference $`\csc t-1/t`$ increases from zero to $`1-2/\pi`$. Its derivative has the sign of $`(\sin t/t)^2-\cos t`$, nonnegative by the lower Taylor bound $`1-t^2/6`$ for the ratio and the upper quartic for cosine. Pair the steps up to $`M=\lfloor(N-1)/2\rfloor`$. The leading part is $`H_M/(2\pi)`$ for harmonic number $`H_M`$. The error lies between zero and $`(1-2/\pi)/4+1/(4N)`$, including the possible opposite point. Use $`0.576<H_M-\log M<0.579`$ by comparison at 1000 and the integral test (remaining decrease at most $`1/1000`$), and $`L-0.694<\log M<L-0.693`$.

**Radius and curvature.** Write $`K,E_2`$ for the complete elliptic integrals of the first and second kind with modulus $`1/r`$, and $`D=r^2-1`$. For $`A(r)`$ the circular average of $`|r-e^{it}|^{-1}`$,
```math
 A=\frac{2K}{\pi r},\qquad -A'=\frac{2E_2}{\pi D},\qquad
 A''=\frac2\pi\left(\frac{2rE_2}{D^2}-\frac{K-E_2}{rD}\right).
```
The series in Section 4 of the main proof agrees with the binomial expansion under the integral for $`K`$ (the mean of $`\sin^{2j}`$ is $`4^{-j}\binom{2j}{j}`$). The derivatives follow from the [elliptic integral identities](https://dlmf.nist.gov/19.4#i), or differentiation under the integral and integration by parts.

At $`R=1+g`$, $`RD=2E_2/(\pi\Lambda)`$. Since $`1\le E_2\le\pi/2`$, we have $`g\le1/(2\Lambda)`$ and $`t=1-R^{-2}<0.08`$. Put $`b=\log(4/\sqrt t)`$. The [convergent series in formulas 19.12.2–3](https://dlmf.nist.gov/19.12#E2) gives
```math
 E_2\le1+(t/2)(b-1/2)+t^2 b.
```
In fact the coefficient of $`t^{j+1}`$ multiplying the logarithmic bracket starts at $`1/2`$, with successive ratio $`(j+1/2)(j+3/2)/((j+1)(j+2))`$. From $`j=1`$ onward it is at most $`3/16`$. Each bracket is at most $`b`$ since $`d(0)=\log4`$ and $`d(j)`$ decreases in that series. Thus the tail is at most $`(3/16)t^2 b/(1-t)`$. The upper bound increases up to $`0.08`$, where $`b<2.66`$. Substitution in $`g=E_2/[\pi\Lambda R(1+g/2)]`$ gives $`gL<2.24`$, then $`g<0.03`$ and $`gL>1.899`$ using $`E_2\ge1`$.

In $`A''`$ the subtracted fraction relative to the positive one is at most $`\pi\sqrt D/(4r)`$ since $`K\le\pi r/(2\sqrt D)`$. Thus with $`T=W''(R)`$,
```math
 \frac{T}{NL^2}\ge
 \frac{4(1-\pi\sqrt{0.03\cdot2.03}/4)}{\pi(2.24\cdot2.03)^2}>\tau=0.049 .
```

**Kernel estimates.** For $`1+1.89/L\le r\le1.031`$ let $`A_j`$ denote the circular mean of distance to power $`-j`$. The geometric series gives $`A_2=1/D`$. Squaring the Fourier series $`D^{-1}(1+2\sum_{n\ge1}r^{-n}\cos nt)`$ and averaging gives $`A_4=(r^2+1)/D^3`$. By Cauchy–Schwarz $`A_3^2\le A_2A_4`$. Thus
```math
 A_j\le a_j L^{j-1},\qquad (a_2,a_3,a_4)=(0.265,0.102,0.039).
```
Here the $`a_j`$ are local constants. Derivative norms of orders 1, 2, 3 of the reciprocal distance are bounded by $`1,2,6`$ times the corresponding inverse powers $`2,3,4`$. For the last bound the directional derivative of the Hessian at $`(1,0)`$ along unit $`(x,y)`$ is three times the matrix with rows $`(-2x,y),(y,x)`$. Its norm is $`3(|x|+\sqrt{4+5x^2})/2\le6`$.

## 3. The polygon norm and the spectral gap

In the notation of (4)–(6), put $`x=N/\lambda`$. On nonconstant allowed modes $`D_l\ge(4-x)\lambda`$ by the monotonicity proof and the formula for $`D_2`$. The sign test thus gives gap $`(1-x)/(5-x)>c`$. In (8) the radial gap is at least one. On the mean-free tangent space the two-site Hessian has eigenvalue $`-1`$. The three-site weights are $`4/5,4/5,1/10`$ on the two short edges and the long edge, giving absolute eigenvalues $`1,12/5`$.

We claim
```math
 \max |v_j|\le U\sqrt Q,\quad U=3.4/(N\sqrt L).
```
For $`2\le l\le N/2`$, use steps $`1\le j\le N/(2l)`$ and their opposites. In the quotient $`D_l/\lambda`$ the summands have weights proportional to $`d_j^{-1}`$ and factors $`(\sin(l\pi j/N)/\sin(\pi j/N))^2`$. Bounding the numerator sine below by its chord and using $`H_{\lfloor y\rfloor}\ge\log y`$ gives
```math
 D_l/\lambda\ge (4/\pi^2)l^2(L-\log(2l))/(L+0.51).
```
Up to $`l\le1000`$ use steps only up to $`N/(8l)`$ and replace $`4/\pi^2`$ by $`(1-(\pi/8)^2/6)^2`$ and $`2l`$ by $`8l`$. This gives $`0.8l^2`$ as a lower bound. The previous estimate gives $`0.1l^2`$ up to $`J=\lfloor N^{3/4}/2\rfloor`$. Beyond $`J`$ monotonicity bounds the sum of reciprocal weights $`1/(1+D_l/\lambda)`$ by $`10N/J^2<0.001`$ up to the midpoint.

With Fourier coefficients normalized by $`1/N`$, $`Q=N\sum_l(\lambda+D_l)|\widehat v_l|^2`$. Only multiples of $`k`$ occur. The $`j`$th positive such frequency is at least $`2j`$, so by monotonicity we can sum the estimates at $`2j`$. The term for $`j=1`$ is at most $`1/(5-x)<0.205`$. The sum for $`2\le j\le500`$ is at most $`(\pi^2/6-1)/3.2`$, followed by at most $`1/(0.4\cdot500)`$ through $`2j\le J`$. Including both signs and the constant gives
```math
 1+2(0.205+0.646/3.2+0.005+0.001)<0.1588\cdot3.4^2.
```
Cauchy–Schwarz proves the claim. For $`u_j=e^{i\theta_j}v_j`$ the chord ratios are at most $`4\sqrt{Q/N}`$ by the nearest-edge argument of (5), with constant $`(2\pi)^{3/2}/4+U\sqrt N<4`$. Also
```math
 \sum_{i<j}d_{j-i}^{-3}|u_i-u_j|^2\le2Q.
```
Split the difference into a change of local coordinate and a frame change. For the latter use the average of $`|v_i|^2,|v_j|^2`$ after squaring the two possible decompositions with factor 2. The incident weights $`d^{-1}`$ sum to $`2\lambda`$.

## 4. Five small quantities

Set $`h=T^{-1/3}`$ and $`\sigma=h^{3/2}`$. In all four rows we use
```math
 P\sqrt{L/N}<10^{-12},\qquad Lh<10^{-9},\qquad h/\delta<10^{-4},
 \qquad 2B\sqrt{h/k}<0.004,\qquad
 \frac{25\sigma\sqrt P}{\delta^2 c B}<0.002 .
```
Raise the five expressions to powers $`2,3,3,6,2`$ respectively. Using $`T\ge\tau NL^2`$, the resulting upper bounds are $`L/N`$ times
```math
 P^2,\qquad 1/\tau,\qquad 729P^6/\tau,\qquad
 40^6\cdot216P^3/\tau,\qquad (25\cdot81/(20c))^2 P^7/\tau .
```
Use either $`P\le N^{1/d}`$ for $`d=11,10`$ or the fixed cap $`240,12`$. All five bounds then decrease in $`L`$ by logarithmic differentiation. At each left endpoint raise both sides to power $`d`$ in the variable case and use $`e>2.71828`$ from the Taylor series. [The exact arithmetic](checks/threshold_bounds.py) checks these comparisons and the rounded constants.

On the product of balls $`\|z\|\le\sqrt2 B`$. Each sector carries at most $`2B^2/k`$ in squared satellite coordinates. Thus a satellite moves by at most $`\sqrt{2/k}B\sigma`$, and the change in any internal pair vector is at most $`2B\sigma/\sqrt k<0.004h`$. All radii stay within $`1.1h`$ of $`R`$, inside the range of Section 2 above. Core displacement is at most $`V=\sqrt2 BU<100P/N`$, so $`LV<10^{-10}`$. Relative core chord change is bounded by $`4\sqrt2 B/\sqrt N<10^{-9}`$. Each satellite angle differs from its cluster angle by at most $`2B\sigma`$, since its real part in that frame exceeds one. Now $`2B\sigma/\delta=\frac{40}{3}(h/\delta)^{3/2}<0.001`$. Thus all required separations and the recovery of clusters in Section 7 of the main proof hold. Equal angular gaps are strictly feasible since there are $`P/2`$ clusters.

## 5. Gradient and Hessian errors

All gradient bounds below are at zero and Hessian errors are uniform on both balls. Write $`G`$ for the gradient norm **divided by** $`cB`$ and $`J`$ for the **absolute** Hessian error in the stated norm. Add contributions as in Section 5 of the main proof.

* **Inner polygon.** Here $`G=0`$. The third derivative bound and the weighted chord estimate give $`J\le12\cdot10^{-9}/(1-10^{-9})^4<10^{-7}`$.

* **Chains.** The internal gradient cancels the linear radial force of the well. The pair Hessian change is bounded by $`6\cdot0.004/(1-0.004)^4`$ times the Laplacian with weights $`|X_i-X_j|^{-4}`$, using $`\sigma^2=h^3`$. Its norm is at most $`2.3`$, since a complete graph on $`t`$ sites with weights at most $`w`$ has norm at most $`tw`$, and the triple has gaps greater than $`1.07`$ while the pair has gap greater than 1. Hence $`J<0.057`$.

* **Well.** Since $`|W'''|\le6Na_4 L^3`$ and $`X_i^2<1.2`$, the Taylor remainder gives
```math
 G\le\frac{3.6 a_4 NL^3 h^2 \sigma\sqrt P}{cB}
 \le\frac{3.6 a_4}{20c\tau}\sqrt{Lh/P}<10^{-5}.
```
The change in $`W''/T`$ is at most $`12a_4 Lh/\tau<10^{-8}`$. Thus $`|W'|/(rT)\le3h`$ by integration. The radial projector changes by at most $`4B\sigma`$ in norm by the angular estimate. Together $`J<10^{-7}`$.

* **Quadrature.** The sum over regular sites minus $`N`$ times the mean is bounded by the integral of the norm of the angular derivative, by integration on each mesh cell. For a single satellite this gives errors of orders zero through two at most $`2\pi A_2,4\pi A_3,12\pi A_4`$. The Hessian is block diagonal. Thus
```math
 G\le4\pi a_3 L^2\sigma\sqrt P/(cB)<10^{-9},\qquad
 J\le12\pi a_4 L^3\sigma^2<10^{-9}.
```

* **Core deformation in the cross terms.** For $`j=2,3,4`$ the sum of inverse $`j`$th powers of distances to a satellite is bounded by $`1.01NA_j`$, even along the deformation. Indeed the relative quadrature error for regular sites is at most $`2\pi j L/(1.89N)`$ by differentiating the inverse power, and displacement costs a factor at most $`(1-VL/1.89)^{-j}`$. At zero only the core gradient enters, giving $`G\le1.01a_2\cdot3.4/(20c)<0.245`$. For a unit test vector each core variation is at most $`U`$, and the satellite variations have squared sum at most $`\sigma^2`$. Hence
```math
 J\le1.01N\left[2a_3 L^2(PU^2+2\sqrt P U\sigma)+6a_4 L^3 V\sigma^2\right]<10^{-8}.
```
The last term uses the change of the satellite Hessian along the core displacement. For the numerical bound use $`V<100P/N`$, $`\sigma\le1/(\sqrt{\tau N}L)`$ and $`P\sqrt{L/N}<10^{-12}`$.

* **Pairs between clusters.** In either direction there are at most three bodies in the $`j`$th next cluster. Count by the shorter route in number of gaps, so the shorter angular distance is at least $`j\delta`$ at zero and $`0.99j\delta`$ throughout. The chord bound contributes $`2/\pi`$ since radii exceed one. At zero the sum of inverse squares per body is bounded by $`6(\pi/2)^2\zeta(2)/\delta^2<25/\delta^2`$. Thus $`G<0.002`$ by Section 4. The kernel Hessian costs factor 2 and summing squared test differences costs at most twice the maximum incident weight sum. Therefore
```math
 J\le24(\pi/2)^3\zeta(3)\sigma^2/(0.99\delta)^3
 <120(h/\delta)^3.
```
Here $`\zeta(3)<1.203`$ by summing 100 terms and bounding the tail by integration.

The totals satisfy $`G<\gamma`$ and $`J<\kappa c`$.

## 6. Angles

At equal spacing, with $`M=P/2`$ clusters, the $`j`$th neighbor up to the midpoint is at distance at least $`4j/M`$. Counting both directions, at most three bodies per cluster, and dividing by two for unordered pairs gives energy between clusters at most
```math
 (3PM/4)H_{\lfloor M/2\rfloor}\le0.375P^2(1+\log(P/4)).
```
At a boundary, two bodies across the gap have distance at most $`1.031\delta+2.2h<1.04\delta`$. All other such interactions are positive. The two quadrature errors together cost at most $`4\pi P a_2 L`$. Since $`\log P\le L/10`$ in all rows, the excess divided by $`P^2 L`$ is at least
```math
 9/1.04-0.375(0.1+1/76)-4\pi a_2/12
 >400\gamma^2 c/(1-\kappa).
```
This proves the last saddle hypothesis. The rotation slice, full equations and recovery of the word in Sections 6–7 of the main proof now give the claim.

The [numerical check](checks/circular.py) compares the identities in Section 2 with direct quadrature at both multiplier bounds for each of the four lower limits on $`L`$. This is a diagnostic only. The [referee's program](audit-opus/threshold.py) evaluates a different choice of constants for these same four rows. The proof here uses [threshold_bounds.py](checks/threshold_bounds.py) independently of that program.
