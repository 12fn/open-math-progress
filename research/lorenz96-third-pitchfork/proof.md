# The third spatial doubling in Lorenz–96

## Statement and convention

Use the time orientation and the cyclic indexing of [van Kekem and Sterk, (1)](https://arxiv.org/pdf/1712.05730#page=2), numbering coordinates from zero. Write
```math
f_i(u,F)=u_{i-1}(u_{i+1}-u_{i-2})-u_i+F,\qquad \dot u=f(u,F).
```
Period always means *spatial* period. Let $`S`$ be the cyclic left shift.

**Theorem.** In dimension eight the four least-period-four equilibria emanating from the second pitchfork at $`-3`$ continue analytically for all $`F<-3`$. On these branches the full Jacobian has a zero eigenvalue precisely at
```math
F_*=-33/5.
```
It is simple, odd under $`S^4`$, and the only eigenvalue on the imaginary axis. Each of the four points has a nondegenerate pitchfork. In sufficiently small disjoint neighborhoods, for every sufficiently small $`F_*-F>0`$ there are two additional equilibria per point, of least period eight, exchanged by $`S^4`$. Together these eight form one shift orbit. For $`F\ge F_*`$ close enough there are only the parents in those neighborhoods.

With $`\mu=F-F_*`$, the small eigenvalue on the parent is $`\alpha\mu+O(\mu^2)`$, where $`\alpha=13945/34874>0`$. On each daughter it is $`-2\alpha\mu+O(\mu^2)`$. Thus the pitchfork opens toward **more negative forcing** and is **subcritical in the critical eigendirection**. Here subcritical means that the daughters lie on the side where the parent attracts in that direction and they repel in it. All these equilibria are unstable in the full space near the event.

This proves the third local step depicted in [Table 3 and the ensuing discussion](https://arxiv.org/pdf/1712.05730#page=24), with a remark on terminology. Fig. 9 and [Pelzer and Sterk, §3.2](https://doi.org/10.3390/mca25040078) use *supercritical* for the cascade as a whole, which is correct as a statement about the side on which branches appear when the forcing decreases. The sign of the critical eigenvalue at this step is not discussed there. Total instability alone cannot determine the critical sign. The location and branch side agree with the numerical reports. No global count of all equilibria or bifurcations is asserted.

## 1. The entire parent branch

In the fixed space of $`S^4`$ write the repeating block as
```math
U=(a+x,b+y,a-x,b-y),\qquad t=a+b,\quad e=a-b.
```
The half-differences of equations 0 and 2, and 1 and 3, are
```math
(b-1)x+ay=0,\qquad -bx+(a-1)y=0.
```
The two half-sums are
```math
b^2-ab-y^2-xy-a+F=0,\qquad a^2-ab-x^2+xy-b+F=0.
```
When $`x=y=0`$ the latter imply either $`a=b=F`$, or $`t=-1,\ e^2=-1-2F`$. The alternating branches therefore start at $`-1/2`$.

For least period four the difference matrix must be singular, so $`2ab=t-1`$, or
```math
e^2=D=(t-1)^2+1.
```
The null line is $`y=rx`$, with $`r=1-t+e=1-2b`$. Indeed $`(1,r)`$ solves the two equations and the matrix cannot vanish. Hence $`x\ne0`$, $`e\ne0`$, $`r\ne0`$, $`1+r^2=2er`$, and $`1-r^2=2(t-1)r`$. Subtracting the half-sums gives
```math
e(t+1)=x^2-y^2-2xy=2(t-2)xy.
```
Thus $`t\ne2`$. Put $`H=(t+1)/(2(t-2))`$. Then $`xy=eH`$, $`x^2+y^2=2DH`$, and adding the half-sums gives $`2F=t-D+2DH`$. In particular
```math
\boxed{F=2t+3/(t-2),\quad a=(t+e)/2,\quad b=(t-e)/2,
\quad x^2=H(D+(t-1)e),\quad y=(1-t+e)x.}\qquad\text{(1)}
```
Conversely these formulas with $`e^2=D`$ solve all equations, since $`1/r=t-1+e`$ and all the sum and difference identities reverse.

For $`F<0`$ one must have $`t<-1`$, since $`H>0`$ and $`t>2`$ gives positive forcing. On $`t<-1`$ the displayed square for $`x`$ is positive, since $`H>0`$ and $`D^2-(t-1)^2D=D>0`$, and $`F'(t)=2-3/(t-2)^2>0`$. The range is $`(-\infty,-3)`$. Each choice of signs for $`e,x`$ gives a real analytic branch. A shift sends $`(a,b,x,y)`$ to $`(b,a,y,-x)`$ and its square negates both differences. This accounts for all four choices. As $`t\uparrow-1`$, $`e\to\pm\sqrt5`$ and the differences vanish. These are exactly the alternating points at the second pitchfork, with the two signs of $`x`$ coalescing at each. In fact $`x^2`$ has a simple zero there as a function of forcing. This identifies the branches without assuming any numerical continuation.

## 2. Linearization

Write $`E_s u=(u,su)`$ for four-vectors and $`s=\pm1`$. At $`E_+U`$ the Jacobian preserves both spaces by equivariance. Denote its blocks by $`J_s`$. For $`U=(A,B,C,D_0)`$, the matrix of $`\lambda I-J_s`$ is
```math
\begin{pmatrix}
l&-D_0&sD_0&s(C-B)\\
D_0-C&l&-A&sA\\
B&A-D_0&l&-B\\
-sC&C&B-A&l
\end{pmatrix},\qquad l=1+\lambda.
```
Expansion and (1) give
```math
\begin{aligned}
(t-2)^2\det J_+&=(t+1)(-40+104t-100t^2+48t^3-8t^4),\\
(t-2)^2\det J_-&=(t+3)(41-88t+84t^2-40t^3+8t^4).
\end{aligned}\qquad\text{(2)}
```
For a reproducible algebraic check of (2), expand by permutations after replacing $`y`$ by $`rx`$. Replace pairs of $`x`$'s using (1), then pairs of $`e`$'s by $`D`$. Collect in $`h=t-2`$, allowing negative powers. This is the polynomial identity test in the verifier. It requires no assumption that the radicals generate a field of a particular degree.

Both quartic factors have strict constant sign on $`t<0`$, term by term. The unique zero for $`t<-1`$ is therefore at $`t=-3`$, giving $`F_*`$. The spacing from $`-3`$ is $`18/5`$, and the ratio to this spacing of the preceding $`5/2`$ is $`25/36`$.

At this point $`e^2=17,\ x^2=(17-4e)/5,\ y=(4+e)x`$. The product $`25\prod_{i=0}^3(d-U_i)`$ expands to
```math
25d^4+150d^3-45d^2-130d+32.
```
There are sign changes on $`(-7,-6),(-1,0),(0,1/2),(1/2,1)`$. Thus these are four isolating intervals and the coordinates are distinct. Each possible last coordinate identifies exactly one shift.

The characteristic polynomials at the critical point are
```math
\begin{aligned}
P_+(\lambda)&=\lambda^4+4\lambda^3+\tfrac{237}5\lambda^2+\tfrac{1786}5\lambda+\tfrac{6392}{25},\\
P_-(\lambda)&=\lambda(\lambda^3+4\lambda^2+\tfrac{299}5\lambda-\tfrac{742}5).
\end{aligned}\qquad\text{(3)}
```
Thus zero is simple. A nonzero imaginary root $`i\omega`$ would require $`4\omega^2`$ to equal the linear coefficient. This is impossible for $`P_-`$. For $`P_+`$ it gives $`\omega^2>237/5`$, making the real part strictly positive. The cubic in $`P_-`$ has a positive real root by its values at zero and at large positive arguments. Instability therefore persists at all nearby equilibria by continuity of the spectrum. Differentiating the simple root using (2) and (3) gives the independent crossing check
```math
-\frac{41-88t+84t^2-40t^3+8t^4}{25 F'(t) P_-'(0)}\bigg|_{t=-3}
=\frac{13945}{34874}.
```

## 3. Exact coefficient certificate

For eight-vectors put $`Q_i(u,v)=u_{i-1}(v_{i+1}-v_{i-2})`$ and $`C(u,v)=Q(u,v)+Q(v,u)`$. Use the first four entries to define
```math
q(v)=Q(E_-v,E_-v)_{0:4},\qquad c(u,v)=C(E_+u,E_-v)_{0:4}.
```
Here $`0:4`$ excludes index 4. The other four entries have even and odd parity, respectively. All blocks below are evaluated at $`F_*`$. Choose
```math
J_-v=0,\quad v_0=1,\quad p^T J_-=0,\quad p^Tv=1,\quad N=v^Tv.
```
The two even corrections $`r_0,w`$ solve
```math
J_+r_0=-\mathbf1,\qquad N J_+w=-q(v).
```
The resulting scalar identities are
```math
\alpha=p^T c(r_0,v)=\frac{13945}{34874},\qquad
\beta=p^T c(w,v)=\frac{380903}{1285356}.\qquad\text{(4)}
```

Here are complete witnesses. In each array apply each row to $`(1,e,x,ex)^T`$ and divide by the common denominator indicated. They work for all four choices of signs.

```text
v     denominator 167458
    167458         0         0         0
     56325     49161   -181045    -26415
   -226404     24980   -397830    -61860
   -214845    -22023   -620325   -146305
p     denominator 1484
       371      -165       -55        93
        79        97      -781      -239
      -267        41       465       121
        95      -107      -347       -53
r₀     denominator 3196
       850      -200      -455        50
       850       200     -2670      -655
       850      -200       455       -50
       850       200      2670       655
w     denominator 824568
     57545     -4986     -1875     11610
     57545      4986   -204870    -48315
     57545     -4986      1875    -11610
     57545      4986    204870     48315
```

All equalities through (4) can be checked by substitution with just $`x^2=(17-4e)/5`$ followed by $`e^2=17`$. In particular the second correction incorporates the norm of the right nullvector. The normalization used below is $`V=E_-v/\sqrt N`$ and $`\ell=(\sqrt N/2)(p^T,-p^T)`$. Then $`\ell V=1`$, $`\ell J=0`$, and $`Q(V,V)=E_+q(v)/N`$. This convention has $`\|V\|^2=2`$.

## 4. Local completeness and direction

Let $`U_*`$ be the critical block, $`J=D_u f(E_+U_*,F_*)`$, $`Y=\ker\ell`$, and $`\Pi=I-V\ell`$. Use coordinates
```math
u=E_+U_*+sV+z,\qquad z\in Y,\quad F=F_*+\mu.
```
Here $`s`$ is a real amplitude. The restriction of $`J`$ to $`Y`$ is an isomorphism onto $`Y`$, since its range lies there and its simple kernel is spanned by $`V`$. The analytic implicit function theorem applied to $`\Pi f=0`$ gives a unique local $`z=Z(s,\mu)`$ with $`Z(0,0)=0`$. At $`s=0`$ this describes precisely the continued parent by uniqueness. Since $`S^4V=-V`$, $`\ell S^4=-\ell`$ and $`\Pi`$ commutes with the half-turn, uniqueness gives
```math
Z(-s,\mu)=S^4 Z(s,\mu).
```
Consequently $`g(s,\mu)=\ell f(E_+U_*+sV+Z(s,\mu),F_*+\mu)`$ is odd in $`s`$.

Differentiating the complement equation at the origin gives
```math
Z_s=0,\qquad Z_\mu=E_+r_0,\qquad Z_{ss}/2=E_+w.
```
Indeed the corresponding inhomogeneous terms are zero, the all-ones vector, and $`Q(V,V)`$, respectively, all in $`Y`$. In the scalar equation all terms $`\ell J Z`$ vanish. The coefficients of $`s\mu`$ and $`s^3`$ therefore come solely from $`\ell C(E_+r_0,V)`$ and $`\ell C(E_+w,V)`$, which are (4). In particular no factorial or sign from solving the complement remains to be supplied.

Oddness and the convergent power series give
```math
g=sG(s^2,\mu),\qquad G(\rho,\mu)=\alpha\mu+\beta\rho+O((|\rho|+|\mu|)^2),
```
with $`G`$ analytic in an open neighborhood of zero. By the implicit function theorem the nontrivial curve is exactly
```math
\mu=-\frac{\beta}{\alpha}s^2+O(s^4)
=-\frac{2666321}{3597810}s^2+O(s^4).
```
As a function of $`\rho`$ the right hand side has strictly negative derivative locally. This yields exactly two nonzero amplitudes for small negative $`\mu`$ and none for small nonnegative $`\mu`$. Since $`s=\ell(u-E_+U_*)`$ changes sign under the half-turn, neither new equilibrium is fixed by it. Every proper period dividing eight divides four. Thus the least period is eight. The half-turn exchanges the two solutions, and applying $`S`$ transports this pair to each successive parent. Taking disjoint neighborhoods related by these shifts proves the orbit and counting assertions.

## 5. Why the reduced signs also determine the small eigenvalue

At any nearby solution, write the Jacobian in the fixed splitting $`\mathbb RV\oplus Y`$ as
$`\left(\begin{smallmatrix}a&b\\c&D_1\end{smallmatrix}\right)`$
using $`\ell`$ as first coordinate. At the critical point $`a,b,c`$ vanish and $`D_1`$ is invertible. Differentiating the complement equation at fixed forcing gives $`g_s=a-bD_1^{-1}c`$. For small real $`\lambda`$ the eigenvalue equation is equivalent by elimination to
```math
a-\lambda-b(D_1-\lambda I)^{-1}c=0.
```
Its derivative in $`\lambda`$ at the critical point is $`-1`$. Its value at zero is $`g_s`$. Hence the simple small eigenvalue has the same sign as $`g_s`$ when nonzero. More precisely it is $`g_s`$ times an analytic factor equal to one at the origin, by subtracting the equation at zero and dividing the difference by $`\lambda`$ analytically. The factor is even in $`s`$ because the block expressions are conjugated by the half-turn, with the first coordinate changing sign. Thus it is $`1+O(|\mu|+s^2)`$. On the parent, $`g_s=\alpha\mu+O(\mu^2)`$. On a daughter, $`G=0`$ and $`g_s=2s^2 G_\rho=-2\alpha\mu+O(\mu^2)`$. This proves the dynamical assertions directly from the equilibrium reduction.

## 6. Repetition

For $`n=8k`$, $`k\ge1`$, repeat the eight coordinates $`k`$ times. This linear isomorphism onto $`\mathrm{Fix}(S^8)`$ intertwines the vector fields component by component. The theorem therefore holds there with the same parameters and direction, as in the invariant-space argument of [van Kekem and Sterk, Proposition 2](https://arxiv.org/pdf/1712.05730). It supplies no exclusion of transverse eigenvalues in higher dimensions. In particular this does not settle the general cascade conjecture.
