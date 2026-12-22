# The critical height of an indivisible dihedral star

## Question and answer

This page proves the statements of the [README](README.md). The source is Zhang, Guest, Connelly and Ohsaki, [*Dihedral ‘star’ tensegrity structures*](https://doi.org/10.1016/j.ijsolstr.2009.05.018), *International Journal of Solids and Structures* 47(1) (2010), 1–9. We read the [author preprint](https://www3.eng.cam.ac.uk/~sdg/preprint/Star.pdf) of 10 September 2008. All section, equation and page numbers below are those of the preprint. The publisher refused us access to the journal version, so its numbering was not checked. In [§5, p. 14](https://www3.eng.cam.ac.uk/~sdg/preprint/Star.pdf#page=14) the authors write

> we conjecture that all indivisible dihedral star tensegrity are prestress stable if the height/radius ratio is large enough

We treat the ordinary star of §§2–3, with **no member between the centres**, in three-dimensional space. Take

```math
 n\ge3,\qquad 1\le v\le n/2,\qquad \gcd(n,v)=1,\qquad
 h=H/R>0,\quad \phi=\pi v/n,\quad s=\sin\phi,\quad c=\cos\phi .
```

In particular $`0<s<1`$ and $`c>0`$, since equality $`2v=n`$ would violate coprimality. Reflection covers the opposite hand.

**Theorem.** Every such star is prestress stable if

```math
                         h>c/\sqrt{s}.                                      \tag{1}
```

In fact, set $`A=s^2`$ and $`B=\sin^2(\pi\lfloor n/2\rfloor/n)`$. The exact condition is

```math
 \boxed{\quad h>h_*,\qquad
 h_* = c\sqrt{\frac{\sqrt{1+B(B/A-1)}-1}{B}}\ .\quad}                       \tag{2}
```

When $`h_*>0`$, the height $`h=h_*`$ itself fails the test. In the case $`A=B`$, which is $`n`$ odd and $`v=(n-1)/2`$, every height works. The authors proved this case already (§4.2, equation (35)), in the stronger form of super stability. Nothing is said here about nonlinear behaviour at $`h=h_*`$.

Sections 1–3 give an independent elementary proof of (1). Sections 4–5 retain the terms needed for (2).

## 1. Realization and stress

Scale lengths by the radius and take the lower plane at zero. This preserves signs of first variations and the stress test, using the same normalized force densities. Write $`J(x,y)=(-y,x)`$, $`e(t)=(\cos t,\sin t)`$ and $`\theta_i=2\pi i/n`$, with indices modulo $`n`$. The upper and lower boundary points and centres are

```math
 (u_i,h),\ (w_i,0),\quad (0,h),\ (0,0),\qquad
 u_i=e(\theta_i),\quad w_i=e(\theta_i-\pi/2-\phi).
```

Each boundary point has a radial cable to its own centre. The upper point $`i`$ has a strut to lower $`i`$ and a crossing cable (called vertical in the paper) to lower $`i+v`$.

To compare with the paper's (2), (12), the direction of the upper reference node in the paper's coordinates is proportional to
$`(\cos(2\phi)-1+2s,\sin(2\phi))=2s(1-s,c)`$.
Its angle is $`\pi/4+\phi/2`$, since $`c/(1-s)=\tan(\pi/4+\phi/2)`$. Reflection in the horizontal $`x`$-axis in plan gives the lower strut direction. Subtracting the upper angle from both gives precisely the displayed offset. Equivalently,

```math
 w_i=-s u_i-cJu_i,\qquad w_{i+v}=s u_i-cJu_i.                              \tag{3}
```

Use force densities $`2s,-1,1`$ on radial cables, struts and crossing cables respectively, as in (9), (11) with unit crossing density. At the upper node the horizontal force is $`-2s u_i + w_{i+v}-w_i=0`$ and the vertical forces cancel. At lower $`j`$, $`u_{j-v}-u_j=2s w_j`$ by the same angles. At each centre the forces cancel because the vertices of a regular polygon sum to zero. Thus the stress is in equilibrium and strictly signed.

In fact **all** equilibrium stresses are scalar multiples. At each boundary joint vertical balance forces the two inter-ring densities to sum to zero. Following a crossing edge and returning by a strut advances the upper index by $`v`$, so coprimality makes these densities constant by type. Horizontal balance then determines every radial density. Any nonzero stress of the proper signs is a positive multiple of ours.

## 2. Test and choice of frame

For positions $`p`$ and velocities $`V`$, let

```math
 D_{ij}=(p_i-p_j)\cdot(V_i-V_j),\qquad
 Q(V)=\sum_{ij} q_{ij}\|V_i-V_j\|^2 ,
```

summing once per undirected member. Admissibility requires $`D_{ij}\le0`$ on cables and $`D_{ij}\ge0`$ on struts. Equilibrium gives $`\sum q_{ij}D_{ij}=0`$ by collecting coefficients at each joint. Every summand is nonpositive and each density is nonzero. Thus all $`D_{ij}=0`$, and conversely these equations suffice for admissibility.

We use the criterion of the paper's §4.3, equation (36). Prestress stability requires a properly signed equilibrium stress whose quadratic form is positive on every nonrigid admissible infinitesimal motion. The weighted Laplacian in (15) gives exactly the form above in three coordinates. The uniqueness just proved makes the test necessary and sufficient for this family.

The paper speaks of positivity on "the infinitesimal mechanisms" and does not say that rigid motions are left out. They must be, because a rigid motion has zero stress energy and the smallest eigenvalue could then never be positive. The paper's own figures show positive values, and the AI referee reproduced them numerically with rigid motions removed.

Subtract any infinitesimal rigid field $`T+\Omega p`$ with $`\Omega`$ skew. This preserves each $`D_{ij}`$ by skew symmetry. The polarized stress form pairs this field to zero against **every** velocity, since the coefficient at joint $`i`$ is
$`\Omega\sum_j q_{ij}(p_i-p_j)=0`$. Hence $`Q`$ is unchanged. A rotation with horizontal axis can produce any horizontal difference of the two centre velocities since the centres are separated by $`h>0`$. Subtract such a rotation and a horizontal translation to make both horizontal centre velocities zero.

The radial equations now say the boundary velocities are

```math
 (a_iJu_i,z_i),\qquad (b_jJw_j,y_j).
```

Denote the upper and lower vertical centre speeds by $`U,L`$. The only rigid motions remaining in this frame are common vertical translation and rotation about the vertical axis. Indeed, vanishing horizontal velocities at the two centres force the horizontal translation and both tilt components to vanish.

For $`j=i`$ or $`i+v`$, (3) gives
$`(u_i-w_j)\cdot Ju_i=(u_i-w_j)\cdot Jw_j=c`$.
Thus each of the two inter-ring equations is

```math
                   h(z_i-y_j)=-c(a_i-b_j).                                \tag{4}
```

In particular the sign is the same for both matchings.

## 3. A sum of squares suffices

Put $`S=\sum_i(a_i-b_i)^2,\ C=\sum_i(a_i-b_{i+v})^2`$ and
$`P=\sum_i[(z_i-U)^2+(y_i-L)^2]`$.
The horizontal stress energy equals

```math
\begin{aligned}
 &2s\sum_i(a_i^2+b_i^2)
 -\sum_i(a_i^2+b_i^2+2s a_i b_i)
 +\sum_i(a_i^2+b_{i+v}^2-2s a_i b_{i+v})\\
 &=s(S+C).
\end{aligned}
```

Here $`Ju_i\cdot Jw_j=u_i\cdot w_j=\mp s`$ for strut and crossing respectively, and the shifted squares sum to the same total. The vertical energy from (4) gives, with $`r=c^2/h^2`$,

```math
                 Q=(s-r)S+(s+r)C+2sP.                                     \tag{5}
```

Under (1) every coefficient is positive. Zero energy forces $`a_i=b_i=b_{i+v}`$ everywhere, hence one common speed by coprimality. Equation (4) gives one common boundary vertical speed and $`P=0`$ gives that speed at both centres. These are precisely the two remaining rigid motions. This proves the conjecture.

## 4. Separation of the means

To establish necessity as well, set $`k=c/h`$. Equation (4) identifies $`z_i+k a_i`$ with $`y_j+k b_j`$ across every inter-ring edge. Connectivity gives one real number $`d`$, so

```math
                     z_i=d-k a_i,\qquad y_i=d-k b_i.                       \tag{6}
```

Conversely arbitrary real arrays $`a,b`$ and numbers $`d,U,L`$ give a motion by (6), since all the first-order equations have been accounted for.

Write $`a_i=\alpha+f_i,\ b_i=\beta+g_i`$, where the arrays $`f,g`$ have zero mean. In (5), cross terms with constants sum to zero. The constant contribution is

```math
       2ns\big[(\alpha-\beta)^2+(d-k\alpha-U)^2+(d-k\beta-L)^2\big].          \tag{7}
```

Its kernel among constant motions consists precisely of rigid motions. Define the shift by $`(Tg)_i=g_{i+v}`$. The zero-mean contribution is

```math
  2s(1+r)(\|f\|^2+\|g\|^2)
       +2\langle f,[(r-s)I-(r+s)T]g\rangle.                               \tag{8}
```

Indeed the radial term adds $`2sr(\|f\|^2+\|g\|^2)`$ and the two shift norms agree. Thus (8) must be positive definite, and that suffices.

## 5. Worst frequency and exact boundary

Extend the real symmetric matrix of (8) to a Hermitian form. Positivity is equivalent because the complex value is the sum of its values on the real and imaginary parts. Use the vectors
$`n^{-1/2}(\exp(2\pi\mathrm{i}mi/n))_{i=0}^{n-1}`$, $`1\le m<n`$.
They form an orthonormal basis of the complex zero-mean space by summing a geometric series. On such a vector $`T`$ acts by $`\exp(\mathrm{i}\theta)`$, $`\theta=2\pi mv/n`$. The matrix on the two amplitudes is

```math
 \begin{pmatrix}D&F\\\overline F&D\end{pmatrix},
 \qquad D=2s(1+r),\qquad F=(r-s)-(r+s)\exp(\mathrm{i}\theta).
```

These blocks test the sign of the form. Their eigenvalues need not be the eigenvalues in the paper's orthonormal velocity coordinates. Since $`D>0`$, positivity is equivalent to $`D^2>|F|^2`$. Directly,

```math
 |F|^2/4=A(1-t)+r^2t,\qquad t=\sin^2(\theta/2).
```

Coprimality permutes all nonzero residues. Consequently $`0<t\le B`$ and $`B`$ occurs. The determinant divided by four is affine in $`t`$ and at $`t=0`$ equals $`A(2r+r^2)>0`$. Therefore all blocks are positive definite exactly when

```math
                          AB+2Ar+(A-B)r^2>0.                               \tag{9}
```

If (9) fails, the block at $`B`$ has a nonpositive eigenvalue. Taking a nonzero real or imaginary part with nonpositive energy gives a real nonzero zero-mean pair. Set $`\alpha=\beta=d=U=L=0`$ in (6)–(7). The motion is nonrigid and obstructs every proper stress by uniqueness. At equality this gives a genuine zero mode.

**Below the threshold the failure is physical.** If $`h<h_*`$, the energy of this motion is negative. The motion changes no member length to first order, so the stiffness of the members contributes nothing along it. The tangent stiffness is therefore negative in this direction for every elastic material and every level of prestress. This argument does not cover $`h=h_*`$.

Divide (9) by $`Ar^2>0`$ and put $`X=h^2/c^2=1/r`$. The condition becomes

```math
                      BX^2+2X>B/A-1 .                                      \tag{10}
```

Since $`0<A\le B`$, the left side increases strictly from zero on the nonnegative axis and solving for the nonnegative root gives (2). The family with $`A=B`$ is exactly odd $`n`$, $`v=(n-1)/2`$, for which $`h_*=0`$.

## 6. Dependence on the geometry

For fixed $`n`$, increasing $`v`$ in the admissible range strictly decreases the threshold. In (10) the right side decreases, the nonnegative root decreases, and $`c`$ decreases.

For fixed $`v`$, the threshold strictly increases with $`n>2v`$ along the admissible sizes. To see this, compare the expression (2) even at intervening integers, as a function only. Denote the nonnegative root by $`X`$. When $`n`$ increases by one, $`A`$ strictly decreases. If $`B`$ increases, use $`X^2+2X/B=1/A-1/B`$ to see that the root increases. If $`B`$ decreases, the step is even to odd. Put $`\lambda=n/(n+1)`$. For $`0<u<\pi/2`$, $`\sin(\lambda u)/\sin u`$ increases strictly in $`u`$, since its logarithmic derivative times $`u`$ is
$`(\lambda u)\cot(\lambda u)-u\cot u>0`$.
Indeed $`t\cot t`$ has derivative $`(\sin t\cos t-t)/\sin^2 t<0`$. Taking $`u=\pi v/n`$ and comparing with $`\pi/2`$ shows that the new $`A`$ divided by the old $`A`$ is strictly smaller than the new $`B`$ divided by the old $`B`$. Thus $`B/A`$ increases and (10) again gives a larger root. The factor $`c`$ also increases.

Finally, for fixed $`v`$ and $`n\to\infty`$ through coprime sizes, $`A\sim(\pi v/n)^2,\ B\to1`$ and $`c\to1`$. The root in (2) satisfies $`X\sqrt A\to1`$, by multiplying its numerator by $`\sqrt A`$. Hence

```math
                         h_*\sim\sqrt{n/(\pi v)} .
```

This explains why a per-geometry bound is the right quantifier. Even $`v=1`$ precludes a uniform finite height, and (1) is asymptotically sharp in this regime.

## 7. Exact verification of the small examples

The proof above is independent of any calculation on particular stars. The certificates in [checks/bounds.json](checks/bounds.json) illustrate (2) over the sizes of the paper's Table 1. For each $`3\le n\le10`$, let $`d=\lfloor(n-1)/2\rfloor`$. The polynomial

```math
 P_n(u)=\sum_{j=0}^d(-1)^j {n\choose 2j+1}u^j(1-u)^{d-j}
```

has as its roots in increasing order $`\sin^2(j\pi/n)`$, $`1\le j\le d`$. Indeed for $`0<\theta<\pi/2`$ it equals $`\sin(n\theta)/(\sin\theta\,\cos^{n-1-2d}\theta)`$ at $`u=\sin^2\theta`$, by the imaginary part of the binomial expansion. These are $`d`$ distinct roots of a polynomial of degree at most $`d`$ with constant term $`n`$. Thus $`d`$ disjoint ordered sign-changing intervals strictly inside $`(0,1)`$ isolate all of them. For even $`n`$, the value $`B=1`$ is added by hand.

The certificate stores integer centres for these intervals in units of $`10^{-12}`$, each with radius one unit. Its second list per size is a dictionary keyed by $`v`$. A positive-threshold entry $`m`$ claims an open interval from $`m/10^6`$ to $`(m+1)/10^6`$. For $`v=\lfloor n/2\rfloor`$ the zero marker denotes exact zero. The program [checks/check.py](checks/check.py) verifies completeness, isolates the roots with rational arithmetic and bounds

```math
                   A(h^2+1-A)^2-A(1-B)h^4-B(1-A)^2
```

at both proposed endpoints. This expression is the critical determinant times $`h^4/4`$. All factors in the three displayed products are nonnegative, so taking lower bounds in positive terms and upper bounds in subtracted terms gives a lower bound, and conversely. Strict opposite signs certify the bracket by (10). The check uses no floating-point arithmetic. The intervals were proposed by [checks/propose.py](checks/propose.py), which evaluates (2) in floating point and need not be trusted.
