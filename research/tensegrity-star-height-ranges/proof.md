# Stable height ranges with a centre member and finite motions without one

## 1. Scope and reductions

This is the full proof of the statements in the [README](README.md). In it, "stable" always means prestress stable, as defined below. The *ordinary star* is the star without a member between the centres.

We follow [Zhang, Guest, Connelly and Ohsaki](https://doi.org/10.1016/j.ijsolstr.2009.05.018) (the centre-member figure, Fig. 10 in the [author preprint](https://www3.eng.cam.ac.uk/~sdg/preprint/Star.pdf), and Eq. 36). We also use our [earlier proof for the ordinary star](../dihedral-star-tensegrity-stability/proof.md), called the *earlier proof* below, and an [earlier criterion for the star with a centre member](../dihedral-star-tensegrity-stability/audit-opus/EXTENSION.md), found by an AI referee of that proof. That criterion is the source of the scalar determinant below. We rederive it, including the zero-stress case. We allow the two offsets to be specified independently. Unequal offsets retain cyclic symmetry but generally lose dihedral symmetry.

Use the common radius as unit. The upper and lower regular $`n`$-gons, $`n\ge3`$, have points $`(u_i,H),(w_i,0)`$, where $`H>0`$, $`u_i=(\cos(2\pi i/n),\sin(2\pi i/n))`$ and $`w_i`$ is $`u_i`$ rotated by the same angle for every $`i`$. Centres on the common axis have levels $`H+g_+`$ and $`-g_-`$. Thus positive offsets are outward. All spokes to the respective centres are cables. From upper $`i`$ run a strut to lower $`i`$ and a cable to lower $`i+v`$, modulo $`n`$. Take $`1\le v\le n/2`$ by reflection. The extra member joins the centres and may be a bar or have the unilateral type required by its stress. We seek equilibrated shapes, so the twist is allowed to adjust with height. For a prescribed twist the balance test below must also hold.

For positions $`P_i`$ and velocities $`V_i`$, the admissible first variations
$`D_{ij}=(P_i-P_j)\cdot(V_i-V_j)`$
are nonpositive on cables, nonnegative on struts and zero on bars. Prestress stability means there exists an equilibrium stress (force density $`\omega_{ij}`$ nonnegative on cables, nonpositive on struts, unrestricted on bars) with

```math
 Q(V)=\sum_{ij}\omega_{ij}|V_i-V_j|^2>0
```

on every admissible velocity outside translations and rotations. Count each member once. Equilibrium at each joint is $`\sum_j\omega_{ij}(P_j-P_i)=0`$, hence $`\sum\omega_{ij}D_{ij}=0`$ for all velocities. For admissible velocities this forces equality on every member of nonzero density. Rigid velocities preserve all $`D`$ when added and pair to zero with every velocity under the polarized form of $`Q`$, by skew symmetry and equilibrium respectively.

If $`\gcd(n,v)>1`$, the inter-ring graph has separate circuits, indexed by the residue modulo the gcd. Rotate just one circuit about the axis. All lengths remain fixed, including those to the centres. The velocity is nonrigid since a stationary circuit includes three noncollinear points, and $`Q=0`$ by differentiating the squared lengths twice and using equilibrium to cancel the acceleration terms. This is the divisibility argument of the source. It also excludes duplicated matching $`v=0`$ if allowed (use stationary points on two other pairs). Henceforth assume coprimality, so

```math
 \phi=\pi v/n,\quad s=\sin\phi,\quad c=\cos\phi,\quad
 a=s^2,\quad d=c^2=1-a,\quad b=\sin^2(\pi\lfloor n/2\rfloor/n),
 \qquad 0<a\le b\le1,\quad d>0.
```

Average a candidate proper stress over cyclic rotations. Any nonzero boundary density survives in the average by the sign conditions. A stress supported only at the centre member cannot balance at a centre, so it is zero and cannot give a positive form.

Write $`-p,q`$ for the averaged inter-ring densities and $`r_+,r_-`$ for the spokes. Let $`C_s,C_c`$ be the cosines of the strut and crossing angles in plan, measured from upper to lower. The radial projection of balance at both rings gives
$`r_\pm=-(-p)(1-C_s)-q(1-C_c)`$.
Thus both spoke densities coincide. If zero, vertical balance gives $`p=q`$ and horizontal balance then gives $`p(w_{i+v}-w_i)=0`$, impossible for a nonzero boundary stress. Normalize both to one. Vertical balance gives

```math
 q-p=g_+/H=g_-/H=:G.
```

In particular **unequal offsets never work**. Write $`g=g_+=g_-`$. In complex notation let the strut and crossing angles be $`e-\phi,e+\phi`$. Horizontal equilibrium and its modulus give

```math
 e^{\mathrm i e}(G c+\mathrm i(p+q)s)=1+G,\qquad
 4apq=1+2G .
```

The lower ring equation is the conjugate. Equality $`1+2G=0`$ is impossible since coincident centres cannot balance the axial spoke forces. Thus $`H+2g>0`$. Conversely for that domain set

```math
 L=1+2G+aG^2=(1+G)^2-dG^2,\quad
 \sigma=\sqrt L/s,\quad p=(\sigma-G)/2,\quad q=(\sigma+G)/2,
 \quad
 \cos e=Gc/(1+G),\quad \sin e=-\sqrt L/(1+G).
```

These give $`p,q>0`$ and the unique twist modulo a full revolution. The centre density is $`-ng/(H+2g)`$, balancing the axial forces, and the regular polygon sums cancel horizontally. A specified unilateral member of the wrong sign therefore gives no stable heights.

At a boundary joint the two inter-ring vectors are independent since their vertical components coincide and are nonzero but their horizontal components differ. The three incident vectors have a one-dimensional dependence by the displayed stress. Its scale propagates on the connected inter-ring graph, and the centre density then follows. Hence there is no other stress direction, even without symmetry. At $`g=0`$ the unstressed centre member may be omitted, be unilateral, or be a bar. The ordinary-star sufficiency in [the earlier proof](../dihedral-star-tensegrity-stability/proof.md) still applies, and its nonpositive nonconstant modes have centres fixed, so necessity also holds. The same argument ignores the centre member entirely, so the answer is the same under the convention that an unstressed cable or strut contributes no stiffness. In this case the answer is

```math
 H>c\sqrt{\frac{\sqrt{1+b(b/a-1)}-1}{b}}.
```

## 2. Checking the reduction to one determinant

Suppose $`g\ne0`$. Every member has nonzero stress. All admissible velocities therefore preserve all lengths to first order. Subtract a rigid field to set both centre velocities to zero. This is possible since the centre link gives them equal vertical velocities, and rotations about horizontal axes can realize any horizontal difference at the distinct centres. Only axial rotation remains. Writing $`J`$ for the positive planar quarter-turn, the spoke equations give upper and lower velocities

```math
 (g z_i u_i+\alpha_i J u_i,z_i),\qquad
 (-g y_j w_j+\beta_j J w_j,y_j).
```

For an inter-ring angle with cosine $`C`$ and sine $`S`$, the length equation becomes

```math
 [H+g(1-C)](z_i-y_j)=S(\alpha_i-\beta_j).
```

The bracket is positive by $`H>0,H+2g>0`$. For either angle the ratio of $`S`$ to this bracket is
$`k=-c/(H\sqrt L)`$. Indeed

```math
 C_{s,c}=(Gd\mp s\sqrt L)/(1+G),\qquad
 S_{s,c}=-c(\sqrt L\pm Gs)/(1+G),
\quad 1+G-GC_{s,c}=\sqrt L(\sqrt L\pm Gs)/(1+G)
```

with upper signs for struts. Connectivity therefore gives exactly
$`z_i=\delta+k\alpha_i`$, $`y_j=\delta+k\beta_j`$ for a common real $`\delta`$.

The constant and zero-mean parts are orthogonal in $`Q`$ because its coefficients in these local frames depend only on index differences. For constant parameters $`z,y,\alpha,\beta`$ the energy per sector is

```math
 (1+G)[g^2(z+y)^2+(\alpha-\beta)^2]+z^2+y^2+G(z-y)^2.
```

Indeed the weighted sum of planar rotations of the two partners is $`(1+G)I`$ by horizontal balance, and their densities sum to $`G`$. The last three terms equal $`[(z+y)^2+(1+2G)(z-y)^2]/2`$. Hence the only zero is axial rotation.

On zero-mean fields take $`\delta=0`$. Set $`m=gk`$, $`r=d/H^2`$ and

```math
 N=1+m^2+k^2,\qquad E(C,S)=(1-m^2)C-2mS+k^2.
```

The squared norms at the two ends are $`N\alpha_i^2,N\beta_j^2`$, their inner product $`E(C,S)\alpha_i\beta_j`$. Thus the common diagonal is $`D=(1+G)N`$ and on the frequency $`\ell=1,\ldots,n-1`$ the off-diagonal is $`pE_s-qE_c\exp(2\pi\mathrm i\ell v/n)`$, with subscripts denoting the matching. This follows by expanding in the orthogonal basis $`\exp(2\pi\mathrm i\ell j/n)`$ on index $`j`$ (geometric sums). Complex positivity is equivalent to real positivity since the Hermitian energy is the sum for real and imaginary parts.

Write $`F_0=qE_c-pE_s`$ and $`t=\sin^2(\pi\ell v/n)`$. The two-by-two determinant is

```math
 D^2-F_0^2-4pqE_sE_c\,t.
```

At $`t=0`$ the block is positive definite by the constant calculation restricted to $`\delta=0`$ (no nonzero rotation has $`\delta=0`$). Coprimality gives $`\max t=b`$. By affinity and $`D>0`$ it suffices and is necessary to test strict positivity at $`b`$. In detail $`k^2=r/L`$, $`m^2=dG^2/L`$, $`m=\cot e`$, and the angle addition formulas give

```math
 E_{s,c}=k^2-(1+m^2)C_{c,s},\quad
 F_0=(1+G)(1-m^2)+Gk^2.
```

The latter also follows directly from balance of cosines and sines. Hence

```math
 \begin{aligned}
 L(D-F_0)&=r+2G^2(1+G)d,\\
 L(D+F_0)&=(1+2G)r+2(1+G)L,\\
 L^2 E_sE_c&=[r-G(1+G)d]^2-a(1+G)^2L\\
 &=r^2-2G(1+G)d r+(1+G)^2(G^2d-a(1+G)^2).
 \end{aligned}
```

The test, multiplying the determinant by $`L^2`$, is exactly $`\Phi>0`$ with

```math
 \Phi=(r+2G^2(1+G)d)((1+2G)r+2(1+G)L)
 -\frac{b(1+2G)}a
 [r^2-2G(1+G)d r+(1+G)^2(G^2d-a(1+G)^2)].
```

This agrees with the earlier criterion. Equality fails strict positivity. At $`g=0`$ the same expression gives the ordinary-star condition above.

## 3. A sextic and sharp bounds on the number of ranges

Fix $`g\ne0`$ and let

```math
 \epsilon=\operatorname{sign}g,\qquad U=d/g^2,\qquad
 K=H/|g|+\epsilon,\qquad T=K-\epsilon,\qquad W=K+\epsilon.
```

The entire admissible domain $`H>0,\ H+2g>0`$ corresponds increasingly to $`K>1`$. We have $`G=\epsilon/T`$, $`r=U/T^2`$, $`L=(K^2-d)/T^2`$. Substitution gives the following sign polynomial $`P(K)=aT^6\Phi`$,

```math
 \begin{aligned}
 P(K)={}&a(UT+2Kd)(UW+2K(K^2-d))\\
        &-b(K^2-1)\left[(U-\epsilon d K)^2-aK^2(K^2-d)\right]\\
 ={}&abK^6+(4ad-b+2aU)K^4+2\epsilon(bd-a)UK^3\\
    &+[d(b-4ad)-(b-a)U^2]K^2+2\epsilon d(2a-b)UK+(b-a)U^2 .
 \end{aligned}
```

In particular $`P(1)>0`$ by the product formula, and $`P`$ is positive at large $`K`$. The stable set is **exactly** $`P(K)>0`$. In particular there is always an open stable interval at each end. If $`a=b`$, all coefficients of the expanded expression grouped by powers of $`U`$ give positivity as follows. The quadratic term vanishes. The constant in $`U`$ is
$`K^2[4ad(K^2-d)-b(K^2-1)(d-aK^2)]>0`$
since $`4(K^2-d)>K^2-1`$. The linear coefficient divided by $`2aK`$ is
$`K^3+\epsilon(-aK^2+d)`$, positive since $`aK^2+d\le K^2<K^3`$.

Put $`R(x)=P(1+x)`$ and denote its coefficients by $`p_i=[x^i]R`$. Since $`p_6=ab,\ p_5=6ab,\ p_0=P(1)`$ are all positive, there are at most four changes of sign. Descartes' rule gives **at most four positive roots with multiplicity**. Each connected component of $`P\le0`$ in $`K>1`$ costs at least two roots with multiplicity, including isolated zeros. Thus there are at most **three** open ranges of prestress stability.

### Inward offsets have at most two ranges

Let $`\epsilon=-1`$. For $`a\ge1/4`$ the coefficients $`p_4,p_3`$ are positive, since

```math
 p_4=15ab+4ad-b+2aU,\qquad
 p_3=20ab+16ad-4b+(10a-2bd)U .
```

Furthermore

```math
 2p_2-p_1=8(3ab+4ad-b)+(26a-4a^2-8bd)U>0 .
```

Indeed the first bracket is at least $`3a-1+4ad>0`$ for $`a<1/3`$ in this range, and positive immediately above. The linear coefficient is at least $`34a-4a^2-8`$, increasing and positive from $`1/4`$. Thus $`p_2<0`$ forces $`p_1<0`$. This leaves at most two sign changes.

For $`a\le1/4`$ put $`f=P/[K^2(K^2-1)]`$. Partial fractions give

```math
 f=abK^2+d(4a-b)+2aU-\frac{(b-a)U^2}{K^2}
 +\frac{2d(2a-b)U}{K}
 +\frac{2a^2(d+U)}{K-1}-\frac{2ad(a+U)}{K+1}.
```

Consequently

```math
 (K^3 f'/2)'=4abK^3+d(b-2a)U
 -a^2(d+U)\frac{K^2(K-3)}{(K-1)^3}
 +ad(a+U)\frac{K^2(K+3)}{(K+1)^3}>0 .
```

Indeed the fraction with $`K-3`$ is less than one (the difference of denominator and numerator is $`3K-1`$), $`4ab>a^2d`$, and $`d(b-2a)\ge3/16>a^2`$ since $`b\ge3/4`$. Thus $`f`$ decreases then increases with a unique minimum, as the derivative has opposite limiting signs. This also bounds the roots by two with multiplicity, since the minimum has positive second derivative. In both cases the stable set has at most two components.

### Three ranges really occur

Take **$`g=1/\sqrt2`$ and any $`a\le1/256`$**. For example all coprime $`n\ge 51v`$ work by $`\sin t\le t`$ for $`t\ge0`$ and $`\pi<22/7`$. Then $`U=2d`$ and

```math
 P(K)=4ad(2K-1)(d+K^3)
 +ab(K^2-1)K^2(K^2-d)-b(K^2-1)d^2(2-K)^2 .
```

This is positive at $`K=2`$. At each of $`K=3/2,3`$ it is negative. In fact at those two rational arguments

```math
 \frac{4(2K-1)(1+K^3)+(K^2-1)K^4}{256}
 <\frac34(K^2-1)(255/256)^2(2-K)^2,
```

bounding the positive terms above and the subtracted term below. Together with positivity at 1 and infinity, this forces four distinct roots, all simple by the bound. Thus there are exactly three ranges, separated by two gaps of positive width.

### The inward example, exactly

For $`n=4,v=1,g=-21/100`$, $`a=d=1/2,\ b=1`$.
Then $`2P(K)=K^6+2UK^4-U^2 K^2+U^2`$, where $`U=5000/441`$. For $`H=j/1000`$ set $`l=j-210`$, so $`K=l/210`$. To check signs evaluate

```math
 2\cdot210^6 P=l^6+10^6 l^4-500000^2 l^2+500000^2\cdot210^2 .
```

The bounds on the roots imply that the two sign-changing brackets below isolate **all** admissible roots. The stable intervals are $`(0.42,H_1)`$ and $`(H_2,\infty)`$ with $`0.44<H_1<0.46`$ and $`0.60<H_2<0.61`$. All decimals in these inequalities are exact.

| $`j`$ | integer above |
|---:|---:|
| 422 | 1899748359184384 |
| 440 | 746445889000000 |
| 460 | −449609375000000 |
| 500 | −2332366679000000 |
| 600 | −346846239000000 |
| 610 | 721000000000000 |
| 700 | 22489297201000000 |
| 2000 | 42370370254921000000 |

### A single excluded height can occur

For $`n=4,v=1`$ the same cubic in $`K^2`$ works with either sign of $`g`$. Set
$`y=K^2/U`$, $`r_0=(\sqrt7-2)/3`$ and $`g_0^2=r_0^2(1+r_0)`$.
For $`g\ne0`$ the classification is especially simple.

* $`|g|>g_0`$ gives no gap.
* $`|g|=g_0`$ excludes exactly $`K=\sqrt{U r_0}`$ in $`K>1`$.
* $`0<|g|<g_0`$ gives one positive-width gap.

Indeed $`2P/U^2=1+U(y^3+2y^2-y)`$. The cubic has its positive-axis minimum at $`r_0`$ by differentiation, with value $`-2g_0^2`$. At and below the offset threshold, $`1/U=2g^2\le2g_0^2=r_0-2r_0^2-r_0^3<r_0`$, so the minimum is interior. The conclusions follow from $`U=1/(2g^2)`$ and positivity at both ends.

## 4. Characterization in parameter space, including tangencies

Here is a finite **height-free sign test** for precisely which parameters give gaps. It only uses $`a,b,\epsilon,U`$ and matrices of order at most six. It is one way to describe the parameter regions without a long list of discriminant inequalities. Use it after the domain and zero-offset decisions in §1. A gap means a connected component of the excluded set inside the admissible domain, possibly a single point. We also give the test for positive width.

For any real polynomial $`S`$ of positive degree $`m`$ let $`X`$ be the matrix of multiplication by $`x`$ modulo $`S`$ in the basis $`1,x,\ldots,x^{m-1}`$. For any polynomial $`h`$ form

```math
 \mathcal T_S(h)=\operatorname{sig}
 \left[\operatorname{tr}\left(h(X)X^{i+j}\right)\right]_{0\le i,j<m},
 \qquad
 C_S(h)=\frac{\mathcal T_S(h)+\mathcal T_S(xh)}2,
```

where signature is positive inertia minus negative inertia. Put both values zero for constant $`S`$. These are sign tests in the coefficients. For instance diagonalize by congruence, using a nonzero diagonal entry to eliminate its row and column. If every diagonal is zero and an off-diagonal is nonzero, first replace one of the corresponding basis vectors by the sum of the pair to get a nonzero pivot.

* **A gap occurs exactly when $`C_R(1)>0`$.**
* To distinguish the regions by number and width, for $`j=1,\dots,4`$ take

```math
 S_j=\gcd(R,R',\ldots,R^{(j-1)}),\qquad h_j=R^{(j)},
 \qquad N_j=C_{S_j}(h_j^2),\quad Z_j=C_{S_j}(h_j).
```

Then the **number of positive-width gaps** and **number of isolated excluded heights**, respectively, are

```math
 w=(N_1+N_3)/2,\qquad i=(N_2+Z_2+N_4+Z_4)/2.
```

Thus the regions of one, two or three stable ranges are exactly $`w+i=0,1,2`$ respectively. Equivalently for positive width alone use $`N_1+N_3>0`$. These formulas need no quantification over height or genericity assumptions.
* For the actual heights, order the distinct positive roots of $`R`$. Start stable at $`x=0^+`$, delete each root and switch status exactly at roots of odd multiplicity. Convert by $`H=|g|(1+x-\epsilon)`$. For algebraic inputs, the roots with their order specify exact real algebraic numbers. If isolating intervals are desired, the same trace test with $`h=(x-l)(u-x)`$ counts roots in $`(l,u)`$ by taking $`[\mathcal T_R(h^2)+\mathcal T_R(h)]/2`$. Double the upper bound until all positive roots are included and bisect, recording any exact midpoint root separately. Distinct roots have positive separation, so isolation terminates. Multiplicities follow by counting roots of the gcds in the same intervals.

**Proof of the test.** Over the complex numbers $`X`$ has characteristic polynomial $`S`$ divided by its leading coefficient, by the companion matrix form. Triangularization gives the trace form on a real polynomial $`z`$ of degree $`<m`$ as
$`\sum_{\rho} m_\rho h(\rho) z(\rho)^2`$,
with distinct roots $`\rho`$ and multiplicities $`m_\rho`$. Interpolation at the distinct roots is surjective onto the real values and arbitrary conjugate-paired complex values, by uniqueness of the interpolant of degree less than the number of distinct roots and conjugation. Nonreal pairs contribute zero signature, since a nonzero multiple inside the real part of a complex square gives one positive and one negative square. Each real root contributes $`\operatorname{sign}h(\rho)`$, counted once. Thus $`C_S(h)`$ sums these signs just on the positive roots when $`S(0)\ne0`$, as holds here.

A root of multiplicity $`j`$ is present in $`S_j`$ and has $`h_j\ne0`$. Higher multiplicities contribute zero there, and lower ones are absent. Hence $`N_j`$ counts exactly the positive roots of multiplicity $`j`$. Each positive-width gap has two odd endpoints, and every odd root is such an endpoint, since the ends of the domain are stable. An even root is isolated in the excluded set precisely when its first nonzero derivative is positive, giving the stated half-sums. This proves the characterization.

## 5. Without a centre member, the ordinary star actually flexes

**For every ordinary indivisible star of positive height at or below its critical height there is a real analytic finite motion with nonrigid initial velocity preserving every member length exactly.** This is stronger than failure of second-order rigidity and holds even if all members are replaced by bars. Above the threshold the star is locally rigid. The ordinary star has no centre member and both centres initially lie in their ring planes. The motions constructed in §§5 and 6 change the distance between the centres, so they say nothing about a star with a centre bar. That case is in [additions.md](additions.md). For divisible stars §1 already gives a finite motion at every height. When $`a=b`$ the critical height is zero, outside the positive-height domain.

Keep $`s,c,a,b,d`$ from §1. Write

```math
 H_* = c\sqrt{\frac{\sqrt{1+b(b/a-1)}-1}{b}},\quad
 \tau=H^2/d,\qquad x=s\tau,\qquad z=s+x .
```

In §§5–7, $`x`$ denotes this height parameter, unrelated to the variable of §4. Define
$`M=\sqrt{b+(1-b)x^2}`$.
The equation $`M=z`$ is exactly $`b\tau^2+2\tau=b/a-1`$, hence equivalent to $`H=H_*`$. For $`H<H_*`$ we have $`M>z`$. In the whole range $`0<H\le H_*`$ we have $`0<x<1`$ and $`z\le 1`$. Indeed $`M^2-z^2=b-a-2sx-bx^2`$ decreases, and at $`x=1-s`$ is nonpositive.

### One scalar closure equation

In the original shape the strut and crossing angles from upper to lower are $`-\pi/2-\phi`$ and $`-\pi/2+\phi`$ with cosines $`C=-s,+s`$ respectively. Start from levels $`H,0`$ and use a small real motion parameter $`t`$. Move the upper and lower boundary points vertically by $`tX_i,tY_j`$ and their centres vertically by $`h,-h`$, leaving both centres on the axis. Allow the boundary radii to adjust to preserve unit spokes,

```math
 r_X=\sqrt{1-(tX-h)^2},\qquad r_Y=\sqrt{1-(tY+h)^2}.
```

Here $`X=X_i`$, $`Y=Y_j`$ on a given pair, and $`h`$ denotes a small displacement. The required new cosine on that pair follows by setting its squared length equal to $`2-2C+H^2`$,

```math
 C'=\frac{C+Ht(X-Y)-t^2XY+th(X-Y)-h^2}{r_X r_Y}.
```

Use $`F(u)=-\arccos u`$ near $`C`$ and write $`f_C=c[F(C')-F(C)]`$. These functions are analytic near $`(t,h)=(0,0)`$ since $`0<s<1`$. Their values divided by $`c`$ must equal the lower minus upper changes of azimuth.

Denote by $`\langle\cdot\rangle_s,\langle\cdot\rangle_c`$ the averages over strut pairs $`(i,i)`$ and crossing pairs $`(i,i+v)`$, respectively. The necessary and sufficient closure equation for these azimuth changes is

```math
 \mathcal E(t,h)=\langle f_{-s}\rangle_s-\langle f_s\rangle_c=0 .
```

Indeed the prescribed differences along the single alternating circuit sum to zero precisely then. Starting at a fixed upper azimuth, accumulate the differences around the circuit. This constructs analytic azimuths along any analytic solution and preserves every length.

### Choice of the real wave

Choose $`m v\equiv\lfloor n/2\rfloor\pmod n`$, put $`\theta=2\pi m v/n`$, and take

```math
 X_i=\sqrt2\cos(2\pi mi/n+\pi/4),\qquad
 Y_i=\sqrt2\cos(2\pi mi/n+\pi/4+\delta),\qquad
 e^{\mathrm i\delta}=\frac{(1+x)e^{-\mathrm i\theta}-(1-x)}{2M}.
```

The numerator has squared modulus $`4[b+(1-b)x^2]`$. For even $`n`$, $`m=n/2`$ modulo $`n`$, $`\delta=\pi`$ modulo $`2\pi`$, and $`X_i=(-1)^i,\ Y_i=-X_i`$. For odd $`n`$, $`m`$ is a unit modulo $`n`$, and $`n\ge5`$ because the $`n=3`$ case has $`H_*=0`$. Thus all sums of nonconstant harmonics of orders 1 through 4 vanish in the odd case. In both cases the variables have mean zero, mean square one, and every odd total degree moment through degree three vanishes. The pair correlations $`p=\langle XY\rangle`$ are

```math
 p_s=\cos\delta=\frac{x-(1+x)b}{M},\qquad
 p_c=\cos(\delta+\theta)=\frac{x+(1-x)b}{M}.
```

Thus $`(1+x)p_c-(1-x)p_s=2M`$.

### Below the threshold

Set $`h=\lambda t`$. Taylor expansion gives, for either matching,

```math
 \langle f_C\rangle=
 t^2\left[C-p+C\tau(1-p)+(C-1)\lambda^2\right]+O(t^3).
```

Indeed the first-order cosine coefficient $`H(X-Y)`$ averages to zero. At second order the numerator contributes $`-XY+\lambda(X-Y)-\lambda^2`$, the inverse radii contribute $`C[(X-\lambda)^2+(Y+\lambda)^2]/2`$, and the angular correction adds $`CH^2(X-Y)^2/(2d)`$. It follows that

```math
 \mathcal E(t,\lambda t)/t^2=2(M-z)-2s\lambda^2+O(t).
```

The quotient extends analytically to $`t=0`$, since the lower coefficients vanish identically in $`\lambda`$. When $`H<H_*`$ the leading quadratic has two simple real roots. At either, the implicit function theorem gives a real analytic $`\lambda(t)`$ making the equation exact. This changes the distance between the centres to first order, so the motion is nonrigid.

## 6. At the critical height

Here $`M=z`$. Set $`h=\lambda t^2`$. The quadratic closure coefficient now vanishes by §5 at zero linear centre speed. The cubic one also vanishes by the odd moments, since simultaneous negation of $`X,Y`$ has the effect of negating $`t`$ at fixed $`\lambda`$. We compute the coefficient of $`t^4`$.

On a given edge put

```math
 D=X-Y,\quad A=(X^2+Y^2)/2,\quad B_0=3(X^4+Y^4)/8+X^2Y^2/4 .
```

Expanding the inverse radii product gives
$`1+A t^2-\lambda D t^3+(B_0+\lambda^2)t^4+O(t^5)`$.
The coefficients $`v_j=[t^j](C'-C)`$ through order four are

```math
 v_1=HD,\quad v_2=CA-XY,\quad v_3=(1-C)\lambda D+HDA,\quad
 v_4=(C-1)\lambda^2+CB_0-XY A-H\lambda D^2 .
```

Differentiation of $`F`$ gives

```math
 [t^4]f_C=v_4+\frac C d(v_1v_3+v_2^2/2)
 +\frac{1+2C^2}{2d^2}v_1^2v_2+\frac{C(3+2C^2)}{8d^3}v_1^4 .
```

In particular the terms involving $`\lambda`$ are exactly
$`(C-1)\lambda^2-H\lambda D^2/(1+C)`$.

Write $`\eta=1`$ for odd $`n`$, $`\eta=2/3`$ for even $`n`$. The fourth moments for either matching with correlation $`p`$ are

```math
 \langle X^4\rangle=\langle Y^4\rangle=3\eta/2,\quad
 \langle X^3Y\rangle=\langle XY^3\rangle=3\eta p/2,\quad
 \langle X^2Y^2\rangle=\eta(1/2+p^2).
```

For the odd case, expand products of cosines using $`2\cos u\cos v=\cos(u+v)+\cos(u-v)`$ and use the vanishing harmonics in §5. For the even case $`p=\pm1`$ and $`X^2=Y^2=1`$.

Let $`u=1-p`$. For readability define the following polynomials representing the averages of $`A^2,B_0,AXY,X^2Y^2`$ divided by $`\eta`$,

```math
 A_2=3/2-u+u^2/2,\quad B_2=3/2-u/2+u^2/4,\quad
 W=3(1-u)/2,\quad Y_2=3/2-2u+u^2 .
```

Using $`D^2=2(A-XY)`$, the $`\lambda`$-independent part of the averaged coefficient divided by $`\eta`$ is

```math
 \begin{aligned}
 Q(C,u)={}&CB_2-W+\frac C{2d}(C^2 A_2-2CW+Y_2)
 +C\tau(u+u^2)\\
 &+\frac{(1+2C^2)\tau}{2d}[(C-1)u+(C+2)u^2]
 +\frac{3C(3+2C^2)\tau^2}{4d}u^2 .
 \end{aligned}
```

Here $`Q(C,u)`$ is a scalar coefficient, separate from the stress energy of §1. Put

```math
 u_s=1-p_s=\frac{s(1+z)}{z(1-x)},\qquad
 u_c=1-p_c=\frac{s(1-z)}{z(1+x)},\quad
 \Delta=\frac{u_s}{1-s}-\frac{u_c}{1+s}.
```

The simplified $`u`$ values follow from $`b=(z^2-x^2)/(1-x^2)`$ at criticality. Define $`q=Q(-s,u_s)-Q(s,u_c)`$. Then

```math
 \mathcal E(t,\lambda t^2)/t^4=\eta q-2H\Delta\lambda-2s\lambda^2+O(t).
```

The maximum of the leading quadratic equals $`\eta q+J_0`$ where

```math
 J_0=\frac{H^2}{2s}\Delta^2=\frac{2x(2+sx)^2}{d(1-x^2)^2}>0.
```

### Sign certificate for the fourth-order term

Since $`0<\eta\le1`$ and $`J_0>0`$, we have $`\eta q+J_0\ge\min\{J_0,\,q+J_0\}`$, so it suffices to prove $`q+J_0>0`$. Substituting $`\tau=x/s,\ d=1-s^2,\ z=s+x`$ in the displayed formulas, clearing denominators and grouping by powers of $`x`$ gives

```math
 \begin{aligned}
 \frac{2d z^2(1-x^2)^2}{x}(q+J_0)
 ={}&16s^2+(30s-10s^3+s^5)x+(12-28s^2-10s^4)x^2\\
 &-(10s+29s^3+3s^5)x^3+(4-24s^2-6s^4)x^4
 -(12s+3s^3)x^5 .
 \end{aligned}
```

One check on this expansion is to multiply each $`Q(C,u)`$ by
$`4d s^2 z^2(1-x^2)^2`$ before subtracting. The $`J_0`$ contribution at that scale is $`8s^2 z^2 x(2+sx)^2`$. The final common divisor on the polynomial side is $`2s^2 x`$.

Here is a coefficient check proving positivity throughout the triangle $`s,x>0,\ s+x\le1`$. Drop the positive monomials of degree greater than two. Divide the resulting expression by $`z^2`$ and replace $`s,x`$ by $`zS,zX`$, where $`S+X=1`$. In each negative term replace the remaining power of $`z`$ by 1, lowering the expression. Homogenize to degree eight by powers of $`S+X`$. The resulting lower bound has coefficients in the order $`S^{8-j}X^j`$, $`j=0,\ldots,8`$,

```math
 (16,\ 116,\ 354,\ 608,\ 674,\ 512,\ 260,\ 80,\ 12).
```

These can be obtained by adding the binomial coefficients from each retained monomial. All are positive. This proves strict positivity for both parities.

The leading quadratic in $`\lambda`$ thus has two simple real roots. The quotient extends analytically across $`t=0`$ by the cancellations above. At either root the implicit function theorem gives a real analytic branch of exact closure. The centre velocities vanish, but the upper vertical speeds are the nonconstant $`X_i`$. A rigid velocity vanishing at both centres can only be axial rotation, giving no vertical speeds. Thus this is a finite flex with nonrigid derivative. In particular it gives a second-order flex and solves the higher-order question without needing a formal-series convergence assumption.

### All critical null directions

In fact every nonrigid admissible velocity of zero stress energy at $`H_*>0`$ integrates to a length-preserving analytic motion. To see this, use the decomposition in [§§4–5 of the earlier proof](../dihedral-star-tensegrity-stability/proof.md). Its constant term has only rigid kernel. At criticality the nonconstant blocks are positive semidefinite and singular exactly when $`\sin^2(\pi m v/n)=b`$, since their determinants are affine and strictly positive at frequency parameter zero. Each singular block has positive diagonal and complex nullity one. For even $`n`$ there is just the alternating real frequency, giving real dimension one. For odd $`n`$ the two conjugate frequencies give real dimension two. These dimensions are modulo rigid fields.

The initial derivative of any length-preserving motion has zero stress energy, by twice differentiating and summing with the equilibrium stress. For odd $`n`$, replace $`\pi/4`$ in both waves by any phase. All moment calculations are unchanged by harmonic cancellation. The phases $`0,\pi/2`$ give independent upper vertical cosine and sine speeds with fixed centres to first order, hence independent classes modulo rigid fields. Every real linear combination of these upper waves is a rescaled phase choice. Projection of the null classes onto upper vertical speeds in the frame with both centre velocities zero is well defined (only axial rotations remain) and injective by the dimension count and these independent images. Therefore the constructed curves, with rescaling of $`t`$, realize every null class. The even case needs only one such curve. Composing with a time-dependent translation and rotation realizes any desired rigid summand. Since any admissible second-order flex requires $`Q\le0`$ by the weighted second variations, this also exhausts its possible initial directions at criticality.

## 7. Above the threshold

For clarity, strict prestress stability in [the ordinary-star theorem](../dihedral-star-tensegrity-stability/proof.md) implies local rigidity here by the following direct argument. Suppose noncongruent admissible configurations approach the original one. Align each to minimize squared displacement over proper Euclidean motions, which is possible by centring and compactness of the rotation group. The displacement is then perpendicular to infinitesimal rigid motions of the original by stationarity (equivalently minimize by moving the original). Normalize it to unit norm and pass to a subsequential limit. This limit is a nonrigid admissible velocity by the linear terms of the squared length inequalities. The stress-weighted sum of changes in squared lengths is nonpositive for every aligned configuration. Its linear term vanishes by equilibrium and the remainder is exactly the quadratic stress energy of the displacement. Dividing by squared norm and taking the limit contradicts strict positivity. This gives the claimed rigidity above $`H_*`$ and completes the ordinary-star classification.

## 8. Exact computation and independent checks

The proofs above are independent of the programs. Run `bash verify.sh` in this directory. The checks described here use only the standard library of Python 3 (we used 3.12) and run one after the other.

### How the interval solver works

[heights.py](heights.py) implements a second root-counting method for §3 using Sturm's theorem. Inputs for the equal offsets can be rational $`g`$ or rational $`g|g|`$. For the sign condition §4 no rationality assumption is needed.

1. All angular data belong to the real field generated by $`y=2\cos(2\pi/n)`$. With $`S_0=2,\ S_1=y,\ S_{k+1}=yS_k-S_{k-1}`$, we have $`S_k=2\cos(2\pi k/n)`$ and $`\sin^2(\pi k/n)=(2-S_k)/4`$. By the cyclotomic irreducibility theorem a primitive $`n`$th root $`\zeta`$ has degree $`\varphi(n)`$. Over the real field generated by $`\zeta+1/\zeta`$ the extension has degree two, by the quadratic equation and nonreality. Thus the minimal polynomial of $`y`$ is the monic degree $`\varphi(n)/2`$ polynomial obtained from the reciprocal cyclotomic polynomial by dividing by $`\zeta^{\varphi(n)/2}`$ and collecting opposite powers via $`S_k`$. The code obtains the cyclotomic polynomial by removing the factors for proper divisors from $`Z^n-1`$.
2. The distinguished root lies in $`(2-40/n^2,2)`$ by $`\pi^2<10`$. All other distinct conjugates use $`2\le j\le n/2`$ with $`2-2\cos(2\pi j/n)=4\sin^2(\pi j/n)\ge64/n^2`$ by concavity of sine on the first quadrant. The root is simple, with negative sign on the left and positive on the right. Field operations use polynomial remainders and extended Euclid over rationals. A zero remainder is exact zero. Otherwise bisection with rational interval evaluation eventually determines the sign since the representative cannot vanish at the root. An exact rational root could only occur in degree one, when the representatives are constant.
3. For nonzero offset use $`R`$ of §3. For zero use the ordinary-star polynomial $`abH^4+2adH^2+(a-b)d^2`$, removing any powers of $`H`$ at the origin. Sturm chains start with the polynomial and its derivative and take negative remainders, permitting positive rescalings. The variation drop between nonroot endpoints counts distinct intervening real roots by Sturm's theorem. The last term is a gcd up to scale, so iterating on last terms counts multiplicities. A root of multiplicity $`k`$ occurs on exactly $`k`$ successive levels. Doubling and subdivision give disjoint rational isolators. If a proposed split lands on a root, the code moves halfway towards the right endpoint until it misses all roots. There are at most six such exceptions per split, so the widths tend to zero under continued subdivision. Finally the solver uses integer square roots for outward rounding after conversion back to $`H`$. The labels in the answer denote the exact ordered endpoints, even when low display precision makes the printed bounds overlap.

### What the other computations verify

* [algebra.py](checks/algebra.py) uses sparse integer polynomials. It clears the common stress denominator $`2s`$, rotation denominator $`1+G`$ and velocity denominator $`H\sqrt L`$. It verifies balance and length equations and takes the Gram determinant directly from the two partner rotations. It compares this to $`\Phi`$ after reduction by $`s^2=a,c^2=1-a,(\sqrt L)^2=L`$. It checks the height substitution, coefficients, and the derivative in §3 directly by the quotient rule.
* [ranges.py](checks/ranges.py) implements the trace test via Newton sums. The trace matrix entries are sums over roots with multiplicity by §4, so the Newton recurrences for power sums give exactly those entries. It compares distinct counts with rational Sturm chains at 200 rational parameter choices, including continuous test parameters not necessarily from polygons. It checks artificial multiplicity cases, both rational inequalities for the infinite family and the eight integers for the four-strut example. For $`n=64,v=1`$ it brackets $`a`$ between $`24/10000`$ and $`25/10000`$ using four iterates of $`u\mapsto4u(1-u)`$ up to $`1/2`$ (angle doubling). Rational interval bounds on the expanded sextic give signs $`+,-,+,-,+`$ at $`K=1.001,1.5,2,3,30`$ respectively.
* [framework.py](checks/framework.py) starts from 21 Cartesian frameworks, including the eight heights in the table of §3. For $`n=3,6`$ the second coordinate is expressed in units of $`\sqrt3`$, with the metric adjusted accordingly. All coordinates then need only a single quadratic radical. Its sign comparisons reduce to rational squaring when terms disagree in sign. The program finds all stresses by eliminating the transpose of the full length matrix, checks their signs with the chosen normalization, finds the entire velocity kernel by elimination, and tests the stress Laplacian restricted to it by symmetric elimination. A negative pivot or a nonzero residual with all diagonals zero witnesses a negative direction. Otherwise nullity six gives exactly the rigid kernel, since these frameworks span space. The zero-offset tests omit the unstressed centre member, as justified in §1.
* [flex.py](checks/flex.py) does not use the inverse cosine series of §6. It reverts the original squared distance equation coefficient by coefficient, using the forward rotation series and the product of the squared spoke radii. Specifically, with $`t=dT`$ and azimuth change $`cL`$, the new cosine is $`C\cos(cL)+c\sin(cL)`$. Its derivative in $`L`$ at zero is $`d`$. The coefficients of $`L`$ are therefore uniquely determined by the successive residuals. The check computes them through degree four, verifies both sets of harmonic moments by a separate binomial expansion, checks the subcritical quadratic and the critical polynomial after maximizing in $`\lambda`$, and recomputes all nine positive coefficients. Phase independence for odd $`n`$ follows also in this calculation, since the constant Fourier term has total exponent zero.
* [closure.py](checks/closure.py) separately checks actual finite displacements for $`(n,v)=(4,1),(5,1),(6,1),(8,1),(8,3)`$ at $`H_*`$ and $`H_*/2`$. It takes $`t=1/100`$ and bounds the product of the unit complex strut rotations and conjugate crossing rotations at scale $`10^{-40}`$, rounding out at every operation. The undeformed product is 1. Squared distances determine the new cosines and the negative sine branch gives the rotations. At criticality for $`-t/10\le h\le0`$ the real part stays positive and the imaginary part has signs $`-,+,-`$ at the endpoints and interior vertex choice $`h=-H\Delta t^2/(2s)`$ in increasing order. Below criticality the signs are $`+,-`$ at $`0,3t`$ with positive real part throughout. Thus continuity forces product 1, sufficient for closure modulo full turns. This numerical check alone makes no assertion that the resulting configurations belong to a given local branch.
* [solver.py](checks/solver.py) checks the ordinary thresholds against all 15 pairs in the [certificates of the earlier page](checks/bounds.json), verifies the printed brackets in the results, and checks the exact double root and both sides of the four-strut transition. For that test it constructs a positive square root of 7 in the real 28th cyclotomic field, checking its square and sign directly.

These are exact identity and example checks. The geometry, dimension arguments, application of the implicit function theorem and uniform quantifiers are paper proofs. There is no Lean formalization of any result on this page.

