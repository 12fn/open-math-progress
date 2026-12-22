# Theorem 20. Equilibria for sites on an affine line

**Theorem.** Let $n\ge2$, let $c_1,\ldots,c_n$ be distinct points on any one line in the Euclidean plane, let $m_i>0$, and let $O$ be any point of the plane. There is an absolute constant $C$ such that
```math
X-O-\sum_{i=1}^n m_i\frac{X-c_i}{|X-c_i|^3}=0,\qquad X\notin\{c_i\},
```
has at most $Cn$ distinct real solutions. Degenerate solutions are included. Each solution is counted once, not with multiplicity.

The constant obtained below is ineffective. We first prove the local lower bound (87) and energy bound (86) under explicit hypotheses on two intervals. We then derive those hypotheses from a hypothetical failure of the theorem. The last part uses the energy to count disks on a complex curve and applies Green's identity there. All numbered formulas used below are given here. Some numbers are retained to identify the estimates.

We write $B(p,d)$ for a Euclidean disk, $dA$ for area and $\Delta=\partial_x^2+\partial_y^2$. Constants $c,C$ can change between uses. The notation $\asymp$ means inequalities in both directions with positive constant factors. In sequential estimates constants can depend on the fixed limit and the fixed geometric choices, never on the index. A subscript 0 on limiting data denotes the limit.

## 1. Uniform lower bound and energy in the two projections

### 1.1. The kernels and the local hypotheses

Let $\kappa+\beta=1$ with $0\le\kappa\le1$. Let $\lambda$ be a probability on the one-point compactification $\widehat{\mathbb R}$ of the real line. On the finite line write $d\nu(a)=(1+a^2)^{3/2}d\lambda(a)$. Use independent variables
```math
\Im z>0,\quad \Im w<0,\quad x=(z+w)/2,\quad y=(z-w)/(2i),\quad d_{zw}=z-w .
```
All powers use separate principal branches, with upper values in $z$ and lower values in $w$ on reaching the real line. Set
```math
V=\frac{\kappa}{2}(zw-1)+\beta(y-1)+
\int\left[\frac{(1+a^2)^{3/2}}{\sqrt{z-a}\sqrt{w-a}}-(1+a^2)-ax\right]d\lambda(a).
\qquad\text{(37)}
```
This is zero at $(i,-i)$. Define $F_1=2V_z$, $F_2=2V_w$. Thus
```math
F_1=\kappa w-i\beta-
\int\left[(1+a^2)^{3/2}(z-a)^{-3/2}(w-a)^{-1/2}+a\right]d\lambda(a),
```
and
```math
F_2=\kappa z+i\beta-
\int\left[(1+a^2)^{3/2}(z-a)^{-1/2}(w-a)^{-3/2}+a\right]d\lambda(a).
```
The compensations are part of the integrands. Indeed at either infinity expand the product of $(1-z/a)^{-1/2}$ and $(1-w/a)^{-1/2}$ and multiply by $a^2(1+1/a^2)^{3/2}$. The bracket in (37) tends to $1/2+(3z^2+2zw+3w^2)/8$. The force contributions at infinity are $(3z+w)/2,(z+3w)/2$. These expansions converge uniformly with all fixed derivatives for bounded arguments and $|a|$ sufficiently large. Thus weak convergence of the data gives locally uniform holomorphic convergence with derivatives in the product of the open half-planes. For this implication one uses a finite uniform net of the continuous integrands on each compact parameter set.

Put
```math
S=\int (1+a^2)^{3/2}(z-a)^{-3/2}(w-a)^{-3/2}d\lambda(a),\qquad
T=F_{1,w}=F_{2,z}=\kappa+S/2.
```
The integrand for $S$ has value 1 at infinity. Subtraction gives
```math
F_1-F_2=d_{zw}(S-\kappa)-2i\beta,\qquad
T=\tfrac32\kappa+i\beta/d_{zw}+(F_1-F_2)/(2d_{zw}).
\qquad\text{(1)}
```
Write $`L=\sqrt{d_{zw}}\,V`$ with the upper branch. Since the cross derivative of the square root is $1/(4d_{zw}^{3/2})$, the terms involving $F_1-F_2$ cancel and
```math
L_{zw}=\frac{\sqrt{d_{zw}}}{2}\left(\frac32\kappa+\frac{i\beta}{d_{zw}}\right)
+\frac{L}{4d_{zw}^2}.
\qquad\text{(40)}
```

**Local lemma.** Consider a sequence with finitely supported probabilities on the finite line, converging weakly on $\widehat{\mathbb R}$, and with converging coefficients. Fix distinct real $`a_*,b_*`$. Assume $`V_0(a_*+i0,b_*-i0)=0`$ and either of the following conditions.

* $\beta_0>0$ and $\lambda_0$ has density bounded above and below by positive constants in neighborhoods of both points.
* $\beta_0=0$, $\lambda_0$ is a unit atom at $p$ outside the closed segment between the points, possibly at infinity, and $F_{1,0}=F_{2,0}=0$ at the pair.

Let $R$ be sufficiently small and fixed. For each index take compact sets $E_z,E_w$ in the closed upper and lower half-disks of radius $R$ at these points. Depth means absolute imaginary part. Let $h>0$ tend to zero and put $H_0=h^{99/100}$. Assume the following conditions in each projection.

1. Each point is at least $h$ from every site. At a point of abscissa $x_1$ and depth $v_1$, the $\lambda$-mass of $[x_1-q,x_1+q]$ is at most $M q$ for $v_1\le q\le q_0$, for fixed $M,q_0>0$. Here and below interval tests use $q>0$. The density neighborhoods can be taken to contain the intervals of radius $4q_0$ about the centers, interpreting the limiting density as zero near the centers in the atom case.
2. In a nonempty projection $E$ write
```math
\ell(x_1)=\min_{\zeta\in E}(h+|\Im\zeta|+|x_1-\Re\zeta|).
```
Whenever $\ell(x_1)/10\le d\le10H_0$, there is a real $x'$ with
```math
|x'-x_1|\le d/10,\qquad |x'-a|\ge c_g h\quad\text{for every site }a .
\qquad\text{(69)}
```
Here $c_g>0$ is fixed. Smallness of $R$ may depend on $M,q_0$ and the limit. The gap constant may be fixed afterwards.

We describe the conclusion in $z$. Use $t=h+\Im z$ at $z\in E_z$ and $u=h-\Im w$ at $w\in E_w$. On a union of disks $B(z,c t)$ and on the open region
```math
\ell(x_1)/100<v<100H_0,\qquad z=x_1+iv,
\qquad\text{(68)}
```
there is a single function $\mathfrak d_z=e^{\psi_z}H_z$, where $H_z$ is holomorphic and
```math
|\psi_z|\le C,\qquad |\psi_z(\zeta)-\psi_z(\zeta')|\le C|\zeta-\zeta'|^{1/2}.
\qquad\text{(84)}
```
Subscripts on these three functions are names. On each disk $|\mathfrak d_z|\le C t^{-3/2}$ and for $w\in E_w$
```math
|\mathfrak d_z-L_{zz}|\le C t^{-1/2}|L_z|.
\qquad\text{(83)}
```
There are corresponding conclusions in $w$ with $u$ and $L_{ww},L_w$. Empty projections require no estimates. The construction will give additional extension estimates (50)–(53).

Fix a closed interval $J$ about $`a_*`$ in its density neighborhood with a positive margin around the window and separated from the other window. It can be fixed small before $R$ is chosen. For $z_0=x_1+id$ as in (69), put
```math
M_0=1+\int_J |z_0-a|^{-5/2}d\nu(a).
```
We will prove
```math
\sup_{B(z_0,d/3)} |H_z|\le C M_0,\qquad
\sup_{B(z_0,d/5)} |H_z|\ge c M_0 e^{-C d/h}.
\qquad\text{(87)}
```
At depth at most $4h$ in $E_z$ the corresponding upper and lower bounds on sufficiently small fixed multiples of $h$ are $CM_0$ and $c M_0$, with $M_0$ evaluated at that point.

For either holomorphic function $H$ use a constant parameter $v>0$ to form
```math
{\cal W}_v=(h^{20},H^2,vHH',v^2(H')^2,v^2HH'').
\qquad\text{(85)}
```
For a nonvanishing holomorphic vector $Q$ write
```math
{\cal E}(Q)=\frac{|Q'|^2|Q|^2-|\langle Q',Q\rangle|^2}{|Q|^4}.
```
In $z$ put $`d\mu_z={\cal E}({\cal W}_v)|_{v=h+\Im z}\,dA`$, substituting **after** differentiation, and in $w$ use $v=h-\Im w$. On unions $\mathcal D_z,\mathcal D_w$ of disks of sufficiently small fixed radii times $t,u$ centered on the projections,
```math
\mu_z(\mathcal D_z)+\mu_w(\mathcal D_w)\le C/h .
\qquad\text{(86)}
```
All assertions are for sufficiently late indices.

**Standard facts used below.** We use the following forms of the elementary analytic theorems, and give other theorem statements where they enter.

* The identity theorem makes a one-variable holomorphic function on a connected domain identically zero if its zeros have an accumulation point there. The maximum principle says that a holomorphic function attaining a local maximum of its modulus in a connected domain is constant there. A harmonic function on a bounded domain, continuous on the closure, is bounded above by its boundary maximum.
* The Cauchy integral formula on a positively oriented circle enclosing $p$ gives $f^{(m)}(p)=m!(2\pi i)^{-1}\int f(\zeta)(\zeta-p)^{-m-1}d\zeta$ for $f$ holomorphic on a neighborhood of the closed disk. In particular compact-uniform limits of holomorphic functions are holomorphic with convergence of all derivatives, by using smaller circles (in each variable on products).
* The implicit function theorem in the scalar form used here gives, near a zero of $F(z,w)$ with $F_w\ne0$, a unique local graph $w=f(z)$ containing all nearby zeros, with $f'=-F_z/F_w$. The graph is holomorphic for holomorphic $F$, and continuously differentiable for a real continuously differentiable equation in real variables.
* We use weak convergence of finite positive measures on compact metric spaces in the sense of convergence against continuous functions. The Portmanteau inequalities give $\limsup_j\mu_j(K)\le\mu(K)$ for closed $K$ and $\liminf_j\mu_j(U)\ge\mu(U)$ for open $U$. For the first, majorize the indicator by $`\max(0,1-m\,\mathrm{dist}(\cdot,K))`$ and send the integer $m$ to infinity after passing to the limit in $j$. The second follows by complements. This also gives convergence on restrictions to sets of zero limiting boundary mass by continuous upper and lower approximations.
* Hölder's inequality for nonnegative integrands is $`\int fg\le\|f\|_p\|g\|_q`$ for conjugate exponents $1/p+1/q=1$. We use Tonelli's theorem that either iterated integral of a nonnegative measurable function on a product of $\sigma$-finite measure spaces equals the product integral, and Fubini's theorem giving the same conclusion for absolutely integrable functions. The dominated convergence theorem permits passage to the limit in integrals under almost everywhere convergence and a common integrable absolute bound.

### 1.2. Uniform estimates and one extension operator

Adjoin the reference points $`a_*+2iR,b_*-2iR`$ to the respective sets for use as opposite arguments. In a given half-plane join two such arguments by moving first to depth equal to the larger depth plus the distance between them, going horizontally, then returning vertically. This path has length at most four times that distance. On vertical portions use intervals at the original abscissa. On horizontal portions an interval of radius at least the depth is contained in one of twice the radius at an endpoint. Reference points satisfy the required estimates at scales $\ge 2R$ by weak convergence. More generally for fixed $R$ all intervals with radii from $R$ to $q_0$ near either center obey a uniform upper bound $C q$ eventually. Otherwise take convergent centers and radii and use a slightly larger fixed closed interval and the limiting upper density. We can decrease the upper cutoff $q_0$ in the estimates by fixed factors.

On (68) an original projection lies at horizontal distance $\le100v$ and depth $\le100v$. Interval containment therefore gives the mass bound with a fixed larger constant at radii $\ge v$. The whole region lies within $2R$ of the center eventually. For disks of radius $c t$ at $E_z$, distances to every site are comparable to those at the center if $c$ is small, since the latter are at least $\max(h,\Im z)$. This remains true below the real line on a crossing disk. Continue the kernels from above on each disk. On any overlap the continuations coincide, since an overlap of disks centered in the closed upper half-plane contains an open part above the line whenever nonempty, and is convex. The same convention applies below for $w$. The square root of $d_{zw}$ is continued near the fixed nonzero difference. These rules apply also on products.

Here are the integral estimates used with this geometry. At depth $v>0$ with mass bound $C q$ for $q\ge v$, the integral of the inverse square root of distance over $|a-x_1|\le q$ is $O(\sqrt q)$ for $q\ge v$ in the local range. On the core of radius $v$ use $C v\cdot v^{-1/2}$, then sum $C(2^jv)^{1/2}$ over dyadic shells. For exponents $3/2,5/2$ the corresponding sums on the whole local interval are $O(v^{-1/2}),O(v^{-3/2})$. These estimates hold for $\nu$ there by bounded reweighting. On the projection disks use center distances with core radius $t$ or $u$ and the corresponding mass bounds. On paths starting on the axis take the limit, or sum shells down to zero for exponent $1/2$.

Consequently $V$ is as small as desired on these products, including a disk or (68) in one argument and good paths in the other, for $R$ sufficiently small and then late indices. Indeed remove neighborhoods of fixed radius $q\gg R$ about the two real centers. Their contributions are $O(\sqrt q)$ since only one inverse square root can be singular there. This also holds in the limit. Outside them use uniform continuity including infinity, with the indicated boundary branches, and weak convergence, using continuous cutoffs. First choose $q$ small, then $R$ small relative to it. The limiting value is zero by hypothesis. Thus for
```math
c_0=\frac{\sqrt{a_*-b_*+i0}}{2}
\left(\tfrac32\kappa_0+\frac{i\beta_0}{a_*-b_*}\right)\ne0
```
and any prescribed small $\epsilon_1>0$ we obtain
```math
|L_{zw}-c_0|\le\epsilon_1,\qquad
|L_z|+|L_{zzw}|\le C t^{-1/2},\qquad |L_{zz}|\le C t^{-3/2}.
\qquad\text{(50)}
```
Use $t=v$ in (68). The first estimate is (40), the pure derivatives follow by the shell bounds and the last mixed derivative by differentiating (40). In particular these estimates hold on small products of the projection disks. The estimates with variables reversed use $u$ instead.

We give the extension rule explicitly. For any of the two closed opposite sets $E^+$ including its reference point, fix once and for all a linear operator $\mathcal X_{E^+}$ extending functions from it to the plane. It preserves constants, uses convex combinations, and multiplies a Lipschitz bound by at most a numerical constant $C_X$. Indeed take maximal dyadic squares of side $d$ whose distance to $E^+$ is at least $10d$. They cover the complement, with disjoint interiors, and their distances are $\le C d$ by failure for the parent. On their $9/8$ dilates distance is still comparable to side length. Meeting dilates thus have comparable sides and bounded overlap by area. Use nonnegative smooth bumps equal to one on the squares and supported inside the dilates with derivatives bounded by $C/d$. Divide by their sum on the complement. Assign to each square a nearest point of $E^+$, fixing all ties, and use the weighted average of values there, retaining the given values on the set. At a point of the complement every active value differs from the value at a nearest point by at most $C d$ times the Lipschitz constant. This proves continuity and bounds the derivative by subtracting that one value before differentiating the weights. For two points at distance at least half the larger of their distances to $E^+$ compare through nearest points. Otherwise integrate the derivative along the joining segment. This proves the asserted global bound.

Use this rule with the fixed set $`E_w^+=E_w\cup\{b_*-2iR\}`$ for **all** first-variable domains, including the additional disks below. For the reverse construction use exactly the same rule with $`E_z^+=E_z\cup\{a_*+2iR\}`$. No choices depend on the free holomorphic variable, its disk, or the point at which a derivative is taken. Define
```math
A(z,w)=c_0 w+\mathcal X_{E_w^+}\big(L_z(z,\cdot)-c_0(\cdot)\big)(w).
```
This is holomorphic in $z$ for each $w$, with $A_z$ a convex combination of the values of $L_{zz}$, since the weights are independent of $z$. Integration of (50) along the paths and the extension bound show, for $4C_X\epsilon_1\le |c_0|/4$, that
```math
\begin{aligned}
|A(z,w)-A(z,w')-c_0(w-w')|&\le |c_0|\,|w-w'|/4,\\
|A_z(z,w)-A_z(z,w')|&\le Ct^{-1/2}|w-w'|.
\end{aligned}\qquad\text{(51)}
```
In particular $w\mapsto w-A(z,w)/c_0$ is a contraction on the complete plane. Its iterates converge by a geometric series to a unique fixed point $f(z)$. Put $\mathfrak d_z(z)=A_z(z,f(z))$. The same operator and uniqueness give literal agreement on overlaps. From (51)
```math
|f(z)-w|\le C |L_z(z,w)|\quad(w\in E_w^+),\qquad
\limsup_{\zeta\to z}\frac{|f(\zeta)-f(z)|}{|\zeta-z|}\le C|\mathfrak d_z(z)|.
\qquad\text{(52)}
```
For the second bound compare the two equations at $\zeta$ using $A(\zeta,f(z))$. This argument with locally uniform derivative bounds gives local Lipschitz continuity. The bound on $A_z$ from convexity and (50) and the second part of (51) now give (83) and the asserted size bound.

The function $\mathfrak d_z$ is locally Lipschitz by (51) and local Cauchy bounds on the holomorphic derivatives. At $z$ subtract the holomorphic function $A_z(\cdot,f(z))$ from $\mathfrak d_z$. By (51)–(52) the upper local slope of the difference is at most $C t^{-1/2}|\mathfrak d_z(z)|$. By Rademacher's theorem a locally Lipschitz function is differentiable almost everywhere, with weak first derivatives given by those derivatives (the latter assertion also follows by integration on coordinate lines). Hence
```math
|\bar\partial\mathfrak d_z|\le C t^{-1/2}|\mathfrak d_z|\quad\text{a.e.},\qquad
\bar\partial=(\partial_{x_1}+i\partial_v)/2 .
\qquad\text{(53)}
```

On the entire union of the disks and (68), extend $g=\bar\partial\mathfrak d_z/\mathfrak d_z$ by zero on zeros and outside. It is bounded for each fixed index and $|g|\le C(h+|v|)^{-1/2}$, since $v\ge h/100$ in (68). Take
```math
\psi_z(\zeta)=\frac1\pi\int\frac{g(\xi)}{\zeta-\xi}\,dA(\xi).
```
The mass of $|v|^{-1/2}dA$ in any radius-$`s`$ disk is $O(s^{3/2})$ by vertical integration. Dyadic shells with kernel $O(1/s)$ give a uniform bound on the bounded domain. At points distance $b$ apart sum the same estimate to radius $2b$ about each, and farther out sum $O(b/s^2)$ times the shell masses. This gives $O(\sqrt b)$. The Cauchy kernel identity $\bar\partial(1/(\pi\zeta))=\delta_0$ follows by integration by parts off a radius-$`\epsilon`$ disk, whose inner boundary gives the circular mean of the test function as $\epsilon\downarrow0$. Thus $\bar\partial\psi_z=g$ weakly and $H_z=e^{-\psi_z}\mathfrak d_z$ is holomorphic. In detail mollify $\psi_z$ locally, use the weak product rule with the locally Lipschitz function and pass to the limit by local uniform convergence and $L^1_{\rm loc}$ convergence of the mollified $g$. Equation (53) includes the zero set, so the resulting continuous product has zero weak $\bar\partial$. Its local mollifications are holomorphic and converge locally uniformly. This proves (84). On an extra disk of radius $D$ with bound $|g|\le K$ the same construction restricted to that disk gives correction of size $\le C DK$, by integrating $1/|\zeta|$.

### 1.3. Descent to a gap and proof of (87)

We use Hadamard's three-circles theorem in the following form. For a holomorphic function in a disk with concentric maximum moduli $M(r)$ and $`0<r_1<r_2<r_3`$,
```math
M(r_2)\le M(r_1)^\theta M(r_3)^{1-\theta},\qquad
\theta=\log(r_3/r_2)/\log(r_3/r_1).
```
This follows by comparing the subharmonic log modulus on the annulus with the harmonic interpolant affine in log radius. Open outer radii with a finite supremum are allowed by a limit.

Take $z_0,d,x'$ as in (69). The radius-$d/3$ disk about $z_0$ lies in (68), since $\ell$ is 1-Lipschitz. On this disk distances to sites are comparable to their values at $z_0$. Define
```math
K(z)=\int_J(z-a)^{-5/2}d\nu(a),\qquad M'=\int_J |x'-a|^{-5/2}d\nu(a).
```
For $w\in E_w^+$ the leading part of $L_{zz}$ from $J$ is the integral of
```math
\frac{3\sqrt{z-w}}{4\sqrt{w-a}}\,(z-a)^{-5/2}.
```
The ratio of square roots at $z=a$ with the prescribed branches is $i$, in either real ordering. It is $i+O(|z-a|)$ by separation. Indeed the input $w-a$ is below the real line and negation adds $\pi$ to its argument. The product rule
```math
L_{zz}=\tfrac12\sqrt{d_{zw}}\,F_{1,z}
+F_1/(2\sqrt{d_{zw}})-V/(4d_{zw}^{3/2})
```
leaves only powers at worst $-3/2$ in $J$ after this replacement. Their integrals are $O(M_0^{3/5})$ by Hölder and bounded $\nu(J)$. Outside $J$ the first argument is separated from the sites and only an inverse square root in $w$ occurs, bounded in integral by the shell estimates, with compensated tails bounded at infinity. Convexity of the extension derivative therefore gives
```math
\mathfrak d_z(z)=3iK(z)/4+O(M_0^{3/5}),\qquad
|\mathfrak d_z(z)|\le C M_0 .
\qquad\text{(70)}
```
This proves the upper part of (87).

Choose $\epsilon_0>0$ small compared to $c_g$ and $1/100$. Put
```math
z_c=x'+id,\quad z'=x'+i\epsilon_0 h,\qquad
D'=B(z_c,d-\epsilon_0 h/2).
```
Here $d\ge h/10$. We justify the new construction throughout $D'$, which can go below (68). The $\nu$-mass in $|a-x_1|\le10d$ is $O(d)$ by interval containment from the point realizing $\ell$. The same bound $O(q)$ holds for larger local radii $q$. On $D'$ the near mass contributes at most $C d/\sqrt h=o(1)$ to the singular potential, because $\Im z\ge\epsilon_0 h/2$ and $d\le10h^{99/100}$. Beyond $10d$ distances are comparable to $|a-x_1|$, so the shell proof for $V$ still works, uniformly on the same opposite paths. Thus (40) gives the same mixed tolerance as in (50), allowing slack in the original choice. The near and outer bounds with exponent $3/2$ and the derivative of (40) give
```math
|L_z|+|L_{zzw}|\le C(d h^{-3/2}+d^{-1/2})\le C h^{-51/100}.
```
Define $A$ on $D'$ by the very same formula and the same fixed weights on $E_w^+$. The first part of (51) is unchanged, and the second holds with $C h^{-51/100}$. Hence its unique zero and the derivative there give an extension of $\mathfrak d_z$ to $D'$ which coincides with the previous one on the entire overlap. The proof of (53) gives coefficient $C h^{-51/100}$ here. Use a new Cauchy convolution restricted to $D'$. Its correction $\widetilde\psi$ satisfies
```math
\|\widetilde\psi\|_\infty\le C d h^{-51/100}=o(1).
```
The resulting holomorphic $\widetilde H=e^{-\widetilde\psi}\mathfrak d_z$ satisfies $\widetilde H=e^{\psi_z-\widetilde\psi}H_z$ on the overlap, even at zeros. The ratio of moduli away from zeros is bounded above and below by fixed positive numbers.

We claim
```math
|\widetilde H(z')|\ge c(1+M'),\qquad
\sup_{D'}\left|\widetilde H(z)\left(\frac h{z-x'+ih}\right)^3\right|\le C(1+M').
\qquad\text{(2)}
```
For the upper bound use
```math
\frac{|x'-a|}{|z-a|}\le 1+\frac{2|z-x'|}{\epsilon_0 h},\qquad
|z-x'+ih|\ge (|z-x'|+h)/\sqrt2.
```
The weight absorbs growth of degree $5/2$. The product rule above bounds all the terms by a constant times $1+\int_J|z-a|^{-5/2}d\nu$, uniformly for each opposite argument and hence for their convex combinations.

For the lower bound, every term of $iK(z')$ has argument close to 0 or $\pi/2$, within $5\epsilon_0/(2c_g)$, and magnitude comparable to its contribution to $M'$. This uses $(x'-a+i0)^{-5/2}=-i|x'-a|^{-5/2}$ when $a>x'$. Projection on $(1+i)/\sqrt2$ gives at least $c M'$. At $z'$ the remainder estimate in (70) is $C(1+M')^{3/5}$ by precisely the same Hölder calculation with $|z'-a|\ge|x'-a|$. Thus (2) holds for all $M'$ above a fixed threshold.

When $\beta_0>0$, $M'\to\infty$ uniformly in these choices. Otherwise pass to $x'\to x_\infty$ inside $J$. On a fixed annulus $`q<|a-x_\infty|<2q`$ in $J$ the limiting mass is $\ge c q$ and the integrand is eventually $\ge c q^{-5/2}$. Weak convergence on that open annulus and then $q\downarrow0$ contradict boundedness.

In the atom case consider any sequence with bounded $M'$. Now $\nu(J)\to0$, and the error from $J$ after subtracting the leading integral tends to zero. For example the $-3/2$ power costs at most $(M')^{3/5}\nu(J)^{2/5}$. The remaining background, including the polynomial terms of (37), differs by $o(1)$ from the corresponding limiting single-atom $L_{zz,0}(z',w)$ uniformly in $w\in E_w^+$. To see uniformity, near the opposite center only the $-1/2$ power occurs. For a radius $q$ about $\Re w$ the integral there is $\le C\sqrt q$ if the depth is $\le q$ by shells, and $o(1)/\sqrt q$ otherwise for fixed small $q$ by absence of limiting mass throughout that window. Off this singularity and off $J$ use compactification and weak convergence, with cutoffs or by taking a convergent subsequence of the arguments. The endpoints of $J$ have zero limiting mass. This proves the assertion by sending $q$ to zero.

At the matched real pair the limiting background equals
```math
\tfrac12\sqrt{a_*-b_*+i0}\, F_{1,z,0}(a_*,b_*).
```
Indeed $V_0=F_{1,0}=0$ there. The derivative is $3/2$ for the atom at infinity. For a finite atom it is
```math
\tfrac32(1+p^2)^{3/2}(a_*-p+i0)^{-5/2}(b_*-p-i0)^{-1/2},
```
strictly positive real since both differences have the same sign. The background thus has strictly positive projection on $(1+i)/\sqrt2$. Choose $R$ so its smooth variation is less than a tenth of its modulus, including the reference coordinate. The projection lower bound now holds after adding the leading term and taking any convex combination. This gives (2) also for bounded $M'$ by subsequence contradiction. In the opposite projection apply conjugation and interchange of $z,w$. The transformed $L$ equals $i\overline L$ at $(\bar w,\bar z)$ in the sense $L(\bar w,\bar z)=i\overline{L(z,w)}$, so the same estimates apply after a constant rotation. The argument used only convexity of the weights for the relevant operator.

Apply three circles at $z_c$ to the weighted function of (2) with radii $d/12,d-\epsilon_0 h,d-\epsilon_0 h/2$. Its middle maximum is at least $c(1+M')$ by $z'$, where the weight is $(1+\epsilon_0)^{-3}$ in modulus. The coefficient of the inner logarithm is at least $c h/d$ since the numerator is $\ge\epsilon_0 h/(2d)$ and the denominator at most $\log 12$. Hence the inner supremum is at least $c(1+M')\exp(-Cd/h)$. The weight is at most one, the inner disk lies in $B(z_0,d/5)$ since $`1/10+1/12<1/5`$, and $1+M'\ge cM_0$ by $|x'-a|\le 2|z_0-a|$. The overlap comparison proves (87).

**Bottom disks.** Let $z_b=x_1+iv_b\in E_z$ with $0\le v_b\le4h$, and denote by $M_b$ the same integral plus one at $z_b$. At $z_t=x_1+5ih$ we have $\ell(x_1)\le5h$ and (87) applies. The two sizes are comparable since all site distances at $z_b$ are $\ge h$ and increase by at most $5h$ on the vertical segment to $z_t$. On the open $c_b h$-neighborhood of this segment, for a small fixed $c_b>0$, and on $B(z_t,5h/3)$ all distances are still comparable to the bottom distances. For the top disk use distances $\ge5h$ at its center. The interval bounds at scales $\ge h$ follow from the bottom point by enlarging radii by a fixed factor. Hence (50) holds with $t=h$ up to constants on this union, using the branches continued from above, and $|L_{zz}|\le C M_b$ on the opposite set by the proof of (70). Construct the same extended derivative on the union and a fresh holomorphic factor $H_b$ by restricting the convolution there. Its correction is $O(\sqrt h)$ since the union has diameter $O(h)$ and (53) has coefficient $C h^{-1/2}$. Thus $|H_b|\le C M_b$ throughout and it is comparable in modulus with $H_z$ wherever both are defined. By (87) its supremum on $B(z_t,h)$ is at least $c M_b$.

For any fixed small $a>0$ with $`4a<c_b`$, suppose the supremum on $B(z_b,ah)$ divided by $M_b$ tended to zero. Three circles with radii $ah,2ah,4ah$ propagates this to radius $2ah$, hence to radius $ah$ at a center moved at most $ah$ along the segment. At most $1+5/a$ such steps reach $z_t$, and three circles there with radii $ah,h,3h/2$ contradicts the last lower bound. This gives a uniform positive lower bound on every such fixed smaller disk, transferring back to $H_z$ inside its original domain. The upper bound there was proved on the union. This includes bottom points on real gaps.

### 1.4. Integrating the projective energy

Direct differentiation gives
```math
\tfrac12\Delta\log|Q|={\cal E}(Q)=\min_{\lambda'\in\mathbb C}
|Q'-\lambda' Q|^2/|Q|^2 .
```
Indeed $\Delta=4\partial\bar\partial$ and the derivative of $|Q|^2$ in the holomorphic variable is $\langle Q',Q\rangle$ with the first slot linear. The minimum expression shows that a constant invertible diagonal change with entries of modulus between $c$ and $C$ changes energy by factors between $(c/C)^2$ and $(C/c)^2$.

We need a logarithmic derivative bound. On the unit disk suppose a holomorphic scalar function $g$ is bounded by one and $|g(p)|\ge e^{-A}$ at $|p|\le4/5$, $A\ge1$. Then
```math
\int_{|\zeta|\le1/4}|g'/g|\,dA\le C A .
```
For a zero $q$ divide by $(\zeta-q)/(1-\bar q\zeta)$, with repetition for multiplicity. Any finite such division preserves the bound one by the maximum principle on circles tending to the boundary. For $|q|\le9/10$ the modulus of this factor at $p$ is uniformly below one by
```math
1-\left|\frac{p-q}{1-\bar q p}\right|^2
=\frac{(1-|p|^2)(1-|q|^2)}{|1-\bar q p|^2}.
```
Thus at most $C A$ zeros are removed in that radius. Each logarithmic derivative contributes a bounded integral, by the integrable simple pole and the bounded second term $\bar q/(1-\bar q\zeta)$. For the quotient the negative log modulus is nonnegative harmonic in radius $9/10$ and at most $A$ at $p$. The Poisson formula on the disk says that the integral of continuous boundary data with kernel $(R^2-|\zeta|^2)/|R e^{i\theta}-\zeta|^2$ against $d\theta/(2\pi)$ is harmonic in the radius-$`R`$ disk and extends continuously with those boundary values. By the maximum principle it represents every harmonic function continuous on that closed disk. It gives Harnack's inequalities
```math
\frac{R-|\zeta|}{R+|\zeta|}\,u(0)\le u(\zeta)\le
\frac{R+|\zeta|}{R-|\zeta|}\,u(0)
```
for $u\ge0$ harmonic there, also for open disks by a limit. These bounds and differentiating the Poisson kernel on interior disks give a gradient bound $C A$ on radius $1/4$. This gradient has modulus equal to the absolute logarithmic derivative of the quotient, proving the estimate.

For a holomorphic vector of dimension five, norm $\le M_1$ and norm $\ge M_1 e^{-A}$ at the same $p$, the bound holds with $|Q'|/|Q|$ in the integrand. Project $Q/M_1$ onto a uniform complex unit vector $e$. At $p$ the extra log loss has bounded expectation. Indeed normalize five independent complex Gaussians with density $\pi^{-1}e^{-|z|^2}$. By rotation invariance the squared coordinate has law $X_1/\sum X_i$ for independent mean-one exponentials. Its tail at $`0<s<1`$ equals $(1-s)^4$ by conditioning on the other four, so its log is integrable. Apply the scalar estimate almost surely. At each point with $Q\ne0$, the projected denominator before normalization is at most $|Q|$, and $\mathbb E|\langle Q',e\rangle|=c|Q'|$ by rotation invariance. Integration in either order for the nonnegative integrands proves the vector assertion.

At $z_0,d$ of (87) take $Q=\mathcal W_d$. Cauchy's estimate $|H^{(j)}(\zeta)|\le j! \sup_{B(\zeta,\rho)}|H|/\rho^j$ gives $|Q|\le C M_0^2$ on radius $d/4$. Its $H^2$ component supplies a lower bound $cM_0^2\exp(-Cd/h)$ somewhere in radius $d/5$ by (87). Rescale radius $d/4$ to one. The bound just proved gives
```math
\int_{B(z_0,d/50)} |Q'|/|Q|\,dA\le C d(1+d/h).
\qquad\text{(88)}
```
At depth $\le4h$ take $Q=\mathcal W_h$ on a sufficiently small fixed disk times $h$, using the bottom estimates on a larger disk for Cauchy and a smaller one for the lower bound. This gives $C h$ on a fixed smaller disk. At a projection point of depth $>H_0$ use $Q=\mathcal W_t$. By (50), (84) and Cauchy on nested projection disks its norm is bounded by $C t^{-3}$, and it is everywhere at least $h^{20}$. This gives $C t\log(1/h)$ on a small fixed disk times $t$.

In (68) write $z=x_1+iy_1$ and put $P(z)=\log|\mathcal W_{h+y_1}(z)|$. Here the parameter varies. To check the mixed derivative let $\Phi(z,\rho)=\log|\mathcal W_{e^\rho}(z)|$ and $N=\mathrm{diag}(0,0,1,2,2)$. For the constant-parameter vector $Q$ we have
```math
\Phi_\rho=\langle NQ,Q\rangle/|Q|^2=:m,\quad
0\le m\le2,\qquad
\Phi_{\rho\rho}=2\|(N-mI)Q\|^2/|Q|^2\ge0 .
```
For either real spatial direction $j$ at fixed $\rho$,
```math
\partial_j m=2\Re\langle \partial_j Q,(N-mI)Q\rangle/|Q|^2 .
```
The second slot is orthogonal to $Q$ and has norm $\le2|Q|$. As $\partial_j Q$ is $Q'$ or $iQ'$, $|\nabla_z m|\le C\sqrt{\mathcal E(Q)}$. Substituting $\rho=\log(h+y_1)$, $v=h+y_1$, and denoting the substituted energy by $E_1$, we get
```math
\begin{aligned}
\Delta P&=2E_1+2\nabla_z m\cdot\nabla\rho+
\Phi_{\rho\rho}|\nabla\rho|^2+m\Delta\rho\\
&\ge 2E_1-2C\sqrt{E_1}/v-2/v^2\\
&\ge E_1-(C^2+2)/v^2 ,
\end{aligned}\qquad\text{(89)}
```
using $(\sqrt{E_1}-C/v)^2\ge0$. On the disk in (88), $v\asymp d$ so comparison of the diagonal factors at fixed parameters gives $|\nabla P|\le C(|Q'|/|Q|+1/d)$ with $Q=\mathcal W_d$.

Use the product of two Lipschitz cutoffs, one rising linearly from zero to one as $y_1/\ell(x_1)$ runs from $1/8$ to $1/4$, the other falling linearly from one to zero as $y_1/H_0$ runs from 2 to 4, constant outside their transitions. This product $\theta$ is compactly supported in (68). Its gradient is $\le C/y_1$ and supported in the two transition regions where $\ell/10\le y_1\le10H_0$. Integrate (89) against $\theta$. The error integrates to $O(1/h)$ over a bounded horizontal range by $\int_0^\infty(h+y_1)^{-2}dy_1=1/h$. Integration by parts, justified also by smoothing $\theta$, leaves a bound by $\int|\nabla\theta||\nabla P|$.

Cover each transition region by disks of radius $d/50$ at heights $d$ in it, selecting disjoint disks of radii $d/250$ first. Here and below one may select in decreasing dyadic size classes, taking a maximal disjoint collection among those missing previously selected disks. Any omitted disk meets one of at least half its radius and is covered by its fivefold enlargement. In the upper region the disjoint disks all have radii comparable to $H_0$, so their summed radii are bounded by area in a strip of thickness $O(H_0)$. In the lower region every disjoint disk projecting horizontally over $x_1$ has $d\asymp\ell(x_1)$ by the Lipschitz property. All such disks lie in a rectangle of sides $C\ell(x_1)$, so their number is bounded by area. Integrating horizontal multiplicity gives $\sum d\le C$ there too. Each enlarged disk costs $C(1+d/h)$ by (88) and the gradient bound. As $d\ge h/10$, this sums to $O(1/h)$. Thus we have the energy estimate where $\ell/4\le y_1\le2H_0$. For any original point of depth $4h$ through $H_0$, $\ell(\Re z)\le h+\Im z$ and the Lipschitz bound puts a sufficiently small fixed projection disk in this region.

For the bottom and upper projection disks, integrate the fixed-parameter equality $2\mathcal E(Q)=\Delta\log|Q|$ against a smooth cutoff equal to one on an inner disk and supported in the disk of the logarithmic derivative bound. Its gradient is bounded by $C/h$ or $C/t$, respectively. By integration by parts the costs are $C$ and $C\log(1/h)$ per disk. Diagonal comparison transfers these bounds to the variable-parameter densities, since $h+y_1$ is comparable to $h$ or $t$ throughout. To count the disks, partition the bottom strip into squares of side $c' h$ and each strip $2^j H_0\le y_1\le2^{j+1} H_0$ into squares of side $c'2^j H_0$ for $j\ge0$, stopping at the window height. Recenter at one occurring point per occupied cell. Choose $c'$ and the target enlargement in (86) sufficiently small that the inner disks cover the corresponding unions, including all target disks centered in the cell. There are boundedly many rows in each strip and $O(1/h)$ or $O(1/(2^j H_0))$ columns. Summing gives cost
```math
O(1/h+\log(1/h)/H_0)=O(1/h)
```
because $h^{1/100}\log(1/h)$ is bounded. Reflection gives the identical integral argument in $w$. This proves the local lemma.

## 2. Real-variable reductions and the number of occupied squares

Rigid motions and adding a constant to the potential allow us to take sites $(a_i,0)$, center $(0,-b)$ with $b\ge0$, and potential
```math
\tfrac12(x^2+y^2)+by+\sum_i m_i((x-a_i)^2+y^2)^{-1/2}.
```
Denote its gradient by $(P,Q)$. We will bound arbitrary finite selections of distinct equilibria uniformly. This suffices also to exclude infinitely many equilibria.

### 2.1. The lift, the axis and the low strip

Use coordinates $(x,s)$ with $s=x^2+y^2$. The lifted part independent of $b$ is
```math
s/2+\sum_i m_i(s-2a_i x+a_i^2)^{-1/2}.
```
On the convex domain $s>x^2$ its Hessian on a vector $(h_1,k_1)$ is
```math
\tfrac34\sum_i m_i(s-2a_i x+a_i^2)^{-5/2}(k_1-2a_i h_1)^2.
```
It is positive definite because two $a_i$ differ. The change of coordinates has determinant $2y$ off the axis. For $b=0$ the lift has at most one stationary point by strict increase of the directional derivative on every segment, giving at most two off-axis zeros. On the axis
```math
P(x,0)=x-\sum_i m_i(x-a_i)/|x-a_i|^3,\qquad P_x=1+2\sum_i m_i/|x-a_i|^3.
```
There is exactly one zero in each of the $n+1$ gaps, since the function increases from $-\infty$ to $+\infty$ there, including the exterior gaps. Thus $b=0$ is settled.

For $b>0$ there is no zero on the line since $Q=b$ there. Below it add $-b\sqrt{s-x^2}$ to the lift, a convex term since the positive square root is increasing concave and $s-x^2$ is concave. There is at most one lower zero. A minimum exists on the closed lower half-plane by coercivity and divergence at the sites, and $Q=b>0$ forces it into the interior. Hence there is exactly one.

For $y>0$ put $u=y^2$, $d_i=x-a_i$, $r_i^2=d_i^2+u$, $w_i=m_i/r_i^3$ and
```math
S=\sum_i w_i,\quad A=\sum_i w_i/r_i^2,\quad B_1=\sum_i w_i d_i/r_i^2,\qquad
D=A(S-uA)-B_1^2=\sum_{i<j}\frac{m_i m_j(a_i-a_j)^2}{r_i^5 r_j^5}.
```
The last identity follows by pairing the two orders in the double sum. We have
```math
P=x-\sum_i w_i d_i,\quad Q=b+y(1-S),\quad
C_x:=P_x=1+2S-3uA,\quad P_u=3B_1/2 .
```
In this section $C_x$ denotes the value of $P_x$. On any branch $P(\xi(u),u)=0$ with $C_x>0$, differentiation using $S_x=-3B_1$, $S_u=-3A/2$ gives
```math
\xi'=-3B_1/(2C_x),\qquad
S'=\frac{3}{2C_x}((S-1)A-3D).
\qquad\text{(5)}
```
Consequently for $H=y(S-1)$ on the branch,
```math
\frac{dH}{dy}=\frac{1+2S}{y C_x}\left(H-\frac{9y^3D}{1+2S}\right).
\qquad\text{(6)}
```

Consider the low strip
```math
0<10y\le d_0,\qquad d_0=\min_i |x-a_i|.
\qquad\text{(7)}
```
Then $C_x\ge1+S$ since $uA\le S/100$, $|\xi'|\le3/(2d_0)$ and $|d\xi/dy|\le3/10$. Descending in $y$ increases $d_0-10y$ strictly by the Lipschitz property of distance. Thus the branch continues to height zero in the gap. Indeed speed is bounded and any lower endpoint after a positive descent stays away from the sites with $C_x>0$, so the implicit function extends there. All such branches per gap agree on their common height ranges by uniqueness starting at the one axis root of $P$. They constitute one graph over an interval. In the variable $u$,
```math
|(\log r_i)'|=\frac{|1+2d_i\xi'|}{2r_i^2}\le 2/d_0^2 .
```
The logarithmic derivative of a positive sum is a weighted average. Hence $|(\log D)'|\le20/d_0^2$, $|(\log(1+2S))'|\le6/d_0^2$ and
```math
(\log(9y^3D/(1+2S)))'\ge 3/(2u)-26/d_0^2>0 .
```
At every zero of the difference in parentheses in (6) its derivative in $y$ is strictly negative. This allows only one zero, since two downward crossings would require another zero without a downward crossing between them. Rolle's theorem gives at most two solutions of $H=b$ per gap. Discard all these low roots.

### 2.2. A uniform bound on the number of occupied height cells

For each dyadic $r=2^j$ use squares of side $\rho r$, cut to the strip $`r\le y<2r`$, with a fixed $`0<\rho<1`$, using half-open conventions. We prove that only $O_\rho(n)$ squares contain remaining roots. For each such root the nearest-site distance $d(X)$ satisfies $`y\le d(X)\le\sqrt{101}\,y`$.

Use a second dyadic scale $`l\le d(X)<2l`$. Fix a large $K>4$. Call a nearest site active if it has another site at distance in $[l/K,Kl]$. A maximal $l$-separated subset of active sites covers the associated roots by balls of radius $3l$. To count these centers, join consecutive sites on the line. From each selected center move toward a witnessing site along this chain until first reaching length $\ge l/K$. Every traversed edge of length $e$ satisfies $e\le Kl$ and has an endpoint within $l/K$ of the center. Charge it $\min(e/l,1)$. This totals at least $1/K$ per center and an edge is charged at most twice at each scale by separation. For each edge the sum over dyadic $l\ge e/K$ is $O(1+\log K)$ by a geometric series after $l>e$. Thus the number of balls is $O_K(n)$.

For an inactive nearest site take the cluster of sites within $l/K$ of it. Its diameter $d_c\le2l/K$ is strictly less than its separation from the complement, at least $(K-1)l$. Two such clusters meeting without inclusion would each have diameter at least the other's separation. They therefore form a nested or disjoint family of at most $2n-1$ sets, since after adding all singletons and the whole set each nonsingleton in the inclusion tree has at least two children.

Fix a cluster, take any one of its sites $p$ as origin, and now write $X=(x,y)$ relative to $p$, $s=|X|$, $R_c$ the nearest exterior distance from $p$ (infinite if there is no exterior site), $M_c$ the cluster mass. Assigned roots satisfy
```math
l(1-1/K)\le s\le(2+1/K)l,\quad d_c/s\le3/K,\quad
s/R_c\le4/K,\quad y\ge s/(3\sqrt{101}).
```
Write $v$ for the force at $p$ omitting the cluster, $S_e$ for the exterior inverse-cube sum there, $B_e=\mathrm{diag}(1+2S_e,1-S_e)$ and $T_e=2+S_e$. Then
```math
F(p+X)=v+B_e X-M_c X/s^3+
O\left(T_e s(s/R_c+g d_c/s)\right),\quad
g=M_c/(T_e s^3),\quad f=|v|/(T_e s).
\qquad\text{(3)}
```
Here $F$ is the physical force. The first and second derivatives of $X/|X|^3$ have norms at most $C/|X|^3,C/|X|^4$ by homogeneity and smoothness on the unit circle. Taylor remainders for the exterior sum thus cost $C S_e s^2/R_c$, and moving inner sites to $p$ costs $CM_c d_c/s^3$. This proves (3) and also gives the corresponding exterior first derivative error $C S_e s/R_c$.

At a zero with $g\ge10$, $g/2\le f\le2g$ for all sufficiently large $K$, since $|B_e|\le2T_e$. Thus $s\asymp\sqrt{M_c/|v|}$ and $v\ne0$. When $`g<10`$ we have $f\le14$. In this range if $\max(f,g)\ge\epsilon$ then $s$ lies within factors depending only on $\epsilon$ of $|v|/T_e$ or $(M_c/T_e)^{1/3}$. These ranges cost only $O_\epsilon(1)$ dyadic scales per cluster.

Suppose there were no uniform bound on occupied scales per cluster for all sufficiently large $K$. Choose $K\to\infty$ with unbounded numbers of occupied scales. By the preceding bounds, taking $\epsilon\downarrow0$ sufficiently slowly, we can select six assigned roots on successive chosen scales whose ratios tend to infinity, with $f,g\to0$ at all six. Indeed after removing the bounded exceptional counts at each fixed tolerance we may require arbitrarily many remaining dyadic levels and choose six with arbitrarily large gaps. Divide (3) by $T_e s$. Its horizontal entry forces $x/s\to0$ since $(1+2S_e)/T_e\ge1/2$. Its vertical entry forces $(1-S_e)/T_e\to0$ since $y/s$ is bounded below. Thus $S_e\to1$, $T_e\to3$, $y/s\to1$. Write the heights in order as $`y_1<\cdots<y_6`$. Throughout $[y_1,y_6]$,
```math
d_c/y+y/R_c+|v|/y+M_c/y^3=o(1)
```
by using the two extreme heights. For $|x|\le y/2$ the same derivative estimates give $P=(1+2S_e)x+o(y)$ and $P_x=1+2S_e+o(1)$, bounding the inner field and derivative by $CM_c/y^2,CM_c/y^3$. Therefore one smooth branch $P=0$ in this strip contains all six zeros and has $x=o(y)$ uniformly.

On that branch $S=1+o(1)$ and
```math
D=(1+o(1))(D_e+M_c/y^5),
\qquad\text{(4)}
```
where $D_e$ is the exterior pair sum at $p$. All exterior distances are uniformly asymptotic to those at $p$. Inner distances are asymptotic to $y$. Cross-pair separations are asymptotic to the exterior distances at $p$, giving $(1+o(1))M_c S_e/y^5$ in total. Inner pairs cost $O(M_c^2d_c^2/y^{10})=o(M_c/y^5)$. These positive-term comparisons prove (4) also if $D_e=0$.

Set $g_1=H-b$ in (6). Then $g_1'-(1+2S)g_1/(yC_x)=(b(1+2S)-9y^3D)/(yC_x)$ in $y$. Multiply by the exponential of minus an antiderivative of $(1+2S)/(yC_x)$ and apply Rolle between $y_1,y_2$, between $y_3,y_4$ and between $y_5,y_6$. At three intermediate heights of diverging successive ratios, $b(1+2S)=9y^3D$. By (4) at each height either $D_e y^3$ or $M_c/y^2$ lies between fixed positive multiples of $b$. Each alternative can occur at most once. This contradiction proves the uniform scale bound.

Fix such a $K$. Each occupied cluster scale costs one ball of radius $3l$ about $p$. Together with the active balls we have $O(n)$ balls, each for roots in a specified nearest-distance shell. Each such shell meets only boundedly many relevant height levels $r\asymp l$ and its ball meets $O_\rho(1)$ squares at those levels. This proves the claimed square count.

## 3. Normalization and which limiting graphs require further counting

### 3.1. Exact identities

At a marked upper equilibrium $`(x_*,Y)`$ rescale lengths by $Y$ about $`(x_*,0)`$ and write $a_i$ for the new site coordinates. Divide the physical force by $`YS_*`$, where $`S_*=1+b/Y`$ is the physical inverse-cube sum at the mark. Take
```math
\kappa=1/S_*,\quad \beta=1-\kappa,\quad
\lambda_i=\frac{m_i}{Y^3 S_*(1+a_i^2)^{3/2}},\quad
\lambda=\sum_i\lambda_i\delta_{a_i}.
```
This is a probability. The force in the new coordinates is
```math
\begin{split}
P&=\kappa x+\int[(a-x)K_a-a]\,d\lambda(a),\\
Q&=\kappa y+\beta-yS,\qquad
K_a=\left(\frac{1+a^2}{(x-a)^2+y^2}\right)^{3/2},\quad S=\int K_a\,d\lambda(a).
\end{split}\qquad\text{(8)}
```
The horizontal constant uses $P(0,1)=0$. With $z=x+iy,w=x-iy$ these are the equations $F_1=P-iQ,F_2=P+iQ$ of §1. At physical points $w=\bar z$ the branch product gives exactly the positive real distances. The limiting parameters lie in the compact metrizable product of $[0,1]$ and probabilities on $\widehat{\mathbb R}$ in the weak topology. We use the weak compactness theorem for probabilities on a compact metric space, namely that this space is compact metrizable for convergence on every continuous test function. The metric on the line can be taken as
```math
d_*(a,c)=\frac{|a-c|}{\sqrt{1+a^2}\sqrt{1+c^2}},\qquad
d_*(a,\infty)=1/\sqrt{1+a^2}.
```
It is half the Euclidean chord distance under stereographic projection to the unit circle.

In normalized variables define
```math
L_a=(1+a^2)^{5/2}(z-a)^{-5/2}(w-a)^{-5/2},\quad L_\infty=1,
```
where $L_a$ here denotes a kernel distinct from $L$ in (40). Put
```math
D=\tfrac12\iint d_*(a,c)^2 L_a L_c\,d\lambda(a)d\lambda(c),
\qquad D_* = D(i,-i)=\tfrac12\iint d_*(a,c)^2\,d\lambda(a)d\lambda(c).
\qquad\text{(11)}
```
For finite arrays, cancelling the factors $1+a^2$ gives exactly the pair sum of §2 with masses $`\nu_i=m_i/(Y^3 S_*)`$. In the physical Hessian the scalar part is $(\kappa-S)I$ and the remaining part is three times the sum of the orthogonal projections onto the site directions with weights $\lambda_i K_{a_i}$. This sum has trace $S$ and determinant $y^2D$, since each pair contributes the product of its weights times the square of the sine between the directions, $y^2(a_i-a_j)^2/(r_i^2r_j^2)$. Hence
```math
T^2-F_{1,z}F_{2,w}=(\kappa-S)(\kappa+2S)+9y^2D.
\qquad\text{(9)}
```
Indeed the left side is the real Hessian determinant complexified, as the changes $(x,y)\mapsto(z,w)$ and $(P,Q)\mapsto(F_1,F_2)$ have determinants $-2i$ and $2i$. The formula continues to the product of half-planes by the identity theorem, first in each of $x,y$ about a real open patch and then on the connected domain. It passes to weak limits by the continuous kernels on compacta (continuous functions of two compact variables are uniformly approximable by finite sums of products, for instance by partitions of unity). All these identities continue also on local disks across real gaps.

### 3.2. Reduction by compactness

Call an open set of normalized data controlled if the number of upper roots marked by data in that set is $\le C n$ for every finite selection, with $C$ depending on the set. We prove that outside the following closed set every datum has a controlled neighborhood. Use
```math
Z=(z-i)/(z+i),\qquad W=(w+i)/(w-i).
```
These coordinates identify the two half-planes with unit disks and $w=\bar z$ with $W=\bar Z$. The exceptional set consists of data for which $F_1=F_2=0$ along a whole graph $W=\alpha Z$, $|\alpha|=1$. It is closed by compactness of the unit circle and convergence on compact subdisks. At $\beta=0$ this condition forces a single atom, since (9) vanishes at the mark on a common graph and there reduces to $`9D_*`$. The double integral in (11) is positive unless the probability is a point mass. Conversely at $\kappa=1$ the force for an atom at finite $p$ has the circle $(x-p)^2+y^2=1+p^2$ of zeros by (8). At infinity it is $(3x,0)$. Their complex graphs are $(z-p)(w-p)=1+p^2$ and $w=-z$, respectively, both biholomorphisms of the half-planes taking $i$ to $-i$. In disk coordinates they are rotations by the Schwarz lemma applied to the map and inverse.

At every common zero in the product,
```math
T=\tfrac32\kappa+i\beta/(z-w),\qquad \Re T>0 .
\qquad\text{(20)}
```
This follows from (1) and $\Im(z-w)>0$. In particular at the mark $T=\kappa+1/2$. The holomorphic implicit function theorem gives a unique graph $w=f(z)$ solving $F_1=0$ near the mark. We use the following simple-root argument repeatedly. If a holomorphic equation vanishes on a graph with derivative in the dependent variable bounded below in modulus on a compact graph piece, and second derivatives bounded in a neighborhood, then on small fixed circles about the graph values the linear term dominates the Taylor remainder. Rouché's theorem (a perturbation smaller in modulus than a holomorphic function on the circle preserves its number of interior zeros counted with multiplicity) gives a single simple zero for each sufficiently uniformly close equation. The same argument on smaller circles gives uniform convergence. The implicit functions glue locally by uniqueness, since the centers vary continuously and the zeros stay strictly inside the circles. We use simple-root contours within the domains of the equations.

If the residual $F_2(z,f(z))$ is not identically zero as a germ, choose a small surrounding circle free of zeros. The graph persists for all sufficiently close data and Rouché bounds the number of zeros of the residual inside by the finite order at the mark. A sufficiently small fixed relative disk of physical roots is in this uniqueness neighborhood. Subdivide the height strips of §2 with $\rho$ small enough that any square marked at a relevant root lies in that relative disk. The occupied-square bound and low-strip estimate give control. If $\beta=0$ and the residual is identically zero we already proved the single-atom conclusion.

Suppose now that the limiting residual vanishes identically and $\beta>0$ for the limiting data. Until the approximation argument we drop limit subscripts. Along the germ and any continuation as a common graph,
```math
F_{1,z}F_{2,w}=T^2,\qquad f'=-F_{1,z}/T\ne0
```
by differentiating both equations. For $z$ in a compact part of the upper half-plane the expression
```math
\mathcal B(z,w)=\frac32\left(\kappa w-i\beta-
\int\left[(1+a^2)^{3/2}(z-a)^{-5/2}(w-a)^{1/2}+a\right]d\lambda(a)\right)
\qquad\text{(21)}
```
is continuous up to bounded portions of the closed lower half-plane. The expansion at infinity and continuity of the square root from below give this assertion. It is $O(1+|w|)$ there even without the boundedness restriction. Indeed start at $w=-i$ and use the difference of squares to bound the change of square root by $|w+i|/|-i-a|^{1/2}$, since the two roots are in the same closed quadrant. The remaining multiplier times $|-i-a|^{-1/2}$ is bounded including at infinity. On the graph, adding $3F_1/2$ to $(z-w)F_{1,z}$ gives (21), so
```math
f'=-\mathcal B(z,f(z))/\left(3\kappa(z-f(z))/2+i\beta\right).
\qquad\text{(22)}
```
The denominator has imaginary part at least $\beta$.

If continuation inside the product is possible along all piecewise smooth paths in the upper half-plane, the monodromy theorem gives a single holomorphic function on it. Here the theorem says that a germ continuable along every such path in a simply connected domain defines one holomorphic function there. The antiholomorphic map $g(z)=\overline{f(z)}$ fixes $i$ and is locally an involution there. Indeed conjugation and interchange preserve the pair of equations, so near the mark the point $(\overline{f(z)},\bar z)$ lies on the same local graph by uniqueness. Thus $g^2$ is holomorphic and equals the identity everywhere. In disk coordinates an antiholomorphic automorphism fixing zero is a rotation followed by conjugation (the Schwarz lemma gives $|f(z)|\le|z|$ for a disk self-map fixing zero, with equality at a nonzero point only for a rotation). Hence $W=\alpha Z$ and we are in the exceptional set.

### 3.3. The alternative of a real contact in just one coordinate

If continuation fails, follow a path up to its first failure. At a point sufficiently close to that failure along the path, the supremal radius for continuation as a graph into the lower half-plane on a disk about the point is less than half the distance to the real axis. Otherwise a disk from a sufficiently late point would contain the whole path tail and continue it. Concentric continuations agree by the identity theorem. On this maximal open disk (22) gives $|f'|\le C(1+|f|)$, so radial integration gives a uniform bound, for example $`1+|f|\le(1+|f(\text{center})|)e^{C\,\text{radius}}`$. Thus $f$ is Lipschitz there and continuous on the closure. If every boundary value were strictly below the axis, (20) and the simple-root construction would continue the graph past the circle. Small disks centered on the circle glue on overlaps since two intersecting ones have an interior overlap in the original disk, by looking along the chord. Compactness would enlarge the radius. So $f(z_b)=w_b\in\mathbb R$ at a boundary point $z_b$ in the upper half-plane.

The limit of $f'$ given by (22) there is nonzero. Otherwise integration on the radius would give $-\Im f=o(\text{distance to the circle})$, whereas the positive harmonic function $-\Im f$ has a lower bound proportional to this distance by Harnack's inequality in §1.4. In a product neighborhood of $(z_b,w_b)$ the quotient in (22) is thus bounded above and away from zero. It follows that on a full small open lower half-disk about $w_b$ there is a holomorphic inverse $z=Z_b(w)$, valued in a compact subset of the upper half-plane, with $|F_{1,z}|\ge c>0$. For detail, take a graph point sufficiently close to the pair, with $w$ inside the half-disk. Continue the inverse from it along segments to every point of the half-disk. Choose its radius so small that twice the radius times the inverse derivative bound keeps $z$ strictly inside the chosen neighborhood. At any possible stopping point in the open half-disk the derivative bound gives a limit and $F_{1,z}\ne0$ by (20) and (22), hence continuation. The continuation depends holomorphically on the endpoint because finitely many successive implicit charts along each compact segment also work for all nearby segments, with agreement on overlaps. The inverse is Lipschitz on the convex half-disk and extends continuously to the diameter.

Every open subinterval of that diameter has positive mass. Otherwise pass to a real $w$ in the gap in $F_2=0$. For $`a<w`$, $-(z-a)^{-1/2}(w-a)^{-3/2}$ has nonnegative imaginary part, and for $a>w$ use $(w-a-i0)^{-3/2}=-i|w-a|^{-3/2}$ with $\Re(z-a)^{-1/2}\ge0$. The compensator is real, the atom at infinity contributes $(z+3w)/2$ per unit, and $\kappa\Im z+\beta>0$. The gap permits this boundary limit, a contradiction.

We next show that the finite-line limiting measure $\nu$ has bounded density on a smaller interval. Fix a compact real interval $J_1$ containing the diameter in its interior. In $F_1=0$ the terms off $J_1$ are bounded by the compensation and separation, and the local compensator is bounded. In the local singular integral replace $(Z_b(w)-a)^{-3/2}$ by $(Z_b(w)-\Re w)^{-3/2}$. Its error after multiplication by $(w-a)^{-1/2}$ is $\le C |w-a|^{1/2}$ by the bounded derivative. The new factor is bounded away from zero. The inverse square roots have arguments in $[0,\pi/2]$ so projection on the bisector bounds the integral of their moduli. Consequently
```math
\int_{J_1}|w-a|^{-1/2}d\nu(a)\le C .
```
In $F_2=0$ replace $(Z_b(w)-a)^{-1/2}$ by $(Z_b(w)-w)^{-1/2}$. Along the segment from $a$ to $w$ the smooth factor has bounded derivative, so the integrated error is bounded by the preceding estimate. It follows that $|\int_{J_1}(w-a)^{-3/2}d\nu(a)|\le C$.

For $`\Im v<0`$ the half integral is
```math
\int_0^\infty u^{-1/2}(v-iu)^{-3/2}\,du=2e^{i\pi/4}/v .
\qquad\text{(HI)}
```
For $v=-is$, $s>0$, scale by $s$ and use $\int_0^\infty t^{-1/2}(1+t)^{-3/2}dt=2$ by $t=r^2/(1-r^2)$. The identity theorem gives (HI), since the integral converges uniformly on compacta with integrable majorants. Apply it under $\nu|_{J_1}$ at $w=x_1-is$, using $u^{-1/2}(s+u)^{-3/2}$ for absolute integrability. Over a smaller diameter and at small depths the preceding bound holds until a fixed positive depth, and above it the trivial bound $C(s+u)^{-3/2}$ suffices. Hence the local Cauchy integral is bounded. Its imaginary part is at least $\nu([x_1-s,x_1+s])/(2s)$. This proves a linear mass bound on all sufficiently small intervals there, and thus domination by a constant times length by covering open sets with intervals. Fix a closed interval $I$ of positive length in this smaller interval. It has positive mass and no endpoint atoms.

### 3.4. Counting near that inverse branch

We claim that on some neighborhood of these limiting data there are $\rho_1>0$ and $C$ such that if a finite selection has $k$ roots within normalized distance $\rho_1$ of the mark, then
```math
k\,\nu(\{a_0\})\le C\qquad(a_0\in I).
\qquad\text{(17)}
```
Here the measure is that of the approximating array. Otherwise choose arrays tending to the limiting datum, $k$ distinct roots in disks shrinking to the mark, and sites $a_0\in I$ with $`k\nu_j(\{a_0\})\to\infty`$, where $j$ indexes arrays. Pass to $a_0$ convergent. We have $k\to\infty$ by bounded local mass. Choose a closed interval $J_2$ in the limiting density range with $I$ in its interior, and $R_1>0$ so small that the $4R_1$-neighborhood of $I$ lies inside $J_2$ and the disks of centers $a_0-iR_1$ and radii $R_1$ lie within the inverse half-disk except for tangency to the diameter. The restrictions of $\nu_j$ to $J_2$ converge weakly by the zero endpoint masses.

Fix $`0<\gamma_1<1/(4R_1)`$. For a large constant $M_1$ maximize
```math
H=t-\gamma_1(a-a_0)^2
```
over centers within $2R_1$ of $I$, $0\le t\le2R_1$ and $\nu_j([a-t,a+t])\ge M_1t$. Closed-interval masses are upper semicontinuous in the endpoints, so a maximizer exists. If $M_1$ exceeds twice the limiting density bound strictly, all feasible $t$ tend uniformly to zero. A positive limiting radius along a subsequence would contradict weak convergence by testing slightly larger closed intervals. Atom masses on $I$ tend uniformly to zero by the same argument. Taking $a=a_0$, $`t=\nu_j(\{a_0\})/M_1`$ proves $kH\to\infty$, $H>0$. In particular the maximizing $a$ approaches $a_0$ and $H\le t\to0$.

On the disk $D_j$ of center $a_0-iR_1$ and radius $R_1-2H$, depth $s=-\Im w$ satisfies
```math
s\ge 2H+(\Re w-a_0)^2/(2R_1).
```
Thus intervals centered at $`\Re w`$ of radii from $`s`$ to $`2R_1`$ have mass at most $`M_1`$ times radius by maximality. The shell sums from §1.2 bound the integral of $`|w-a'|^{-3/2}`$ on $`J_2`$ by $`C_{M_1} H^{-1/2}`$. For the exponent $1/2$ they bound the contribution within horizontal distance $`q`$ by $`C M_1\sqrt q`$ when $`s\le q`$. When $`s>q`$, for each fixed small $`q`$ the mass there is eventually $`\le Cq`$ by weak convergence, uniformly by compactness of the abscissas. This gives $`C\sqrt q`$ in that case. In particular for fixed $`M_1`$ we may remove these small windows in the limit, use continuous cutoffs elsewhere and then send $`q`$ to zero. The integral of $`|w-a'|^{-1/2}`$ over $`J_2`$ is therefore eventually bounded by a constant **independent of $`M_1`$**, since the limiting integrals are uniformly bounded by the density estimate.

The same cutoff proof gives uniform convergence of $F_{1,j}$ and its first two $z$ derivatives on these moving disks with $z$ in a fixed compact neighborhood of the inverse image in the upper half-plane. Only the $-1/2$ power occurs at $w$, and off $J_2$ the compensated kernels are uniformly continuous through the relevant boundary. The limiting functions extend continuously there. The simple-root argument of §3.2 gives a unique nearby holomorphic graph $z=Z_j(w)$ on $D_j$, uniformly close to $Z_b$, because $|F_{1,z}|\ge c$ on that graph. The residual $G_j(w)=F_{2,j}(Z_j(w),w)$ is bounded by $C_{M_1} H^{-1/2}$ by the $-3/2$ estimate.

We explain why $|G_j|\le C\exp(-ck)$ on the concentric disk of radius $R_1/4$. In the limiting common curve the inverse chart was reached from the mark by a path compactly inside the product, and one can append a path within this chart to the limiting center of $D_j$. Everywhere along it $F_{1,z}\ne0$. Thus the implicit graphs with $w$ as parameter persist on a finite chain of overlapping disks, with the same branch on overlaps by local uniqueness. The residuals there are uniformly bounded by compactness. Near the mark all $k$ roots lie on the first such graph by convergence and uniqueness. Their $w$ coordinates are distinct since $w=\bar z$. After rescaling this first disk to one, the Blaschke division of §1.4 gives $C e^{-ck}$ on a smaller fixed disk, since all $k$ factors have modulus bounded below one there by a fixed margin. To propagate, one may choose a common small radius $r$ along the compact path with graphs on radius $4r$, and subdivide so successive centers differ by less than $r/2$ in $w$ and lie in the same local chart on each step. A bound $C e^{-ck}$ on radius $r$ gives $C' e^{-c'k}$ on radius $2r$ by three circles with outer radius $4r$, hence on the next radius $r$. Shrink $r$ first if necessary. The final graph agrees with $Z_j$ by closeness and uniqueness near the limiting center. A fixed disk about the moving center therefore inherits such a bound. Three circles there with an outer radius, say $R_1/2$, on which the residuals are uniformly bounded by compactness, gives the assertion for radius $R_1/4$.

For $C_2 t\le s\le R_1/10$, $w=a-is$ lies in $D_j$ with boundary distance $\ge c s$. Indeed the difference of the squared radius and squared distance is
```math
2R_1s-s^2-4R_1H+4H^2-(a-a_0)^2\ge c R_1 s
```
for fixed sufficiently large $C_2$, since $(a-a_0)^2\le t/\gamma_1$. In three circles between $R_1/4$ and $R_1-2H$ the coefficient of the inner logarithm at that point is at least $c s$. It follows that
```math
|G_j(a-is)|\le C_{M_1}H^{-1/2}e^{-cks}.
```
Replace $(Z_j(w)-a')^{-1/2}$ by $(Z_j(w)-w)^{-1/2}$ in the local part of $F_{2,j}$. The error is bounded independently of $M_1$ by the inverse square root estimate above, and the new factor is bounded away from zero. Tails and compensators are bounded uniformly. We obtain
```math
\left|\int_{J_2}(a-is-a')^{-3/2}d\nu_j(a')\right|
\le C+C_{M_1}H^{-1/2}e^{-cks}.
```
Apply (HI) starting at $s=C_2t$, using the trivial power bound above $R_1/10$. Since $\int_0^\infty u^{-1/2}e^{-cku}du=C' k^{-1/2}$, the integral of $(a-iC_2t-a')^{-1}$ against $\nu_j|_{J_2}$ has modulus at most $C_3+C_{M_1}(Hk)^{-1/2}$. Its imaginary part is at least $C_2 M_1/(1+C_2^2)$ by positivity on the maximizing interval. Choose $M_1$ so large that this exceeds $C_3+1$, then take late indices. This contradicts $kH\to\infty$ and proves (17).

Shrink the neighborhood so that $\beta$ and $\nu(I)$ are bounded below by positive constants, using the limiting positive mass and non-atomic endpoints. The upper bounds are automatic. In physical units the sites of $`x_*+Y I`$ have combined mass comparable to $bY^2$, since $`S_*Y^3=bY^2/\beta`$, and each mass there is $\le C bY^2/k$. Partition the dyadic height strips into squares of side $\rho r$ with $`\sqrt2\rho<\rho_1`$. In each square occupied by this selection mark one such root and take $k$ to be its selected population. Its interval $`x_*+Y I`$ has length $O(r)$ and lies within $O(r)$ of the marked abscissa. At each scale the intervals have bounded overlap by the horizontal grid and bounded number of rows. In any such interval remove all sites belonging to intervals of scales $s\le2^{-J_0}r$. At each such scale at most $C r/s$ intervals meet the first, so the mass removed is at most
```math
C b r\sum_{s\le2^{-J_0}r}s\le C'2^{-J_0}b r^2 .
```
Choose $J_0$ fixed so at least half the original mass remains. The individual bound forces at least $c k$ remaining sites. A site retained at two scales must have them less than $J_0$ dyadic steps apart, since the smaller interval would otherwise have removed it from the larger. Bounded overlap per scale now gives $\sum k\le C n$. This proves control in the single-contact alternative and completes the reduction in §3.2.

### 3.5. Density on the exceptional graphs with positive limiting offset

Here work with limiting data $\beta>0$. The physical part $\bar Z=\alpha Z$ of the exceptional graph is a diameter, hence a vertical line or an upper semicircle centered on the real axis under the inverse fractional linear map. This also follows by substituting $Z=(z-i)/(z+i)$ in the diameter equation. Both forces vanish on the entire arc. We show that away from finitely many real points the limiting measure has local density bounded above and below by positive constants.

On the vertical line $x=0$ push $\lambda$ forward by $t=(1+a^2)^{-1}$, including $t=0$ at infinity. From $Q=0$,
```math
\int(1+t v)^{-3/2}d\lambda=\kappa+\beta(1+v)^{-1/2},\quad v=y^2-1.
```
Taylor comparison gives moment $\beta/(2j+1)$ for each $j\ge1$ and total mass one. Thus the pushforward is $`\kappa\delta_0+\beta\,dt/(2\sqrt t)`$ on $[0,1]$. Here and below we use the Weierstrass approximation theorem that real polynomials are uniformly dense in continuous functions on a compact interval, so moments determine finite signed measures there. The horizontal equation is $\int a((1+tv)^{-3/2}-1)d\lambda=0$. Taylor comparison gives every moment of the signed pushforward of $`at\,d\lambda`$ zero. The factor $at$ is bounded, so the comparison is legitimate. This gives equal weights to the two signs away from $0,\infty$, since their factors are opposite and nonzero. Changing variables gives $`d\nu=\beta|a|\,da/2`$ on the finite line, as required away from zero.

For a semicircle of center $p$ and radius $R_c$ move the mark to its apex, translate by $p$ and divide lengths by $R_c$. Reweight $\lambda$ by $K_a(p,R_c)/S(p,R_c)$ and map $a$ to $(a-p)/R_c$, fixing infinity. Replace $\kappa,\beta$ by $\kappa/S(p,R_c),\beta/(R_c S(p,R_c))$. They sum to one by the vertical equation at the apex. Formula (8) follows again by subtracting the horizontal equation at the apex and dividing by $R_c S(p,R_c)$, using the continuous tails for infinity. The reweighting is smooth positive on bounded intervals. Denote the new parameters by the same letters. Put $q=2a/(1+a^2)$ and $u=aq$ with values $0,2$ at infinity. Along $(x,\sqrt{1-x^2})$,
```math
\int(1-qx)^{-3/2}d\lambda=\kappa+\beta(1-x^2)^{-1/2},\qquad
\tfrac32\int u(1-qx)^{-5/2}d\lambda=\beta(1-x^2)^{-3/2}.
\qquad\text{(28)}
```
The second equation differentiates $\int a((1-qx)^{-3/2}-1)d\lambda=\beta x/\sqrt{1-x^2}$ obtained from $P=0$. Differentiation is dominated on compact subintervals since $u$ is bounded.

Let $U_1,U_2$ be independent on $(0,1)$ with densities proportional to $t^{s-1}(1-t)^{v-1}$ for $(s,v)=(1/2,1/4),(1/2,3/4)$ respectively, and take $`Q_*=\pm\sqrt{U_1 U_2}`$ with independent fair sign. The two measures pushed forward by $q$ from $\lambda,u\lambda$ are
```math
\kappa\delta_0+\beta\,\mathrm{law}(Q_*),\qquad
\beta\,\mathbb E[U_1\delta_{Q_*}].
```
To verify this write $(s)_j=s(s+1)\cdots(s+j-1)$ with $(s)_0=1$. Integration by parts of $t^{s+j}(1-t)^v$ gives successive moment ratio $(s+j)/(s+v+j)$. Thus the $2j$-th moment of $`Q_*`$ is
```math
A_j=(1/2)_j^2/((3/4)_j(5/4)_j),
```
and the weighted one is $A_j(j+1/2)/(j+3/4)$. Odd moments vanish. From (28) the corresponding coefficients after removing the $\kappa$ atom and dividing by $\beta$ are
```math
\frac{(1/2)_j(2j)!}{j!(3/2)_{2j}},\qquad
\frac{2(3/2)_j(2j)!}{3j!(5/2)_{2j}}.
```
These equal the two displayed moments by $(s)_{2j}=4^j(s/2)_j((s+1)/2)_j$ and $(2j)!=4^j j!(1/2)_j$. Moment uniqueness proves the formulas.

For $`0<|q|<1`$ the two preimages have $u=1\pm\sqrt{1-q^2}$. The two pushed measures determine the two branch measures uniquely by solving this two-by-two linear system on compact subintervals. They are obtained by splitting each sample between the preimages in the proportions giving average $u=U_1$, since $`1-\sqrt{1-U_1U_2}<U_1U_2<U_1<1+\sqrt{1-U_1U_2}`$. The product density at $t=q^2$ is the integral from $t$ to 1 of the first density at $v$ times the second at $t/v$, divided by $v$. On each compact interior range of $t$ the integrand is bounded by $C(1-v)^{-3/4}(v-t)^{-1/4}$, with uniformly bounded integral by linear rescaling. For a lower bound near any given $t$ restrict $v$ to a small closed interval strictly inside $(t,1)$. Both densities and both splitting proportions have positive lower bounds there uniformly for nearby $t$. Passing to $q$ and then to each preimage uses changes of variable with nonzero derivatives away from $a=0,\pm1$. This proves both density bounds after undoing the apex normalization.

## 4. Selecting a crowded square and two separated intervals

### 4.1. The forest and the limit

Suppose the theorem fails. Take finite selections with count divided by $n$ tending to infinity. By §2 we can keep only upper roots outside the low strip. By §3 the complement of every open neighborhood of the exceptional set costs $O(n)$ by a finite subcover of the compact complement by controlled neighborhoods. Taking neighborhoods of radius $1/j$ and choosing selections with sufficiently large ratios before these discards, we obtain selections still of diverging ratio, with every marked datum approaching the exceptional set uniformly. This argument has no requirement that $n$ tend to infinity.

Use the height squares of §2.2 with fixed small side factor $\rho$. We specify its smallness now. At $(i,-i)$ in half-plane coordinates $T=\kappa+1/2\ge1/2$ and all first and second derivatives are uniformly bounded near it by the compactified kernels. Thus in disk coordinates $F_1=0$ has one simple graph on $|Z|\le 2r_0$ in $`|W|<d_1`$, with $`0<r_0<\min(1/10,d_1/4)`$ absolute. Indeed first choose $d_1$ small so the linear term in $W$ dominates the quadratic remainder on its circle at $Z=0$, then $r_0$ small so the change in $Z$ is smaller than the remaining margin. Use Rouché. Choose $\rho$ so that marking any selected root in a square places all the others in $|Z|\le r_0$ by their relative Euclidean distances. Mark one per occupied square $B$ and denote its selected population by $k_B$.

For every integer $j\ge2$ choose a power of two $L_j>10j$. At each dyadic length $2^a$ use two grids with boundary sets $2^a\mathbb Z$ and $2^a(\mathbb Z+(-1)^a/3)$. Each is nested, since $2(-1)^{a+1}/3-(-1)^a/3$ is an integer. The two boundary sets at a level are separated by a third of the length. Thus assign each square of height scale $r$ to a half-open interval of length $L_jr$ in one grid containing the entire closed interval of radius $jr$ at the marked abscissa. Within this fixed choice of $j$, at most $C_j$ squares are assigned to any node by the bounded row count and horizontal grid.

For any positive integer $l$ split further by the exponent of $r$ modulo $l$. In each grid and class take the inclusion forest of the distinct assigned nodes. Children are maximal proper assigned descendants, pairwise disjoint. Define $N_B(j,l)$ as the number of children of the assigned node plus the number of its sites outside all its children. Then
```math
\sum_B(1+N_B(j,l))\le C_{j,l} n .
```
Indeed there are $O(n)$ occupied squares. Within one forest each child is counted at most once, and each site outside children belongs to the smallest assigned node containing it, so is counted at most once before allowing the bounded node multiplicities. There are $2l$ forests. Choose positive weights $b_{j,l}$ with $`\sum b_{j,l} C_{j,l}<\infty`$, for example $2^{-j-l}/(1+C_{j,l})$. The maximum of $k_B/(1+\sum b_{j,l}N_B(j,l))$ is at least the ratio of the sums of numerator and denominator. We can therefore choose one square in each selection with
```math
k=k_B\longrightarrow\infty,\qquad N_B(j,l)=o(k)\quad\text{for every fixed }j,l .
\qquad\text{(80)}
```
Pass to convergent marked data for those squares. The limit has common graph $W=\alpha Z$. All remaining arguments concern this one sequence. No selected roots have been discarded according to the size of $\beta>0$.

### 4.2. The residual with its factor of $\beta$

On the open Riemann surface
```math
S_1=\{F_1=0,\ T\ne0,\ \Im z>0,\ \Im w<0\}
```
the first variable $z$ is a local holomorphic coordinate. Set
```math
G=F_2|_{S_1},\quad a=-F_{1,z}/T,\quad b_1=-F_{2,w}/T,\quad J_1=1-a b_1 .
```
Here $a$ denotes the slope, with site variables distinguished by context. Primes on the curve mean differentiation in $z$. Direct differentiation and (1), (9) give
```math
w'=a,\quad G'=TJ_1,\quad V'=aG/2,
```
```math
S-\kappa=(2i\beta-G)/(z-w),\qquad
T^2J_1=(\kappa-S)(\kappa+2S)+9y^2D,\qquad y=(z-w)/(2i).
\qquad\text{(98)}
```

For any fixed $`r<1`$, on $|Z|\le r$ the limiting graph has $T$ bounded away from zero by (20). Simple-root contours from §3.2 give a unique nearby graph on this compact subdisk for late indices, converging uniformly to $\alpha Z$ with derivatives on smaller subdisks. These graphs agree on fixed smaller disks by uniqueness. We call this the central graph. At $Z=0$ it passes through the mark and on $|Z|\le r_0$ it is in the uniform uniqueness region of §4.1. Hence all $k$ physical roots in the square lie on it. When using small compact disks we can always work first on one containing $|Z|\le r_0$ in its interior.

On the central graph on fixed compact subdisks, $`|D|\le C D_*`$ by (11), and $S$, $a$, $1/T$ and the coordinate-change derivatives are bounded. Thus $`|G'|\le C(\beta+D_*+|G|)`$ by (98). Integrating from $Z=0$ along radii gives $`|G|\le C'(\beta+D_*)`$. Here the elementary integral inequality $f(s)\le A+B\int_0^s f$ for nonnegative continuous $f$ gives $f(s)\le A e^{Bs}$ by differentiating the right side with an integrating factor. Divide $`G/(\beta+D_*)`$ on a slightly larger disk by the $k$ Blaschke factors for the distinct selected roots. As in §1.4 each factor has modulus $`\le q<1`$ on the smaller compact disk, uniformly because the zeros lie in $|Z|\le r_0$ and the larger radius exceeds $r_0$. Thus $`|G|\le C(\beta+D_*)e^{-ck}`$. Cauchy's estimate at the mark implies
```math
|9D_*-\beta(\kappa+2)|\le C(\beta+D_*)e^{-ck}
```
by (98), $S=1$, $G=0$, $y=1$ and $G'=TJ_1$. Absorbing the term in $`D_*`$ gives $`D_*=O(\beta)`$ without a lower bound on $\beta$. Integrate $V'=aG/2$ from the mark where $V=0$, and apply Cauchy's estimate on successively smaller disks to $G$ and $J_1=G'/T$. On every fixed compact subdisk this gives
```math
|G|+|V|+|J_1|+|J_1'|+|J_1''|\le C\beta e^{-ck}.
\qquad\text{(81)}
```
If $\beta\to0$ the limit is a unit atom. On any fixed compact real intervals away from that atom we also have $\nu$-mass $O(\beta)$. Indeed the chordal distance to a small neighborhood of the atom is bounded below there, and that neighborhood has mass tending to one. Use these cross terms in (11) at the mark.

### 4.3. Windows and the subharmonic test

Choose a point $p_1$ on the unit circle such that the inverse disk coordinates of $(p_1,\alpha p_1)$ are finite distinct reals $`a_*,b_*`$. The excluded equations are $p_1=1,\alpha p_1=1,\alpha p_1^2=1$. Exclude also the finitely many bad real positions in §3.5 when $\beta_0>0$. For the single atom exclude its pole and the zeros of the limiting horizontal field on the real axis, which by (8) is
```math
3x\quad(p=\infty),\qquad
(x-p)\left(1-\frac{(1+p^2)^{3/2}}{|x-p|^3}\right)\quad(p\in\mathbb R).
```
Each restriction on either coordinate excludes only finitely many circle points. For a finite atom the two real points are on the same side of $p$ by $(z-p)(w-p)=1+p^2$. In the single-atom case the forces vanish at the pair by continuity from the graph. In both cases the limiting potential vanishes on the graph by its two zero derivatives and its value at the mark. Its boundary value at the pair is zero as well. In the density case this follows by removing small intervals around both centers, each costing $O(\sqrt q)$ for radius $q$ by the density bound as in §1.2. All limiting hypotheses of §1 are now established.

Choose disjoint small fixed closed intervals $I_z,I_w$ about the centers with positive interior margins, avoiding the excluded positions. They serve as $J$ in §1 for their respective variables. For small fixed $\delta>0$ the box
```math
|Z-p_1|<\delta,\qquad |W-\alpha p_1|<\delta
\qquad\text{(34)}
```
lies in the product of the two half-disks of radius $R=C_0\delta$ about $`a_*,b_*`$, by the bounded derivatives of the two inverse maps there. Fix $C_0$ independent of small $\delta$, large enough for this also on the closure. Take $100R$ neighborhoods inside the chosen intervals. We will specify below how small $\delta$ has to be.

On $S_1$ put
```math
U=\max\left(0,1-4\Re\frac{1-\bar p_1 Z}{\delta+1-\bar p_1 Z}
-4\Re\frac{1-\overline{\alpha p_1} W}{\delta+1-\overline{\alpha p_1} W}\right).
```
The numerators $v$ have nonnegative real part and $\Re(v/(\delta+v))\ge1/2$ if $|v|\ge\delta$, by multiplication by the conjugate denominator. Thus $0\le U\le1$, it vanishes off the box and in an inner collar of its boundary by uniform continuity and the strict margin in the expression before taking the maximum. It is a maximum of harmonic functions, hence subharmonic.

Let $`r_*=1-\delta/100`$. Choose $`r_*<r_a<r_b<r_c<1`$ fixed. In the tube
```math
|Z|\le r_c,\qquad |W-\alpha Z|\le\epsilon_T
```
with $`\epsilon_T<\min(\delta/100,(1-r_c)/2)`$ small enough, $S_1$ has just the central graph, strictly inside the lateral boundary, by the simple-root argument applied over the entire compact disk. On $`|Z|=r_*`$ and $|\arg(Z/p_1)|\le\delta/100$ both numerators in $U$ have modulus at most $3\delta/100$ on the graph, so $U>1/2$. Let $`H_*`$ be the harmonic Poisson extension to radius $`r_*`$ of continuous data equal to $1/2$ on the middle half of this arc, zero outside the arc and linearly interpolated in angle between. The kernel in §1.4 shows $`H_*\ge c_*\delta`$ on $|Z|\le r_0$ for an absolute $`c_*>0`$.

On the tube graph in $`|Z|<r_*`$ replace $U$ by
```math
U_*=\max\{U,H_*+\epsilon_*(|Z|^2-r_*^2)\},\qquad
\epsilon_*=c_*\delta/8 ,
```
leaving $`U_*=U`$ elsewhere. This is continuous, subharmonic and in $[0,1]$. Indeed at the joining circle the added competitor is $\le U$, and the local submean inequality there holds since the replacement only increases $U$ and agrees at the center of the mean. There is no graph on the lateral wall.

Here are details of the subharmonicity argument in local holomorphic coordinates. Maxima of continuous functions satisfying the circular submean inequality for sufficiently small circles about each point satisfy it too, by using a maximizing term at the center. A real part of a holomorphic function is harmonic, and the squared modulus of a holomorphic function has nonnegative Laplacian $4|f'|^2$ and satisfies the submean inequality by its power series. To pass from the local inequality for a continuous function $u$ to every disk compactly contained in a coordinate chart, subtract the Poisson extension of its boundary values on that disk. The difference $v$ vanishes on the circle. For $\epsilon>0$, $v(\zeta)+\epsilon|\zeta|^2$ has strict local submean inequality, so its maximum on the closed disk is on the boundary. Sending $\epsilon$ to zero gives $v\le0$, proving the full disk inequality at the center. Consequently convolution with a nonnegative smooth approximate identity preserves the inequality on compact subdomains for all sufficiently small convolution radii and test circles. For smooth functions the second-order expansion of the circular mean of radius $r$ gives $u+r^2\Delta u/4+o(r^2)$, so the mollifications have nonnegative Laplacian. Passing to distributions proves $\Delta u\ge0$. This applies at the joining circle as well as away from it.

### 4.4. Harmonic penalties and the children of the chosen node

For a real center $x_1$ and radius $s>0$ a nonnegative harmonic function in either half-plane which is at least 2 in the corresponding closed half-disk of radius $s$ within that half-plane is
```math
p_{x_1,s}(\zeta)=\frac4\pi\int_{x_1-2s}^{x_1+2s}
\frac{|\Im\zeta|}{(\Re\zeta-a)^2+|\Im\zeta|^2}\,da .
```
The integrand is a signed imaginary part of a holomorphic reciprocal, and the interval contains the radius-$`|\Im\zeta|`$ interval at $\Re\zeta$. On compact interior sets the cost is $O(s)$ by the bounded kernel. This holds uniformly at the $k$ selected points and on $|Z|\le r_0$ of the central graph in both arguments. We sum penalties of one or the other coordinate and denote their sum by $P_0$. A finite total of radii ensures locally uniform convergence and harmonicity on $S_1$.

First in each projection exclude half-disks with center within $8R$ of its real center and radius $`0<s\le10R`$ for which $\lambda([x_1-s,x_1+s])>M s$. Select disjoint closed intervals by the decreasing dyadic construction in §1.4, and use penalties at five times their radii to cover all the indicated disks. The sum of selected radii is $\le C R/M$, since the mass of the radius-$18R$ interval is $O(R)$ by weak convergence for fixed $R$ and the limiting upper density. The constants are independent of sufficiently small $R$ for late indices. For larger radii up to some fixed $q_0$ use the fixed-scale compactness argument of §1.2. Thus wherever the sum is less than one in the box, the required mass bound of §1 holds in both coordinates. Choose $M$ large for a cost $`<c_*\delta/32`$ on the central disk. Enlarge the mass bound by fixed factors for interval containment. Now fix $R=C_0\delta$ sufficiently small for all the tolerances in §1, the intervals above, and the nonzero leading mixed term in (40). We may also require $\tfrac32\kappa+i\beta/(z-w)$ to stay bounded away from zero throughout the slightly enlarged windows for late indices, by its nonzero limit at the real pair.

Choose $j$ fixed so the assigned interval in §4.1 contains the two radius-$4R$ windows after normalization at the mark. This is possible as $`r\le Y<2r`$ and both centers are fixed finite numbers. Use the children for $(j,l)$ with $l$ large to be fixed. Mark each child by the root of one assigned square. In parent units its abscissa $X$ belongs to the child and its height $\tau$ is at most $2^{1-l}$. Indeed if the child scale is $r'$ then $r'\le2^{-l}r$ and $`r'\le Y'<2r'`$. Its normalized length $L_j r'/Y$ is between $\tau=Y'/Y$ and $L_j\tau$. Write $L_c=L_j$. Keep children meeting either radius-$2R$ window. Require $`L_c 2^{1-l}<R/10`$. All their marks are in the radius-$4R$ windows. These are upper physical equilibria in the normalized equations (8), so
```math
S(X,\tau)=\kappa+\beta/\tau.
```

We first prove a uniform estimate for all sufficiently small such heights at late indices,
```math
\tau\le C\beta^{3/2}.
\qquad\text{(65)}
```
For $\beta$ bounded below this follows from bounded heights. If $\beta\to0$, along any sequence with $\tau\to0$ pass to $X\to X_0$ in the windows. Off a small fixed interval about $X_0$ inside the atom-free region the compensated horizontal terms at $(X,\tau)$, together with $\kappa X$, tend to the nonzero limiting axis field at $X_0$, by compactification. The compensator inside costs $O(\beta)$ by §4.2. Thus the absolute sum of the local singular terms is at least some $c>0$. By Hölder it is at most
```math
\int_{\rm local}\frac{d\nu(a)}{(X-a)^2+\tau^2}
\le C\beta^{1/3} S(X,\tau)^{2/3}.
```
Hence $S(X,\tau)\ge c'\beta^{-1/2}$ and $\beta/\tau\ge c'\beta^{-1/2}/2$ eventually. This proves (65) uniformly for sufficiently small heights and late indices, since a failure of such constants would give a sequence with index tending to infinity, height tending to zero and ratio tending to infinity. In particular $\tau/\beta\to0$ as $\tau\to0$ along late indices.

Let $s_\tau=\tau^{97/100}$. Fix $`0<e<1`$. For the first window we have, whenever the second coordinate satisfies the density restriction and the pair is in the box closure,
```math
|\Re z-X|\le5s_\tau,\quad e s_\tau\le\Im z\le5s_\tau
\quad\Longrightarrow\quad
\Im F_1\le-\beta/2-\kappa|\Im w|.
\qquad\text{(47)}
```
To prove this compare site terms to the real upper boundary at $\Re z$. There each nonsingular negative mass term has nonpositive imaginary part. The power $-3/2$ there is positive real or has phase $i$, and the lower inverse square root has nonnegative real and imaginary parts. Compensators are real. In $|a-X|\le12s_\tau$ do not make the comparison, bounding the terms directly. The $\nu$-mass is at most $C s_\tau^3 S(X,\tau)$ by the inverse-cube sum. The $w$ factor is bounded by separation, giving cost $C_e s_\tau^{3/2} S(X,\tau)$. For $`12s_\tau<|a-X|<q=\tau^{1/10}`$ the vertical change is at most $C s_\tau |a-X|^{-5/2}$ times the mass. Its integral is at most $`C s_\tau\sqrt q\, S(X,\tau)`$ by comparison with the inverse cube. For $|a-X|\ge q$ the change costs at most $C s_\tau q^{-5/2}$ by separation from $X$, the bounded integral of $|w-a|^{-1/2}$ locally at $w$ by the density restriction, and the bounded compensated tail derivative. At a real gap the same bounds follow by limits. The background imaginary part is $-\beta-\kappa|\Im w|$. For clarity, dividing the three error bounds by $\beta$ gives the respective bounds
```math
C_e s_\tau^{3/2}(1+\kappa\tau/\beta)/\tau,\qquad
C s_\tau \sqrt q\,(1+\kappa\tau/\beta)/\tau,\qquad
C s_\tau q^{-5/2}/\beta .
```
The three errors are $o(\beta)$ since $\tau S(X,\tau)=\beta+O(\tau)$, $s_\tau^{3/2}/\tau\to0$, $s_\tau\sqrt q/\tau=\tau^{2/100}$ and $s_\tau q^{-5/2}=\tau^{72/100}=o(\beta)$ by (65). This proves (47). For a second-window child conjugate and interchange to obtain $\Im F_2\ge\beta/2+\kappa\Im z$ under the reverse restrictions. At a real nonsite coordinate the same signs hold with $\beta$ in place of $\beta/2$ by the boundary calculation alone.

### 4.5. The scale $h$, the deleted rectangles and the real gaps

Select a disjoint subfamily of the real intervals of centers $X$ and radii $s_\tau$ for kept children, in decreasing size. Its fivefold enlargements in maximum norm cover every rectangle of horizontal and vertical radii $s_\tau$ at the corresponding real point, since an omitted interval meets a selected one of at least its size. Require the maximum $s_\tau$ sufficiently small compared to $R$. The selected radii then sum to $O(R)$ by disjointness. In both coordinates delete the closed rectangles of horizontal and vertical radii $5s_\tau$ at the **selected** centers. Add penalties in both variables of radii $2e s_\tau$ at $X\pm5s_\tau$ for those centers. These cost $O(eR)$ at the central disk. Choose $e$ small enough for cost $`<c_*\delta/32`$, then take $l$ sufficiently large for (65), (47), for $2L_c\tau\le s_\tau$, and for the enlarged rectangles to miss the entire compact tube in each projection. The last is possible by its positive minimum depths. All small-height requirements are uniform for late indices by the sequential proofs above. Outside the rectangles, for every kept child, the coordinates satisfy
```math
\max(|\Re\zeta-X|,|\Im\zeta|)\ge s_\tau .
\qquad\text{(66)}
```
On a selected wall reachable with $`P_0<1`$, the vertical sides at depth $\le e s_\tau$ have been excluded by the penalties, so (47) or its reverse holds. These statements also hold by limits from the allowed region, with the side-disk distance exclusions retained.

Use one representative $X$ for each kept child and one at every site in the radius-$2R$ windows outside the children. Let $\xi$ be their counting measure and $N$ their number. Then $N\le N_B(j,l)=o(k)$ for the fixed choices. Take
```math
h=\frac{\varepsilon R}{1+N+\sqrt k},\qquad H_0=h^{99/100}.
\qquad\text{(82)}
```
Here $\varepsilon>0$ is fixed small. Thus $h\to0$ and $1/h=o(k)$, since $(1+N+\sqrt k)/k\to0$ for this fixed $\varepsilon R>0$. Add penalties of radii $2h$ at child representatives and $h$ at the individual sites in both variables. Their cost is $O(Nh)\le C\varepsilon R$. Add the interval penalties of §4.4 for $\xi$ in place of $\lambda$ with threshold $M_2(1+N)/R$ in place of $M$, on the same range of centers and radii. The disjoint radii sum to at most $R/M_2$, so cost is $O(R/M_2)$. Choose $\varepsilon$ small and $M_2$ large enough that each of these costs is $`<c_*\delta/32`$. With the earlier costs this gives $`P_0\le c_*\delta/8`$ on the central disk. These are all the penalties used.

Take the allowed set in the open box in the product of the half-planes where $`P_0<1`$ and both coordinates are outside the deleted closed rectangles. Let $E_z,E_w$ be the closures of its two projections, allowing real boundary limits. In addition to (66) and the density restrictions, each projection has
```math
\xi([\Re\zeta-q,\Re\zeta+q])\le C(1+N)q/R\le C' q/h
\qquad (|\Im\zeta|\le q\le5R).
\qquad\text{(67)}
```
The first inequality follows because otherwise the point is inside an excluded half-disk. In passing to limits use a slightly larger radius at nearby centers before decreasing it, using the original range through $10R$. The same argument applies to the mass restrictions of §1, reducing $q_0$ if needed. All distances to sites are $\ge h$. Indeed for a kept child of length $\le h$ the $2h$ representative exclusion suffices. For a longer child use (66) and $s_\tau-L_c\tau\ge L_c\tau\ge h$. Individual representatives have their own exclusions, and sites outside the radius-$2R$ windows have distance at least $R$ in the corresponding projection.

We verify (69) for each nonempty projection. If $\ell(x_1)/10\le d\le10H_0$ then $d\ge h/10$ and some projection point has depth and horizontal distance to $x_1$ at most $10d$. All sites in the radius-$2d$ interval at $x_1$ are in the radius-$2R$ window eventually. A child meeting that small interval is kept and its mark is within $12d+L_c\tau$ horizontally of the projection point. By (66)
```math
s_\tau\le12d+L_c\tau,\quad s_\tau\le24d,\quad
L_c\tau\le L_c(24d)^{100/97}=o(h)
```
uniformly, since $(99/100)(100/97)>1$. Thus all sites in this small interval are within $o(h)$ of representatives there or in the radius-$3d$ interval. These representatives number $\le C d/h$ by (67) at the projection point with radius $14d$. Delete real intervals of radius $2c_g h$ at those representatives. For fixed sufficiently small $c_g$ their total length is $`<d/5`$, so some point $x'$ within $d/10$ of $x_1$ survives. It is at distance $\ge c_g h$ from all the sites in the small interval for late indices. All other sites are at distance at least $1.9d\ge0.19h$, and we can require $`c_g<0.1`$. This proves (69). The local lemma therefore applies with the very same $h$ in both coordinates. In particular we have (83)–(87), even if $N$ stays bounded.

## 5. Local graphs near simultaneous small values

In what follows write $t=h+\Im z$, $u=h-\Im w$ at the projections. Restrict the measures of (86) to their stated domains and extend by zero outside. Put
```math
M_z=\int_{I_z}|z-x|^{-5/2}d\nu(x),\qquad
M_w=\int_{I_w}|w-x|^{-5/2}d\nu(x),\qquad
B=\min(1,\beta+M_z+M_w).
\qquad\text{(90)}
```
These quantities are evaluated at actual points, and $B\ge\beta>0$. The integral sizes change by at most fixed factors on the small projection disks by comparability of distances. If $B$ at the center is sufficiently small then on their product
```math
|D|\le C(\beta+M_z+M_w).
\qquad\text{(91)}
```
Indeed in (11) pairs outside both intervals cost $`C D_*=O(\beta)`$ since both $L_a$ are bounded there. For sites in one interval the weighted modulus $`|L_a|\,d\lambda(a)`$ is bounded by $C$ times the integrand with measure in the corresponding $M$, by separation and bounded real positions. Using $`d_*\le1`$, pairs meeting the intervals thus cost $C(M_z+M_w)(1+M_z+M_w)$. This proves (91) with the central quantities, including on continued disks.

### 5.1. Radii and eligibility

Choose $\gamma>0$ so small that disks of radii $10\gamma t,10\gamma u$ have all the local estimates and are in the energy domains. Where $H_z(z)\ne0$ define $r_z$ as the largest $d\le\gamma t$ with
```math
\max_{|\zeta-z|\le d}|H_z(\zeta)-H_z(z)|\le |H_z(z)|/4 .
```
Define $r_w$ the same way with cap $\gamma u$. These positive radii are continuous relative to the projections where defined. Indeed the maximum is continuous in center and radius, and for a nonconstant holomorphic difference strictly increasing by the maximum principle. For a constant function the cap applies, and the strict inequality at every smaller radius still gives continuity. At two points of the same projection within a sufficiently small multiple of the larger radius, their radii and moduli are respectively comparable. To see this, Cauchy estimates on half the larger disk bound the derivative by $C$ times its central modulus divided by the larger radius. The second center has comparable modulus, so integration gives the required oscillation bound on a small fixed fraction of that radius about it. The caps are comparable by the depth bound. These arguments apply with the continued branches up to the real boundary.

On $S_1$ with coordinates in $E_z,E_w$ and $a,H_z,H_w$ nonzero put
```math
A=|a|,\qquad r=\min(r_z,r_w/A),\qquad s=A r .
\qquad\text{(92)}
```
Call such a point eligible when
```math
|G|\le\eta B r,\quad |V|\le\eta B rs,\quad
|J_1|+r|J_1'|+r^2|J_1''|\le\eta B .
\qquad\text{(93)}
```
Here $\eta>0$ will be small and fixed. We will also use limits from these sets on real gaps, by local continuation. All estimates below up to a specified choice of $\eta$ hold uniformly for sufficiently small $\eta$.

At eligible points
```math
|T|\asymp1,\qquad |\mathfrak d_z|\asymp A,\quad
|\mathfrak d_w|\asymp A^{-1},\qquad c h^{3/2}\le A\le C h^{-3/2}.
\qquad\text{(94)}
```
Indeed $T=\tfrac32\kappa+i\beta/(z-w)-G/(2(z-w))$ by (1), bounded away from zero by the window choice and (93). Also $|a b_1|=|1-J_1|\asymp1$. Product differentiation using $F_1=0$ gives
```math
\begin{split}
|L_z|&\le C\eta B rs,\quad |L_w|\le C\eta B r,\\
L_{zz}&=\sqrt{z-w}\,F_{1,z}/2+O(\eta B rs),\\
L_{ww}&=\sqrt{z-w}\,F_{2,w}/2+O(\eta B r).
\end{split}
```
In (83) the first error divided by $A$ is $\le C\eta r^2/\sqrt t$, the second multiplied by $A$ is $\le C\eta s/\sqrt u$. These and the product-rule errors are small against the leading terms by (92). This proves the comparisons, and the size bound from §1 gives the last two inequalities. In particular for each fixed array $H_z,H_w$ are bounded away from zero on the eligible points by (84). Uniform continuity on compact subneighborhoods of the closed projections, $h>0$ and the caps then give positive lower bounds for $r_z,r_w,r,s$ for this array. We will use no uniform rate for those lower bounds.

### 5.2. Estimates on a graph disk

At an eligible point $(z,w)$ take product disks of radii small fixed multiples of $r,s$. All bounds in this paragraph use central quantities. We claim throughout this product
```math
\begin{split}
|L_z|+|F_1|&\le C s,\qquad |L_w|+|F_2|\le C r,\qquad |V|\le C rs,\\
|L_{zz}-\mathfrak d_z|&\le C s/\sqrt t,\qquad
|L_{ww}-\mathfrak d_w|\le C r/\sqrt u .
\end{split}\qquad\text{(95)}
```
For the first coordinate keep $w$ fixed at the central value. By the definition of $r_z$, (84) and (94), $|\mathfrak d_z|\le C A$ on the first disk. Thus the zero $f$ of the extension moves by $\le CA r=Cs$ from its central value by (52). To justify integration on a segment, the locally Lipschitz restriction is absolutely continuous on the compact segment and its derivative there is bounded almost everywhere by the upper local slope. At the center $|f(z)-w|\le C\eta B rs$ by (52). So (51) gives $|L_z|\le Cs$ and $|L_{zz}-\mathfrak d_z|\le C s/\sqrt t$ with the second argument fixed, using agreement on $E_w^+$. To vary that argument inside its disk integrate the actual $L_{zw}$ and $L_{zzw}$ from (50) along the segment. This step does not assert equality of the extension and the actual derivative off $E_w^+$. In the reverse direction use $|\mathfrak d_w|\le C/A$ on the second disk, the initial bound $|L_w|\le C\eta B r$, and vary by $C s/A=C r$ before integrating the actual $L_{wz},L_{wwz}$ along the first segment. This proves both pairs of $L$ estimates. Integrating $L_z,L_w$ from the center now yields $|L|\le C rs$, and division by $\sqrt{z-w}$ and the product rule give the remaining estimates.

By (1), (95) and separation, on the product
```math
|T|\asymp1,\quad
F_{1,z}=2\mathfrak d_z/\sqrt{z-w}+O(s/\sqrt t),\quad
F_{2,w}=2\mathfrak d_w/\sqrt{z-w}+O(r/\sqrt u).
\qquad\text{(96)}
```
The errors relative to $A,1/A$ are at most $C r/\sqrt t,C s/\sqrt u$, respectively. We can decrease $\gamma$ to make them small. In scaled coordinates $\zeta=(z'-z)/r,\ \omega=(w'-w)/s$ the function $F_1(z',w')/s$ is uniformly bounded on a fixed bidisk, is zero at zero, and has $\omega$ derivative bounded below in modulus there at the center. The ratio of the two central derivatives has modulus one. By Cauchy estimates we may take a fixed smaller bidisk so the differential differs as little as desired from the central one. On a fixed small $\omega$ circle, for $|\zeta|$ sufficiently smaller, the linear $\omega$ term dominates the linear $\zeta$ term and the quadratic remainder. Rouché gives just one graph there. Its derivative differs by at most $1/4$ from its central unit slope by the differential bound. Integration on segments gives upper and lower Lipschitz bounds in the scaled coordinates, and comparison with the central linear function on a smaller $\zeta$ circle gives by Rouché that the image covers a fixed disk in $\omega$. Thus both projections are injective there, and there is uniqueness in a fixed smaller product around the center. We use such graphs also on portions continued beyond the original half-planes.

On a fixed smaller graph disk we have
```math
|G|\le C B r,\quad |V|\le C B rs,\quad
|J_1|+r|J_1'|+r^2|J_1''|+r^3|J_1'''|\le C B .
\qquad\text{(97)}
```
If $B$ is bounded below, (95), (96) and Cauchy's estimate for $G$ and then $J_1=G'/T$ suffice. Otherwise (91), (98) and $|T|\asymp1$ give $|G'|\le C(B+|G|)$, since $S=2(T-\kappa)$ is bounded. Integration over segments of length $O(r)$ with initial size $\eta B r$ gives $|G|\le C B r$ by the integral inequality in §4.2. Integrate $V'=aG/2$ with slope bounded by $C A$, then use Cauchy on smaller disks for the derivative bounds as before.

### 5.3. Uniqueness for nearby projections

For some fixed $\sigma>0$, two eligible points whose first coordinates differ by at most $\sigma\max(r_1,r_2)$ are on a common graph as above and have comparable $r,s,B$ respectively. The corresponding assertion holds in the second coordinate with the $s$ radii. In fact let $r_1\ge r_2$ in the first case. By the oscillation bound $|H_z(z_1)|\asymp|H_z(z_2)|$, so $A_1\asymp A_2$ and $s_2\le C s_1$. Integrating $L_{zz}$ from $(z_1,w_1)$ using (95), (94) and the radius bound gives
```math
|L_z(z_2,w_1)|\le C(\sigma+\eta)s_1,\qquad
|L_z(z_2,w_2)|\le C\eta s_2 .
```
Both opposite arguments belong to the fixed extension set. The lower Lipschitz bound from (51) gives $|w_2-w_1|\le C(\sigma+\eta)s_1$. Choose $\sigma,\eta$ small enough to put both points on the same uniqueness graph. In the other case start with $s_1\ge s_2$. Comparing $H_w$ gives $A_1\asymp A_2$, $r_2\le C r_1$, and integration of $L_{ww}$ gives $|L_w(z_1,w_2)|\le C(\sigma+\eta)r_1$ while $|L_w(z_2,w_2)|\le C\eta r_2$. Now the reverse extension bounds $|z_2-z_1|$ by $C(\sigma+\eta)r_1$. In either case both projection distances are small multiples of the corresponding first point's radii. The single-variable comparison in §5.1 applied in both variables gives comparability in (92), and distance comparability to sites gives comparability in (90). Once on the same graph the two distances divided by $r_1,s_1$ are comparable by the segment estimate of §5.2.

## 6. Packing the eligible graphs

### 6.1. An energy alternative

For some $C_1>1$, $c_1,\delta_1>0$ and sufficiently small fixed $\eta>0$, every eligible point at every late index satisfies either
```math
r\ge c_1 t\quad\text{or}\quad s\ge c_1 u,
\qquad\text{(99)}
```
or at least one of
```math
\begin{aligned}
\mu_z(B(z,C_1r)\setminus B(q,\delta_1 r))&\ge c_1\quad\text{for every }q\in\mathbb C,\\
\mu_w(B(w,C_1s)\setminus B(q,\delta_1 s))&\ge c_1\quad\text{for every }q\in\mathbb C .
\end{aligned}\qquad\text{(100)}
```
We prove this by contradiction. If no such choices work, we can take $\eta\downarrow0,C_1\to\infty,c_1,\delta_1\downarrow0$ and successively later failing points. Then $r/t,s/u\to0$. In **each** rescaled plane $\zeta=(z'-z)/r$, $\omega=(w'-w)/s$, the energy on every fixed disk outside one disk of radius tending to zero tends to zero. This follows by choosing a failing $q$ separately in each inequality of (100). Pass to limits of their rescaled centers in the extended plane. Each fixed disk is eventually inside the rescaled energy domain because $r/t,s/u\to0$. There the measures are comparable to the projective energies for the holomorphic vectors with constant parameters $t,u$ composed with the rescaling, by diagonal comparison. The squared derivative factor in composition exactly accounts for the area change.

We give the compactness argument for these projective maps. A nonzero vector represents a complex line. The speed of the map to lines is $\sqrt{\mathcal E(Q)}$, in the following precise sense. Along a path use $Q/|Q|$ and adjust its phase continuously so its derivative has zero component parallel to itself. This is possible by integrating the negative of the imaginary parallel coefficient, the real component already being zero. The remaining derivative has norm $\sqrt{\mathcal E(Q)}$ times the path speed by the minimum formula of §1.4. Hence path lengths in this metric smaller than $1/4$ keep a unit representative within $1/4$ of its initial unit representative after the phase adjustment. After a unitary change taking the initial line to the first axis the ratios of all other coordinates to the first are therefore bounded there. These ratios are holomorphic where the first coordinate is nonzero.

Consider a closed disk avoiding the limiting exceptional point. If speeds were unbounded on a smaller concentric disk, maximize speed times distance to the outer circle. This product then tends to infinity along a subsequence. At the maximum rescale lengths by the reciprocal of the speed there. The unit disk now has speeds $\le2$ for large indices, since the original distance to the circle is at least halved there, and central speed one. On a fixed smaller disk the preceding path estimate gives one bounded affine chart after a unitary change for each index. Bounded holomorphic functions on a domain have subsequences converging uniformly on compact subsets with derivatives, by Cauchy estimates, equicontinuity and diagonal compactness. Apply this to the ratios. The limit has central speed one, impossible since the rescaled energies have integrals tending to zero and the speeds converge on compact subsets by the formula in §1.4. Thus speeds are locally bounded. With these bounds the same chart argument gives subsequential local convergence with derivatives, taking convergent initial lines by compactness of the unit sphere modulo phase and using a fixed chart near each limit. A countable exhaustion and diagonal subsequence give a holomorphic limit on the plane off the exceptional point (the whole plane if the point escaped). It has zero speed everywhere there, so is constant by connectedness. Do this in both projections simultaneously.

### 6.2. What a constant projective limit permits

In the first projection write
```math
U_1(\zeta)=H_z(z+r\zeta)/H_z(z),\qquad p=U_1'/U_1,\qquad L_0=t/r\to\infty .
```
Use $\widetilde U_1,q$ and $u/s$ in the other projection. These are sequences. On the closed unit disk $|U_1-1|\le1/4$. Pass to a locally uniform limit $U_\infty$ on the open unit disk, nonzero there with value one at zero, and likewise in the other projection. Here primes in the rescaled plane are derivatives in $\zeta$. After division by the square of the central value the first vector is
```math
\left(h^{20}/H_z(z)^2,\ U_1^2,\ L_0 U_1 U_1',\
L_0^2(U_1')^2,\ L_0^2 U_1 U_1''\right).
\qquad\text{(101)}
```
The first entry tends to zero by (84), (94), while the second is bounded away from zero on the unit disk. Testing at an interior point away from the exceptional point shows that the constant projective limit has first entry zero. The third entry squared equals the second times the fourth. We list the exhaustive possibilities, writing $p_\infty=U_\infty'/U_\infty$ on the open unit disk.

* If the second limiting coordinate is nonzero, divide the third by the second. This bounds $L_0 p$ on compact subsets off the exceptional point, so $p\to0$ there and $p_\infty=0$.
* If the second is zero and the fourth is nonzero, $U_1'$ is eventually nonzero on each compact subdomain off the point. The holomorphic functions $U_1/U_1'$ there have derivatives $1-U_1 U_1''/(U_1')^2$ tending to a finite constant $m$ by the fifth-to-fourth ratio. Pass to a limit of their values at one base point in the extended plane. Integrating along paths gives either divergence in modulus uniformly on compact subsets or convergence there to $m\zeta+b_0$. Indeed a compact set is covered by finitely many disks connected to the base point by fixed paths within the punctured plane, giving uniform bounds on path lengths. Divergence gives $p\to0$. The affine limit in the finite case cannot vanish identically, since $p$ is bounded on compact subsets of the open unit disk. Its reciprocal agrees with $p_\infty$ wherever defined on that disk by convergence, so it has no pole there, even at the exceptional point. If $m\ne0$, integrate $p$ on a circle surrounding the unique zero of the affine function and missing the exceptional point on its circumference. There $p$ converges uniformly to the reciprocal. The argument principle states that $(2\pi i)^{-1}\int g'/g$ on a positively oriented circle counts zeros with multiplicity inside for a function holomorphic on the closed disk and nonzero on the circle. It applies to $U_1$, which for late indices is holomorphic on the entire enclosed disk. The integral divided by $2\pi i$ tends to $1/m$, hence $1/m$ is a positive integer. If $m=0$ the reciprocal is constant nonzero. In both finite cases
```math
p_\infty(0)\ne0,\qquad
p_\infty'(0)/p_\infty(0)^2=-m\in(-\infty,0].
\qquad\text{(102)}
```
* If the second and fourth are zero, the fifth is nonzero. Thus $U_1 U_1''$ is eventually nonzero on compact subdomains off the point and $(U_1')^2/(U_1 U_1'')\to0$. Since $U_1''/U_1=p'+p^2$, this gives $|p|^2\le o(1)|p'|$ uniformly there by absorption. On a closed disk off the point maximize boundary distance times $|p|$. At a positive maximum with distance $d$ the modulus on the half-distance disk is at most twice the maximizing modulus. Cauchy gives $|p'|\le4|p|/d$ at its center. Therefore the maximum product tends to zero, proving $p\to0$ on compact subsets off the point.

Whenever $p_\infty=0$, we have proved $p\to0$ off the exceptional point on every compact subset of the plane. Choose a circle centered at zero of radius greater than one missing that point on the circle. The argument principle applied there shows $U_1$ has no interior zeros eventually since the zero counts tend to zero. Hence $p$ is holomorphic inside and tends uniformly to zero on the closed unit disk by the maximum principle. Integration from zero, with $U_1(0)=1$, gives $U_1\to1$ uniformly on that **closed** disk. The same alternatives hold for $q$. At least one limiting logarithmic derivative is nonzero. In fact on a subsequence either $r=r_z$ always or $s=r_w$ always. In that projection the radius is strictly below its cap eventually since $r/t,s/u\to0$. Continuity and maximality then force normalized maximum deviation exactly $1/4$ on the closed unit disk, excluding convergence to one.

### 6.3. The inverse relation rules out the failure

Here $r,s\to0$. On the fixed smaller rescaled product of §5.2, the relative errors in (96) tend to zero since $r/\sqrt t,s/\sqrt u\to0$. The corrections in (84) have oscillations tending to zero there. By (1), (95), separation and compactness of the centers, $T$ tends on this product to a nonzero constant after subselection. Also $\sqrt{z'-w'}$ tends to a nonzero constant. Thus if $A$ is the central slope modulus, on this product
```math
\frac{a(z',w')}{A}\longrightarrow a_0 U_\infty(\zeta),\qquad
A b_1(z',w')\longrightarrow a_0^{-1}\widetilde U_\infty(\omega)
```
where the ratios defining $a,b_1$ are used off the graph too. Indeed divide the approximations in (96) by their central values and use (84). The constants follow by extracting the central phase $|a_0|=1$ and using $1-a b_1\to0$ centrally. These convergences hold with derivatives on smaller products by holomorphicity of the actual ratios and Cauchy's formula.

The rescaled graph converges on a small disk to $\omega=f_\infty(\zeta)$, with $f_\infty(0)=0$ and $f_\infty'=a_0 U_\infty$, by the scaled slope equation $d\omega/d\zeta=a/A$ and the uniform graph bounds. By (93) with $\eta\to0$ the function
```math
1-U_\infty(\zeta)\widetilde U_\infty(f_\infty(\zeta))
```
has value, first derivative and second derivative zero at zero. Take the first and second logarithmic derivatives of the product there. With all quantities on the next line evaluated at zero,
```math
p_\infty+a_0 q_\infty=0,\qquad
p_\infty'+a_0^2 q_\infty'+a_0 p_\infty q_\infty=0,
```
since $f_\infty''(0)=a_0 p_\infty(0)$. By (102) and maximality at least one value is nonzero, and then both are. Dividing the second equation by $p_\infty^2=a_0^2q_\infty^2$ gives
```math
p_\infty'/p_\infty^2+q_\infty'/q_\infty^2=1 .
```
Both summands are real nonpositive by (102). The contradiction proves (99)–(100).

### 6.4. Counting disks with the alternative

Choose from eligible points disjoint first disks of radii $\lambda_1 r$, for a sufficiently small fixed $\lambda_1>0$, by the dyadic selection of §1.4. There are only finitely many for each array because of the positive lower bounds in §5.1 and bounded windows. Their fivefold disks cover the first coordinates of eligible points. If $`10\lambda_1<\sigma`$ and is sufficiently small for the graphs of §5.2, §5.3 puts the actual eligible points in those disks on the selected graphs. The second disks of radii $\lambda_2 s$ are also disjoint when $\lambda_2$ is sufficiently small compared with $\lambda_1$. Otherwise §5.3 applied in the second projection puts the two centers on a common graph with comparable scales, and its inverse gives first distance $\le C\lambda_2\max(r_1,r_2)$, contradicting disjointness in the first projection.

For (99) integrate $(h+|\Im\zeta|)^{-2}$ on the disjoint disks in the large-radius projection. Each such disk costs at least a fixed positive amount, since the denominator scale there is comparable to the center's and the radius at least a fixed multiple of it. On the bounded window enlargement the total is $O(1/h)$ by vertical integration.

For centers charged by the first inequality of (100) take a dyadic side length between $16C_1r$ and $32C_1r$. In the Cartesian products of the two nested grids of §4.1, one of the four grids has a square of this side containing $B(z,C_1r)$, since its horizontal and vertical diameters are below one third of the side. Each square can occur only boundedly often, by the disjoint first disks of comparable radii and area. Fix an integer gap $g$ so large that each of the $4^g$ descendants $g$ generations down has diameter $`<\delta_1 r`$. Remove the one of maximal $\mu_z$ mass. It fits in a disk of radius $\delta_1 r$ about some $q$, so the other descendants together carry at least $c_1$ by (100). Thus at least two descendants have mass $\ge m_1=c_1/4^g$.

For each grid split levels modulo $g$. In each class retain all squares of mass $\ge m_1$ between the largest charged level and the smallest descendant level used, with parent at the next larger level in that class. This is a finite forest since mass is finite, squares at any level are disjoint, and every intervening ancestor has at least the descendant mass. Leaves are disjoint across levels by nesting and have mass $\ge m_1$. There are at most $\mu_z(\mathbb C)/m_1$ leaves, and the number of nodes with two or more children is at most the number of leaves by counting edges. Every charged square branches. Equation (86) therefore gives $O(1/h)$ such centers. The second projection uses $s,\lambda_2,\mu_w$ with the same proof. This proves a covering by $O(1/h)$ graphs for any sufficiently small fixed choice of $\lambda_1$. In the local $z$ area, counted on the surface, it also gives
```math
\int_{\text{eligible set}}\frac{dA(z)}{r^2}\le C/h ,
\qquad\text{(106)}
```
since each graph projects injectively onto a disk of area $O(r_{\rm center}^2)$ and all eligible points covered there have comparable radii by §5.3.

## 7. Excluding the real boundaries and the rectangle walls

We need the exclusion for limits of eligible points in the allowed box, with $P_0$ bounded above by a fixed number below one. The eligibility inequalities and (94) persist at any such limit for a fixed array, even on real gaps. In fact all site distances are $\ge h$, the coordinate closures are compact, $T$ stays away from zero, and $a,H_z,H_w$ and the radii stay nonzero by (94) and §5.1. Local analytic continuations therefore give all derivatives there. On a rectangle wall the side penalties exclude the parts at depths $\le e s_\tau$ by their explicit disk bounds even for limits. On the remainder (47) or its reverse applies. On real boundaries the real signs of §4.4 apply. This argument uses no continuity of an infinite sum of penalties on the axis.

In the first projection the sign contradicts $F_1=0$. In the second it gives
```math
\beta/2+\kappa\Im z\le |G|\le\eta B r\le\eta B\gamma(h+\Im z).
\qquad\text{(103)}
```
If no small fixed $\eta$ excluded all such points for late indices, take $\eta\to0$ along a failing sequence with index tending to infinity. Bounded depths and $B\le1$ force $\beta\to0$, so $\kappa\to1$. Moving the $\eta B\gamma\Im z$ term to the left now gives $\beta+\Im z=o(Bh)$. In the second coordinate either the depth is zero or it is $\le5s_\tau\le C\beta^{(3/2)(97/100)}$ by (65). The exponent exceeds one, so
```math
\beta+\Im z=o(Bh),\qquad |\Im w|=o(h).
\qquad\text{(104)}
```
We give the remaining phase argument since $\beta$ can be arbitrarily small compared to $h$.

Pass to a limiting real pair in the separated windows. Put $M=M_z+M_w$ at the sequence points. Since all distances to sites are $\ge h$, the arguments of $z-x$ and $w-x$ at every real site $x$ differ by $o(1)$ uniformly from their respective one-sided real boundary arguments. Indeed the ratios of depths to these distances tend uniformly to zero by (104). Consider
```math
F_{1,z}=\tfrac32\int(z-x)^{-5/2}(w-x)^{-1/2}\,d\nu(x),\qquad
F_{2,w}=\tfrac32\int(z-x)^{-1/2}(w-x)^{-5/2}\,d\nu(x).
```
At a negative real difference the upper powers $-1/2,-5/2$ both give phase $-i$ and the lower ones phase $i$. Thus the summands in both integrals have phase within $o(1)$ of 1 outside the interval between the abscissas, and of $i$ between them if $\Re z>\Re w$, of $-i$ in the opposite ordering. Projection on the common quadrant bisector bounds each absolute sum by a fixed multiple of the modulus of its integral. Each absolute sum has a positive lower bound from a small fixed neighborhood of the limiting atom, by compactification including infinity. The product of the moduli is $|T|^2|1-J_1|$, bounded by (93)–(94). Therefore both absolute sums are bounded above. Separation and boundedness of the windows imply $M=O(1)$.

The local contributions to the two forces from $I_z\cup I_w$ tend to zero. The masses are $O(\beta)$ by §4.2, and the singular powers are at worst $-3/2$ in just one argument, so Hölder with the bounded $M$ suffices. Compensators there are bounded times the masses. Outside these intervals the kernels converge continuously near the limiting pair including at infinity, with no limiting mass at the interval boundaries. Since $F_1=0$ and $G\to0$, this proves the limiting pair lies on the single-atom common graph. Explicitly (1) gives $S=1$ for the limiting atom by separation. For finite $p$ both windows are on the same side of it, so $(z-p)(w-p)=1+p^2$ in the limit. For $p=\infty$ the force gives $w=-z$.

The two pure derivative integrals restricted to the complement of the intervals now tend to strictly positive reals whose product is $9/4$. For finite $p$ multiply the two single-atom derivatives, giving $(9/4)(1+p^2)^3/((z-p)(w-p))^3$ at the limiting pair. For infinity each is $3/2$. Also $T\to3/2$ by (1) and $J_1\to0$. Any subsequential limits of the contributions from the intervals are in the closed quadrant described above. Adding a nonzero such number to a positive real strictly increases its modulus, since the squared modulus increases by the squared norm of the added number plus a nonnegative cross term. The limiting product modulus is unchanged. Hence both local contributions tend to zero. The bisector bound implies $M\to0$.

Now $B=\beta+M$ eventually and (104) implies $\beta=o(B)$, hence $B\sim M$ and $\beta=o(M)$. We claim
```math
|D|\ge c M .
\qquad\text{(107)}
```
In (11) pairs outside $I_z\cup I_w$ contribute $O(\beta)$ and those both inside contribute $O(M^2)$ by the bounds used for (91). For the cross terms restrict the outside variable to a small fixed neighborhood of the limiting atom disjoint from the intervals and the segment between the windows. Its kernel $L_a$ has modulus bounded above and below, including near infinity, and phase uniformly $o(1)$ from 1 by the boundary arguments for $-5/2$ in both variables. Its chordal distance to every inside site is bounded below and the neighborhood has mass tending to one. The inside kernel has phase within $o(1)$ of 1 or of the same $i$ or $-i$ as before. Its weighted modulus is comparable to the corresponding integrand of $M_z$ or $M_w$, including the measure. Projection on the bisector gives a lower bound $cM$ for this restricted cross sum. The rest of the outside variables have bounded kernels by the margins and mass tending to zero, giving $o(M)$. This proves (107). But $S-\kappa=(2i\beta-G)/(z-w)=o(M)$ by (93), $T^2J_1=o(M)$ and $|y|=|z-w|/2$ is bounded below. Equation (98) yields $D=o(M)$, a contradiction.

Thus for sufficiently small fixed $\eta$ and all sufficiently late indices no such limits reach these boundaries. Decrease $\eta$ to meet all requirements in §§5–7, which is legitimate since each eligible set only decreases. In particular, for each fixed late array, the closure of the eligible portion of the allowed box with $P_0\le1-\epsilon$ for any fixed $\epsilon>0$ is separated from the real boundaries and rectangle walls whenever approached from that portion. This follows by compactness and the fixed-array bounds at the start of the section.

## 8. A smooth deficit on the curve and Green's identity

### 8.1. The open set and smoothing on individual sheets

Set
```math
U_0=U_*-P_0-\epsilon_{**},\qquad \epsilon_{**}=c_*\delta/8 .
```
This continuous function is subharmonic on $S_1$. On the central graph $|Z|\le r_0$ we have $U=0$ for small $\delta$, the added competitor is positive, $`U_0\ge c_*\delta/2`$, and $`\Delta_Z U_0=4\epsilon_*`$. Let $\mathcal O$ be the open part of $S_1$ where $U_0>0$ with the closed rectangles removed in either coordinate. They miss the whole compact tube. Outside the tube replacement ($`|Z|<r_*`$ on its graph), $\mathcal O$ lies in the allowed box and $`P_0<1-\epsilon_{**}`$, since $`U_*=U`$ there and $U$ vanishes in a collar of the box boundary.

We construct a smooth function $E\le0$ on $\mathcal O$ such that
```math
E\le-ck\ \text{on the central disk},\qquad
\int_{\mathcal O}(\Delta E)_-\,dA\le C/h .
\qquad\text{(105)}
```
Here the negative part is the magnitude where negative, zero elsewhere. The measure $`\Delta E\,dA`$ is invariant under holomorphic coordinate changes by the chain rule and area change. We use $z$ as a local coordinate, counting area on each sheet separately.

First smooth the three scales of (90), (92) in the eligible part of the box. Use the finite covering of §6.4, decreasing $\lambda_1$ at the time of selection so that the tenfold disks are compactly inside the available local graph disks, with $`10\lambda_1<\sigma`$. For a center indexed by $j$ use a nonnegative smooth bump $\theta_j$ equal to one for $|z-z_j|\le5\lambda_1 r_j$ and zero for $|z-z_j|\ge10\lambda_1 r_j$, bounded by one, rescaled from a fixed bump. Use it **only on the selected local graph**, restricting to $S_1$ where that graph is in the open half-planes, and put it zero on all other sheets. This is smooth on $S_1$. Indeed the graph is open there on its patch by implicit uniqueness, and any limit in $S_1$ of points in its support is still on the graph by continuity on the larger disk, with $T\ne0$. Thus no relative boundary of that patch can carry a nonzero transition. This reasoning permits portions of the continued disk outside the half-planes.

On the open set $\Theta=\sum_j\theta_j>0$ put, for $d=r,s,B$,
```math
\log\widehat d=\sum_j(\theta_j/\Theta)\log d_j
```
using the central values $d_j$. On eligible points $\Theta\ge1$ by the fivefold covering and §5.3. Any active center there has $r_j,s_j,B_j$ comparable to $r,s,B$ by §5.3. This includes bumps whose supports touch that point. Only boundedly many occur, since the disjoint $\lambda_1 r_j$ disks have comparable size and are within $C r$ of the point. Hence real derivatives of order one and two of $\theta_j/\Theta$ there are bounded by $C/r,C/r^2$ by the quotient rule. When differentiating the average subtract the log of one active central value since the weights sum to one. All remaining active differences are bounded. This gives
```math
\widehat d\asymp d,\qquad
|\nabla\log\widehat d|\le C/r,\qquad
|\nabla^2\log\widehat d|\le C/r^2\quad(d=r,s,B).
\qquad\text{(108)}
```
The construction is smooth in an open neighborhood of the eligible set on $S_1$, with these estimates needed only at eligible points. At points of $\mathcal O$ in the allowed box, strict eligibility (all three inequalities strict and defining quantities nonzero) is open relative to that region. In fact the coordinate restrictions there already hold on an open neighborhood from the strict box, penalty and deletion conditions, and the radii are continuous on the projections.

### 8.2. Joining to the central graph

On the tube graph through $|Z|\le r_a$ prescribe $\widehat r=\widehat s=1,\ \widehat B=\beta$. Between $r_a$ and $r_b$ interpolate the **logarithms** to the just-constructed averages with a fixed smooth function of $|Z|$ equal to zero near $r_a$ and one near $r_b$ (the function is the weight of the box averages). Beyond this use the box rule. The prescription is local to this graph. We justify it everywhere that the transition meets $\mathcal O$.

In the fixed portion $`r_*\le |Z|\le r_c`$ of this graph, all points of $\mathcal O$ satisfy the allowed box restrictions because $`U_*=U`$. Depths of both coordinates are bounded below there by a fixed positive number by compactness of the tube. The slope $a$ tends uniformly to the nonzero derivative of the limiting fractional linear graph and $b_1$ to its reciprocal, by (20) and the common graph identities. By (81), $V,F_1,F_2$ are uniformly small there. The product rules for $L$ in §5.1 and (83) therefore imply that both $\mathfrak d$ values are bounded below in modulus, since $F_{1,z},F_{2,w}$ are and $z-w$ stays separated from zero. Thus $H_z,H_w$ are bounded below by (84). They have uniformly bounded derivatives on smaller disks of fixed positive radii by §1 and Cauchy's estimates. Consequently $r,s$ are bounded below. We have $B\asymp\beta$ there, trivially if $\beta_0>0$ and by the local $O(\beta)$ mass bound of §4.2 and the depths otherwise. Equation (81) now gives strict eligibility uniformly for large indices. This applies up to limits within this part approached from $\mathcal O$.

It follows that interpolation has bounded differences of the two sets of logarithms, including $\log\widehat B-\log\beta$. It preserves (108) up to constants there since $r\asymp1$ and the cutoff has bounded derivatives in $z$. The tube prescription is thus smooth across its radial change within $\mathcal O$. There are no points of $S_1$ on the lateral wall in the entire range, and the interpolation is finished strictly before the end of the continued tube. Hence there is no further interface with the other sheets. In particular the central prescription applies even where the inner tube intersects the box, independently of eligibility there.

### 8.3. Defining $E$ and verifying its support

On the inner tube graph, the transition, and the strictly eligible part of $\mathcal O$ elsewhere, use the weights from §§8.1–8.2 to define
```math
P_*=\frac12\log\left(e^{-2k}+\widehat B^{-2}\left[
\frac{|G|^2}{\widehat r^2}+
\frac{|V|^2}{\widehat r^2\widehat s^2}+
|J_1|^2+\widehat r^2|J_1'|^2+\widehat r^4|J_1''|^2
\right]\right).
```
Choose a smooth function $\chi$ with $\chi=0$ for $v\ge-K$, $0\le\chi'\le1$ and $\chi'=1$ for $v\le-K-1$. For example integrate a smooth decreasing cutoff for $\chi'$ backwards from $-K$ with value zero there. Set $`E=\chi(P_*)`$ in the indicated region and $E=0$ on the rest of $\mathcal O$. Then $E\le0$.

Choose $K$ large and fixed so that in the box where (108) applies, $`P_*\le-K`$ implies all the bounds in (93) with $\eta/2$. Indeed each of the five weighted absolute values before squaring is $\le e^{-K}$, and (108) gives a fixed comparison for each term, including the sum of the last three. This implication is used only where eligibility is already known. Suppose points with $`P_*\le-K`$ in the strict box prescription tend to a point of $\mathcal O$ at its relative edge away from the central prescription. By (94), (84) and the fixed-array positive bounds of §5.1 no defining derivative or radius needed for eligibility degenerates there. The coordinate limit belongs to $E_z,E_w$ and is still in the allowed box, since outside the central replacement $U_0>0$ forces the strict box and penalty conditions. Thus by continuity the stronger inequalities persist there, putting the limit strictly inside the eligible region. This contradicts its being an edge. At the tube change the formulas are already smooth on an open overlap by §8.2. Therefore at every other edge point in $\mathcal O$ there is a neighborhood with $E=0$ and the extension is smooth. No differentiability of the original radii is used.

Moreover the support of $E$ in $\mathcal O$ has compact closure in $S_1$, allowed to meet $U_0=0$, but disjoint from the rectangle walls and the real boundaries. For the tube this follows from its compact graph strictly inside the product and away from the rectangles. For the box take any sequence of nonzero values. Its coordinates are bounded in the fixed windows, and it is eligible with $`P_0<1-\epsilon_{**}`$. Any subsequential coordinate limit avoids the real boundaries and walls by §7. The kernels are regular at the limit and $F_1=0$, $|T|\ge c$ by (94), placing the limit in $S_1$. These arguments also cover sequences in the relative support by approximating each point by a nonzero value. In particular any such limit with $U_0>0$ is in $\mathcal O$.

### 8.4. Laplacian estimates and the contradiction

On the compact central graph up to the transition the weights are constant in position. By (81) we have $`P_*\le-ck`$ for late indices, decreasing $c$ if necessary. Hence $E\le-c'k$ on the central disk and $\chi'=1$ throughout that part of the graph. There $`P_*`$ is subharmonic as the logarithm of the norm of a nonvanishing holomorphic vector by §1.4.

On the box prescription including the transition, $`\Delta P_*\ge-C/r^2`$. In detail, away from zeros of individual nonidentically zero summands write the positive terms inside the log as $e^{v_j}$. The $v_j$ are constants or logarithms of squared moduli of holomorphic functions plus linear combinations of the smooth log weights. Thus $\Delta v_j\ge-C/r^2$ by (108). With $\pi_j=e^{v_j}/\sum e^{v_l}$,
```math
2\Delta P_*=\sum_j\pi_j\Delta v_j+
\sum_j\pi_j|\nabla v_j|^2-\left|\sum_j\pi_j\nabla v_j\right|^2 .
```
The last two terms have nonnegative sum by the square inequality. Omit identically zero terms locally. Remaining zeros are isolated, so the inequality extends to them by smoothness, continuity of $r$ and the strictly positive term $e^{-2k}$.

In the transition range of $\chi'$ the argument of the logarithm is at least $e^{-2K-2}$. Each complex quantity whose squared modulus enters it has modulus bounded by $C$ and real gradient bounded by $C/r$. For the weights use (108). For $G,V$ use (97), $G'=TJ_1$ and $V'=aG/2$, with $|a|=s/r$ at the evaluation point. For $J_1,J_1',J_1''$ use (97) through the third derivative. This proves $`|\nabla P_*|\le C_K/r`$ there. Therefore
```math
\Delta E=\chi'(P_*)\Delta P_*+\chi''(P_*)|\nabla P_*|^2\ge-C_K/r^2
```
throughout the box prescription. Off the smooth support there is no cost. Integration using (106), with bounded area and $r\asymp1$ also on the interpolation region, proves (105).

Finally choose $`0<d<c_*\delta/4`$ and let $U_d=(U_0-d)_+$. This is continuous subharmonic and $0\le U_d\le1$. Its support intersects the support of $E$ in a compact subset of $\mathcal O$, because any limit of such an intersection has $U_0\ge d$ and the support properties of §8.3. Green's identity in distributional form gives
```math
-C/h\ \le\ \int_{\mathcal O} U_d\,\Delta E\,dA
=\int_{\mathcal O} E\,d(\Delta U_d)
\ \le\ -c' k .
```
For the equality multiply $E$ by a smooth compactly supported cutoff equal to one on a neighborhood of the compact intersection, obtained by finitely many coordinate bumps. This changes neither integral, since derivatives of a function or distribution are supported in its closed support. For the resulting smooth test the equality is the definition of distributional Laplacian in conformal charts, patched by a partition of unity. The first inequality uses (105). For the last, $\Delta U_d$ is a positive distribution, $E\le0$, and on the central $Z$ disk we have $U_0>d$, $`\Delta_Z U_d=4\epsilon_*`$ and $E\le-ck$. That fixed disk alone gives the asserted bound. In fact only positivity on smooth tests is needed for this use of $\Delta U_d$. One may insert a nonnegative smooth bump $\theta\le1$ of positive area supported in that disk. Taking the compact cutoff between zero and one, the resulting test function is bounded above by $-ck\theta$ for some $c>0$ and hence its pairing is at most $`-4ck\epsilon_*\int\theta\,dA(Z)`$. Thus the measure notation here can equivalently be read as distributional pairing.

This contradicts $1/h=o(k)$ in (82). All constants after subselection were fixed along a single sequence with diverging count divided by $n$, which excludes such a sequence and yields an absolute bound. The proof used distinct zeros in Blaschke division and imposed no simplicity condition. Since it bounds every finite selection, it proves the theorem. $\square$
