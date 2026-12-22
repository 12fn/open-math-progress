# Proofs of Theorems A and B

> *Written by an AI agent and read by one AI referee, who found no mathematical error and asked for small additions. Those are marked "referee" below. A second AI referee recomputed the main numbers and agreed. No human has reviewed this. The proofs of the explicit periodic orbits are in [orbits.md](orbits.md).*

We use the species and rate numbering in [Conradi, Mincheva and Shiu (CMS), arXiv:1809.02886v2](https://arxiv.org/pdf/1809.02886), especially Table 3 and (1)–(4). The questions quoted in [README.md](README.md) are in §6 of that paper. All terminating decimals in this proof are rationals.

**Theorem A.** There are positive rates and totals for which the unique steady state is locally exponentially stable relative to its class, and a nonconstant unstable periodic orbit lies entirely in the positive part of the same class.

**Theorem B.** With the rates of CMS Table 1, fix
```math
P=2063/450,\qquad S=6029/225.
```
There is a finite $`K_0>0`$ such that for every kinase total $`K>K_0`$ the unique steady state has a reduced eigenvalue with positive real part and is unstable. One may take $`K_0=11.7`$. An exact Sturm count (referee) shows that the steady state changes from stable to unstable exactly once, at $`K=11.69663268941954\ldots`$ The proof below gives a $`K_0`$ without a value. The Sturm count is in [checks/steady_states.py](checks/steady_states.py).

## 1. Common setup

Write $`K,P,S`$ for the three totals, $`k=x_2,\ f=x_6`$ for free enzymes, and use coordinates
$`y=(x_1,x_3,x_4,x_5,x_7,x_9)`$. The affine lift to the class (4) inserts
```math
x_2=K-x_3-x_4,\quad x_6=P-x_7-x_9,\quad x_8=S-\sum_{j=1}^6 y_j .
```
Write $`L`$ for its linear part. In particular the omitted substrate species $`x_8`$ varies by minus the sum of **all six** coordinate variations. The reduced field consists of rows $`1,3,4,5,7,9`$ of (2) after the substitution. Those rows determine the full vector field since the three totals are conserved. Thus an interior steady state has an open six-dimensional neighborhood in these coordinates. All linearizations and stability conclusions below are relative to this class.

For clarity, uniqueness also follows directly. At a nonnegative steady state the retained rows give
```math
q=k_3x_3=k_4x_4=k_7x_7=k_{10}x_9,\quad
 k_1 x_1 k=(k_2+k_3)x_3,\quad
 k_5 x_5 f=(k_6+k_7)x_7,\quad
 k_8 x_8 f=(k_9+k_{10})x_9.
```
Conversely these identities suffice. If $`q=0`$, all complexes vanish and both free enzymes are positive, forcing $`S=0`$. Thus $`q,k,f>0`$. Put
```math
A=1/k_3+1/k_4,\quad D=1/k_7+1/k_{10},\quad
 U=(k_2+k_3)/(k_1 k_3),\quad
 V=(k_6+k_7)/(k_5 k_7)+(k_9+k_{10})/(k_8 k_{10}).
```
Then $`k=K-Aq,\ f=P-Dq`$ and
```math
S=(A+D)q+Uq/(K-Aq)+Vq/(P-Dq).
```
On $`0<q<\min(K/A,P/D)`$ the right side increases strictly from zero to infinity. This proves existence, uniqueness and positivity, consistently with CMS Proposition 3.1 and the work of Suwanmajo and Krishnan.

## 2. The subcritical crossing

Take $`t=1/u>0`$, with rates and steady concentrations
```math
\kappa(t)=(300t,1,1/2,1/10,7500,1,1/2,101/6,1,100),
 \quad x^*(t)=(1/t,1/100,2,10,2/5,1/1000,2,60,1/100).
```
Use the totals of this point. The flux equations hold with $`q=1`$. Translating the six coordinates by their equilibrium gives a smooth family near zero
```math
\dot Y=J(t)Y+\tfrac12 B_t(Y,Y).
```
The totals vary smoothly along the parameter curve. For each selected parameter they are constant along the flow. The only varying linear entries come from $`k_1x_2^*=3t`$ in column one, since $`k_1x_1^*=300`$. To specify the Hessian, put
$`D_{ij}(v,w)=(Lv)_i(Lw)_j+(Lv)_j(Lw)_i`$.
Then
```math
B_t(v,w)=(-r,r,0,-s,s,d),\qquad
 (r,s,d)=(300tD_{12},7500D_{56},(101/6)D_{68})(v,w).
```
Here and below complexification of $`B`$ is bilinear.

### 2.1 Spectrum

The reduced characteristic polynomial is $`p(z,t)=p_0(z)+t p_1(z)`$, by column linearity. In descending order from degree six the two coefficient vectors are
```math
\begin{split}
 c^0={}&(1,26529701/6000,46674969353/30000,5710133479883/60000,\\
 &2367548180949/40000,53424023023/32000,363903/320),\\
 c^1={}&(0,3,24723701/2000,2366453587/2500,\\
 &2959436473/5000,1272785677/20000,3680795823/32000).
\end{split}
```
The checker obtains $`J`$ by differentiating the ten mass-action reactions on the lift. For $`t=1,2`$ it compares the stated polynomial and $`\det(zI-J)`$ at integers 0 through 6. Equality follows by interpolation, including for arbitrary $`t`$ by affinity.

For $`Z=i\sqrt{s}`$ define $`E,F,G,H`$ by
$`p_0(Z)=E(s)+ZF(s)`$, $`p_1(Z)=G(s)+ZH(s)`$.
Explicitly use $`-c_0s^3+c_2s^2-c_4s+c_6`$ and $`c_1s^2-c_3s+c_5`$ for each vector $`c`$ indexed from zero. Consider
```math
W=EH-FG,\qquad
 I_s=[0.02351982072192733479436759547941859280,\ 
       0.02351982072192733479436759547941859281].
```
The exact checks below are made by [checks/check.py](checks/check.py) using [checks/certificate.json](checks/certificate.json). At the endpoints $`W`$ has opposite signs. On this interval $`W'`$ and $`H`$ avoid zero. Hence there is a unique root $`s_*`$ there. Set $`t_*=-F(s_*)/H(s_*)`$. It is positive, $`p(i\sqrt{s_*},t_*)=0`$, and
```math
0.07273570772295< u_*=1/t_* <0.07273570772296 .
```
In the remaining formulas $`Z=i\omega,\ \omega=\sqrt{s_*}`$ and all parameter-dependent quantities are evaluated at $`t_*`$.

Write $`c=c^0+t_*c^1`$. The quotient by $`z^2+s_*`$ has descending coefficients
```math
(1,c_1,c_2-s_*,c_3-s_*c_1,c_4-s_*(c_2-s_*)).
```
Divisibility follows from the conjugate roots. All four leading Hurwitz determinants of the quotient have strictly positive lower bounds in the interval calculation. We use CMS Definition 2.1, entries $`c_{2i-j}`$ with $`i,j`$ starting at one and out-of-range entries zero, applied here to the quotient vector. By Routh–Hurwitz (CMS Proposition 2.2) the other four roots are strictly in the left half-plane. In particular the pair is simple. For the root branch $`\lambda(t_*)=Z`$, implicit differentiation gives the certified bounds
```math
0.00085009 < \Re\lambda'(t_*) =
 \Re\frac{-p_1(Z)}{\partial_z p(Z,t_*)}<0.00085010.
```
Consequently the equilibrium is a hyperbolic sink for $`t<t_*`$ sufficiently close. In fact an exact Sturm count of the Hurwitz determinants (referee, repeated in [checks/steady_states.py](checks/steady_states.py)) shows that it is a sink for every $`0<t<t_*`$ and unstable for every $`t>t_*`$.

### 2.2 Direction and existence of the periodic orbit

Let $`M=ZI-J`$ and $`C=\mathrm{adj}M`$. Use the column $`v=C_{:1}/C_{11}`$ and the row $`r=C_{1:}`$, with one-based indices. Put $`\ell=r/(rv)`$. The divisions are certified below. The identities for the adjugate give $`Jv=Zv,\ \ell J=Z\ell,\ \ell v=1`$. In the Hermitian convention the adjoint eigenvector is $`\ell^*`$. Thus no additional conjugation goes on the row. Form
```math
h_{11}=(-J)^{-1}B(v,\bar v),\qquad
 h_{20}=(2ZI-J)^{-1}B(v,v),\qquad
 G_{21}=\ell\big(2B(v,h_{11})+B(\bar v,h_{20})\big).
```
The first inverse includes the minus sign. Both inverses exist by the spectrum already proved. The checker gives
```math
1.02743 < \Re G_{21} < 1.02744,\qquad
 3.287<\frac{\Re G_{21}}{2\omega\,\|v\|_2^2}<3.289 .
```
The first bound uses $`v_1=1`$, the second gives the first Lyapunov coefficient with a unit right vector. Indeed replacing $`v`$ by $`\alpha v`$ and $`\ell`$ by $`\ell/\alpha`$ multiplies $`G_{21}`$ by $`|\alpha|^2`$.

We use the standard nondegenerate Hopf theorem and first Lyapunov coefficient formula as in [Y. A. Kuznetsov, *Andronov–Hopf bifurcation*, Scholarpedia 1(10), 1858 (2006), sections on multidimensional systems and the first Lyapunov coefficient](http://www.scholarpedia.org/article/Andronov-Hopf_bifurcation). In the expansion with quadratic term $`B/2`$ and zero cubic term the coefficient is $`\Re G_{21}/(2\omega)`$ before unit normalization. To see the resonant sign directly, the quadratic terms of the center parametrization in complex amplitude $`w`$ are $`h_{20}w^2/2+h_{11}w\bar w+\bar h_{20}\bar w^2/2`$. Equating degree two gives the two displayed solves. At $`w^2\bar w`$ projection by $`\ell`$ annihilates the unknown correction multiplied by $`ZI-J`$ and leaves $`G_{21}/2`$ in the amplitude equation.

The equilibrium branch is smooth, the only center eigenvalues are a simple pair, the crossing is transverse and the cubic real part is positive. Thus the subcritical case of the theorem gives small nonconstant periodic orbits for $`t<t_*`$ sufficiently close to $`t_*`$, unstable in the radial direction. Equivalently the branch has
$`t-t_*=-\Re G_{21}\,|w|^2/(2\Re\lambda'(t_*))+o(|w|^2)`$
in the unscaled center amplitude. The complementary spectrum stays stable. The cycles shrink to the equilibrium, so by continuity of the affine lift and strict positivity at $`t_*`$, their entire images have all nine coordinates positive for small enough amplitude. Fix any such parameter, including the totals of its steady state. The equilibrium is locally exponentially stable by linearization. A point on this periodic orbit returns to itself every period and cannot converge to the equilibrium. This proves Theorem A.

### 2.3 Arithmetic verification

All scalar inputs are integers or exact fractions. For the Hopf calculation real interval endpoints are rounded outward after operations to multiples of $`10^{-60}`$ by floor and negative floor. Addition and negation are endpoint operations, multiplication takes the extrema of four products, and reciprocal is used only for intervals excluding zero. Complex numbers are pairs of intervals for $`a+Zb`$ with $`Z^2=-s_*`$. Multiplication uses $`s_*\in I_s`$ and division uses conjugation and the reciprocal of $`a^2+s_* b^2`$. Ignoring dependencies can widen these enclosures but preserves inclusion. Cofactor expansion supplies adjugate entries and Cramer's rule supplies the two solves. Every denominator tested in the arithmetic, including $`C_{11}`$, $`rv`$ and the derivative, excludes zero. The unit-vector bound uses positive quantities and squared inequalities to avoid a square root. The checks enclose expressions at the actual root. They do not assume that every point of the bracket is a Hopf point.

## 3. Fixed totals at high kinase

The Table 1 rate vector is $`(1,1,1,1,100,1,9/10,3,1,100)`$. By §1 the equilibrium has coordinates
```math
(2q/k,k,q,q,19q/(900f),f,10q/9,101q/(300f),q/100).
```
Hence
```math
k=K-2q,\quad f=P-1009q/900,\quad
 S=2q/(K-2q)+A(q),\qquad
 A(q)=2809q/900+322q/(900f).
```
With the stated totals $`f(4)=1/10`$ and $`A(4)=S`$. For $`K>8`$, strict monotonicity gives $`0<q(K)<4`$. Moreover
```math
0<S-A(q(K))\le 8/(K-8).
```
Continuity and strict increase of $`A`$ on $`[0,4]`$ imply $`q(K)\to4`$. Thus $`k\to\infty`$, $`x_1\to0`$, and all coordinates except $`k`$ have finite limits.

In the reduced Jacobian only column one has an unbounded term, $`k(-1,1,0,0,0,0)^\top`$. This follows from differentiating $`x_1x_2`$, since the other contribution is $`x_1\,\delta x_2`$. Divide the first column of $`zI-J`$ by $`k`$. Its limit is $`(1,-1,0,0,0,0)^\top`$, with the other columns evaluated at the finite limits. In particular
```math
\frac{\det(zI-J)}{k}\longrightarrow P_5(z)/900
```
coefficientwise, where
```math
P_5(z)=900z^5+216040z^4+9680887z^3+22486844z^2+17033687z+40615590 .
```
The checker derives the other five columns using the same differentiation as §2. The placeholder zero for $`k`$ in this computation occurs only in the discarded first column. Seven exact determinant evaluations verify the identity in degree at most six.

The fourth leading Hurwitz determinant of $`P_5`$ is
$`-34320218953759363161506160`$. In particular there must be a root with **strictly** positive real part. Indeed if every real part were nonpositive, then $`P_5(z+\epsilon)`$ would be strictly Hurwitz for each $`\epsilon>0`$. By continuity the fourth determinant at $`\epsilon=0`$ would be nonnegative. This avoids any need to rule out repeated or imaginary roots separately.

Choose a closed disk about such a root, contained in the open right half-plane and with boundary free of roots. The polynomial limit is uniform on the boundary and has positive minimum modulus there. By Rouché's theorem the scaled degree-six polynomial has the same positive number of roots inside, counted with multiplicities, for every sufficiently large $`K`$. The degree drop therefore causes no difficulty. The linearization instability theorem for smooth autonomous ODEs gives instability in the six-dimensional chart, hence in the original class. This proves Theorem B.

## 4. Alternative spectral argument used in Lean

Here is a second proof of the spectral step, avoiding an eigenvalue continuity theorem. Keep the notation of §3 and put
```math
a=x_1,\quad h=1/k,\quad B=100f,\quad T=100x_5,\quad D=3f,\quad E=3x_8.
```
For an indeterminate $`z`$, define
```math
\begin{aligned}
 b&=z+1, & x&=h((z+2)b+a(b+1)), & l&=(zx+(z+1)b)/100,\\
 M&=z(z+19/10+T)+B(z+9/10), & N&=B-zTl,\\
 F(z)&=[z(z+101+E)l+D(z(x+b+1+l)+1)]M+(zE-9D/10)N .
\end{aligned}
```
At the limit $`q=4,\ h=a=0`$, the polynomial $`F`$ equals $`zP_5(z)/90000`$ by expansion. The checker verifies this identity at seven integers (degree at most six there). Write $`R=1/100+27i/20,\ L=-1/100+27i/20`$. At the limit the pair $`(|F(R)|^2,|F(L)|^2)`$ equals
```math
\frac{(1849728558761185534441426989,\ 86823833024850389482226976829)}
 {156250000000000000000000000}.
```
Thus $`|F(R)|<|F(L)|`$ persists for every sufficiently large $`K`$. For any root $`\rho`$ with $`\Re\rho\le0`$ we have
$`|R-\rho|^2-|L-\rho|^2=-4\Re\rho/100\ge0`$.
By complex factorization the strict reverse comparison of polynomial values implies the existence of a root $`z`$ with $`\Re z>0`$.

For this root, $`M\ne0`$, since it is a monic quadratic with positive linear and constant coefficients. Put $`c=zM,\ y=M-(z+9/10)N`$. A nonzero eigenvector in the six reduced coordinates is
```math
(xc,bc,c,y,zN,lc).
```
Indeed $`kx=(z+2)b+a(b+1)`$, $`100l=zx+(z+1)b`$, and $`b=z+1`$ give rows one through three. For the next two rows use
```math
z(y+zN)=c-(9/10)zN,\qquad z(zN)=By-T(zN+lc)-(19/10)zN .
```
The final row, with all terms moved to the left, is
```math
zlc+D(xc+bc+c+y+zN+lc)+E(zN+lc)+101lc=F(z)=0.
```
This calculation needs no assertion that all roots of $`F`$ are eigenvalues. In Lean, to realize every large $`K`$, take $`a=S-A(q)`$, $`h=a/(2q)`$ and a left neighborhood $`[q_0,4)`$ where $`h>0`$ and the strict comparison holds. For $`K>1/h(q_0)+2q_0`$, the continuous function $`(K-2q)h(q)`$ is greater than one at $`q_0`$ and zero at 4. A point with value one supplies the required flux.

## 5. Scope

The two theorems concern different rate choices. Theorem A refutes attraction of every positive trajectory. The Hopf argument does not say how wide the interval of parameters is, and it gives no lower bound on the size of the exceptional set. Theorem B proves instability of the steady state, not the existence of a cycle. Neither theorem resolves CMS Conjecture 6.1 or 6.2(2). Explicit orbits, and what they say about 6.2(2), are in [orbits.md](orbits.md).
