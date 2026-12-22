# Symmetric branches at every vertical Hill resonance

**Theorem.** In the Hamiltonian and reflection convention of
[the positive-axis theorem](../hill-problem-elliptic-range/proof.md)
take any $h>0$, $\Gamma=2/h-h^2$. Suppose either stability index
is $\cos(2\pi p/q)$, with $`0<p/q<1/2`$ reduced. The following two
distinct local families exist, with normal crossings of nonzero
velocity in the order shown.

| $q$ | first | second | forward separation in least periods |
|---|---|---|---|
| odd | P1 to C1 | P3 to C3 | $1/2$ |
| $2\bmod4$ | P1 to C3 | P3 to C1 | $1/4$ |
| $0\bmod4$ | P1 to P3 | C1 to C3 | $1/4$ |

Here P and C denote limiting hits at the upper apex and collision.
The planes 1 and 3 are $y=0$ and $x=0$. The odd branches have
only the indicated vertical reflection, the even branches have
both. The orbits are collision-free and in no affine plane for
sufficiently small positive amplitude. They approach the $q$-cover
with least physical periods tending to $qT(h)$. The assertion is
local. It makes no claim of distinct pairs indexed by different
modes of the same cover or of continuation to a specified endpoint.

This is a paper proof with interval computation. We call the
positive-axis proof “axis” and number events as in the
[event table](../hill-problem-exceptional-heights/README.md).
We use those earlier results on the linear return and on the full
positive axis. Our additional arguments concern the nonlinear
return, the exceptional cases and the geometry of mixed branches.

The selected multiplier has exact order $q$, so the selected line
always passes the linear shooting condition. If the other line fails,
the usual simple shooting argument suffices except at the fold.
When both lines pass, a Lagrangian projection gives two scalar equations.
The key inequality is $`4AC-B^2<0`$ for the quartic averaged over two
circles. It lets one equation have a cubic zero when the other
determines the height shift at a loss of transverse detuning.
At special relations the circle averages change and one may need
a mixed tangent. The stationary angle and the repeated index require
separate arguments. Last, a vanishing velocity coefficient at one
height needs the next term of the physical velocity. The computation
section gives the numerical inputs and analytic remainder bounds.

## A moving regularized section

Use [the axis proof](../hill-problem-elliptic-range/proof.md) §§1–3.
With $e=\epsilon=h^{3/2}/\sqrt2$, divide its positions $a,b$ by $\sqrt h$
and momenta $v,c$ by $\sqrt2$. Write the resulting variables as
$a,B,v,Y$. The transverse column in
real coordinates is $(\Re B,\Im B,\Re Y,\Im Y)$, the axis column
divided by $\sqrt h$. We use indices $0,1,2,3$ for such columns.
Both symplectic pairs have been rescaled by the same constant
on each energy level. The letter $B$ is this position here. In the
averages over circles below, $B$ is a quartic coefficient.
On the phase constraint use
```math
2K=|v|^2+|Y|^2-1+(1-e^2)r+e^2(r^3-3rx^2)-4erL,
\quad L=\Im(\bar B Y),\quad r=|a|^2+|B|^2,\quad x=2\Re(\bar a B).
```
Here $K$ denotes one half of the base regularized Hamiltonian. Changing the
extension off the constraint only changes the phase velocity.

Use $m=\cos\phi,n=\sin\phi,D^2=1+e^2(m^2+m^4)$ and the moving chart
```math
(a,v)=z(m,-nD)+i l(n/D,m),\qquad z>0,\qquad l=-L/z.
```
The two real columns have determinant 1. For a given vertical pair nearby
the condition that the real part lie along the first column specifies
$\phi$ transversely since $D+mnD'=G/D$ with $G=1+2e^2m^6>0$.
A common phase sets the imaginary coefficient on the first column to
zero. These conditions have invertible joint derivative on the vertical
solution, and the phase constraint gives the formula for $l$.
The chart is defined locally along the arc, using continuous
choices of phase and angular parameter. The section at zero is P
and at $\pi/2$ is C. At $\pi$ change common
phase by $-1$ to return to P.

Set $Q=|B|^2$, $B=(X,W)$, $k=1-e^2+3e^2m^4$. Solving $2K=0$
for $z^2$ has derivative $G$ in that variable at the orbit. Thus
$z^2=1+d+O(4)$ with
```math
d=-(|Y|^2+kQ-12e^2m^4 X^2-4em^2 L)/G .
```
The longitudinal symmetric primitive $(v\cdot da-a\cdot dv)/2$
pulls back to $[G z^2+(1-mnD'/D)l^2]d\phi/(2D)$.
The characteristic flow in transverse coordinates with independent
variable $\phi$ is Hamiltonian with the negative of this coefficient as
Hamiltonian, by taking the kernel of the exterior derivative together
with the transverse primitive. Phase directions are null on the constraint
and the normalized flow has increasing $\phi$ by continuity.
Up to an additive constant the quadratic and quartic terms are
```math
2D H_2=-Gd,\qquad
2D H_4=-\frac{e^2 n^2(1+2m^2)}{D^2} L^2+3e^2m^2 (m^2 d+Q)^2
-12e^2[m^2(2m^2d+Q)X^2-2m^3(n/D)L X W]
-4e(m^2d+Q)L.
```
Indeed in $2K$ the fourth order terms apart from the new term of
$G z^2$ are the last three terms and $(m^2+k n^2/D^2)L^2$.
Subtracting $(1-mnD'/D)L^2$ gives the first term since
$k-D^2=-e^2 n^2(1+2m^2)$. The quadratic flow is exactly axis (5).

## The projected equations

Use $\Omega(x,y)=x_B\cdot y_Y-x_Y\cdot y_B$ so
$\Omega(X_H,y)=dH(y)$. The P to C map $\mathcal F$ and the P return
$\mathcal M$ are odd symplectic maps by the chart above. Write
$F,M$ for their linearizations. To cubic order,
```math
\mathcal F=F(I+X_U)+O(5),\qquad
U(\xi)=\int_0^{\pi/2} H_4(\phi,\Psi(\phi)\xi)\,d\phi,\qquad
\mathcal M=M(I+X_V)+O(5),\quad V=U+U\circ RM.
```
Here $R=\operatorname{diag}(1,-1,-1,1)$ acts as reflection 1
at P and reflection 3 at C. The other reflection at each section
is $-R$. Linear variation of constants in the frame $\Psi$ integrates
the pullback Hamiltonian. Reversibility gives
$\mathcal M=-R\mathcal F^{-1}R\mathcal F$, with $R$ antisymplectic,
giving the second formula. In composing maps written as linear times
near-identity, the quartics add after pullback by the preceding linear
maps. In particular for $d$ returns one sums $V\circ M^j$, $`0\le j<d`$.

Take the source and end reversers of each entry of the table in
the theorem. Write $A$ for the source action, $`B_*`$ for that
same reverser at the end section, and $(d,\delta)=(q,1)$ for odd $q$,
$(q/2,-1)$ otherwise. Let $\mathcal H$ consist of $d$ half transfers and
$\mathcal P$ be the source first return. By axis (14), for $AX=X$,
```math
B_*\mathcal H X=\delta\mathcal H X
\quad\Longleftrightarrow\quad \mathcal P^d X=\delta X.
```
When both lines are active we can replace the latter equality by the
condition that the image belongs to $\mathrm{Fix}(A)$.
Here are details of the projection used below. Set $L=\mathrm{Fix}(A)$,
a Lagrangian plane. Suppose $S=D\mathcal P^d(0)$ is $\delta I$ on
$L$ at the limiting parameter. Solve just
```math
\Omega(v,\delta\mathcal P^d X-X)=0\quad (v\in L,\ X\in L).
```
These equations put $Y=\delta\mathcal P^d X$ in $L$. Reversal gives
$\delta\mathcal P^d Y=X$. The projection of $I+\delta\mathcal P^d$
onto $L$ restricted to $L$ has derivative $2I$, hence is locally injective
also for nearby parameters. It agrees on $X,Y$, proving $X=Y$.
We use this form only when both lines are active, meaning $S=\delta I$
on $L$.

First suppose there are two distinct indices, and the selected one is
elliptic. In the inactive companion case we use axis §6 verbatim with
the following relaxation. The selected line is active since
$\exp(id\theta)=\delta$ for $\theta=2\pi p/q$. If the companion fixed vector $z$ satisfies
$Sz\ne\delta z$, the projected companion column of the half shot is
nonzero directly by (14), even at a parabolic index. Thus only the
selected angle derivative is required. All line bases exist analytically
by the permanent nonzero off-diagonals of the
[event theorem](../hill-problem-exceptional-heights/README.md). This argument
also gives a scalar odd equation after solving for the companion by
the implicit function theorem when the selected derivative is zero.
We detail that case below.

For two active lines use P coordinates to label the input vectors
(take $F$ times them at C). For each simple elliptic index $v$ define
```math
m_0=(M_{00}+M_{33})/2,\quad g_0=(M_{00}-M_{33})/2,\quad
a_0=M_{03},\quad b_0=M_{30},\quad
\Delta_0=g_0^2+a_0 b_0,\quad v=m_0\pm\sqrt{\Delta_0}.
```
The plus and minus lines of $R$ have respective representatives
$P=(1,0,0,k_v)$ and $N=(0,1,k_{v'},0)$ where
$k_v=(v-M_{00})/a_0$ and $v'$ here denotes the other index. This
follows from symplectic orthogonality. Write
```math
MP=vP+bN,\quad MN=cP+vN,\quad bc=v^2-1,\qquad
x=\sqrt{|c|}P,\quad y=\operatorname{sgn}(b)\sqrt{|b|}N .
```
Then $r(t)=x\cos t+y\sin t$ goes to $r(t+\theta)$ with
$\theta=\arccos v$. The starting phases are $0,\pi/2,-\theta/2$
for P1, P3, C1 respectively, since $F^{-1}(-R)F=RM$. Let
$\ell_i$ be the resulting source vectors. With dots denoting
$e$ derivatives put
```math
D_i=\dot\theta_i\Omega(x_i,y_i)
=\frac{\operatorname{sgn}(b)}{a_0}
[2(v-m_0)\dot m_0+\dot\Delta_0].
```
This uses $\Omega(P,N)=k_{v'}-k_v$. In the projected equations divided
by $d$, the linear coefficient to first order in $`e-e_*`$ is diagonal
with entries $`D_i(e-e_*)`$. Indeed differentiating in moving frames
cancels frame derivatives since the power is scalar. At C conjugation
by the varying $F$ has the same cancellation.

In these equations the cubic at $`e_*`$ on $X=\sum a_i\ell_i$ is
$-\nabla f(a)$, where
```math
f=\frac1d\sum_{j=0}^{d-1}V\left(\sum a_i r_i(t_i+j\theta_i)\right)
=\frac2d\sum_{j=0}^{d-1}U\left(\sum a_i r_i(t_i+j\theta_i)\right).
```
Indeed $\Omega(\ell_i,\delta S X_H)=-dH(\ell_i)$ and any cubic
coordinate conjugacy (passing to C) adds a difference whose pairing
vanishes since $S$ acts by $\delta$ on the lines and the change is odd.
The second equality uses $Rr(t)=r(-t)$, reflection of summation indices
and $M^d=\delta I$ on the lines.
For example at P one changes $j$ to $-j-1$ with a common
extra minus sign for P3, while at C1 one changes $j$ to $-j$.
Common signs do not affect a quartic. In particular the $R$-odd part of $U$
can be dropped for P1 and P3. For the C1 sum one must include the
phase shifts. In the averages used below the odd part again vanishes,
as detailed in the respective cases.

The parabolic possibility is very limited. For a companion $+1$ an
active shot requires $q$ odd, and for $-1$ it requires $q=2\pmod4$.
By the event table the former never occurs alongside a selected
elliptic index. The latter is possible at events 4 and 18. Here one
of $b,c$ vanishes and the other is nonzero (differentiate
$bc=v^2-1$ at a simple boundary). An active companion line is exactly
the eigenline, since the nonzero nilpotent part persists in every
power. Use its surviving vector $x$ or $y$ as input. Its weight is
$2D_i$ with sign taken by continuity from the elliptic side. To see
this, on the fixed vector the pairing of the power derivative reduces
to $d\delta v^{d-1}\Omega(\ell,\dot M\ell)$ before division by $d$,
since both factors move along the eigenline. Derivatives of conjugacies
drop out by the same pairing. For $b=0$ the divided result is
$`v|c|\dot b\,\Omega(P,N)`$ and for $c=0$ it is
$`-v|b|\dot c\,\Omega(P,N)`$, giving the claim by differentiation of
$bc$. Off-diagonal entries still vanish by differentiating the invariant
splitting and pairing against the active vectors. The averaging formula
uses alternating signs in place of this companion rotation.

## The generic simultaneous case and the band theorem

For elliptic active lines consider the two phases as independent unless
a Fourier mode $(j,k)$ satisfies $j\theta_1+k\theta_2\in2\pi\mathbb Z$.
Indeed on quartics each frequency has $|j|+|k|\le4$ even, so its sum
over $d$ terms vanishes by the geometric series unless this condition
holds, since the last multiplier after $d$ is the common $\delta$ on
linear coordinates. In the absence of nonconstant retained modes,
$f(a,b)=A a^4+B a^2b^2+C b^4$. The two circle integrations kill the
$R$-odd terms since reversal changes the signs of both phases.
If $T$ is the symmetric four-linear form of the even part of $U$ and
$L_i=x_i x_i^t+y_i y_i^t$, put $T[L_i,L_j]=\sum T_{abcd}(L_i)_{ab}(L_j)_{cd}$.
Then
```math
A=\tfrac34 T[L_1,L_1],\quad B=3T[L_1,L_2],\quad C=\tfrac34 T[L_2,L_2].
```
These follow from second and fourth circular moments $1/2,3/8$
and the binomial factors. The computation uses six times this
contraction by summing all six assignments of two slots of each
monomial to the first matrix.

Select the first index, interchanging labels if necessary. Put
$X=s(\ell_1+k\ell_2)$ and $`e=e_*+s^2 t`$. Both equations divide
analytically by $s^3$, even in $s$, since the maps are odd and their
linearization vanishes at $`e_*`$. At $s=0$ they are
```math
D_1 t-4A-2B k^2=0,\qquad
k(D_2 t-2B-4Ck^2)=0.
```
If $D_1\ne0$ and $2A D_2-BD_1\ne0$, the solution
$(4A/D_1,0)$ continues analytically by the implicit function theorem.
This is a pure-mode tangent even at an exact simultaneous resonance.
The two tests for the two selections are denoted by $s_1=2AD_2-BD_1$
and $s_2=2CD_1-BD_2$ below.

Even if $s_1=0$, $s_2\ne0$ suffices for the same tangent. Solve
the first equation for $t$. The remaining equation at $s=0$ is
$-2s_2 k^3/D_1=0$. The Weierstrass preparation theorem gives a real
monic cubic in $k$ with analytic coefficients vanishing at zero.
There is a real branch for small $s>0$ tending to zero, analytic after
a power substitution. For example for the depressed cubic
$z^3+pz+q=0$ use Cardano with $-q/2\pm\sqrt{q^2/4+p^3/27}$.
If the radicand is nonnegative use real cube roots, whose product is
$-p/3$. If negative use conjugate cube roots with the same product.
The sign is fixed on a sufficiently short positive interval by analyticity,
including the identically zero case. Each root of an analytic function
is analytic after the corresponding power substitution by extracting
its leading monomial and using a local branch at a nonzero value,
or taking zero identically. This proves the stated continuation.
In particular for nonstationary selected angle it suffices that
$4AC-B^2\ne0$ since the two weights cannot both be zero.

**Global determinant test.** For all heights with two distinct
elliptic indices, the coefficients $A,B,C$ of the independent circle
average satisfy $`4AC-B^2<0`$, by the scan below. This assertion concerns
the independent average even at relations where the actual finite
average requires extra terms. The sign is invariant under separate
nonzero real rescalings of the two frames. One cannot simply require
every individual detuning of the independent average to be nonzero.
At $e=1.0625$ and $1.065$, [verify.py](verify.py) puts $s_1$
in $[-29.054,-29.053]$ and $[56.397,56.398]$ respectively.
The full intervening interval lies strictly between events 18 and
19 by the event brackets, so the expression is continuous and
vanishes somewhere there. This makes no assertion of rational
angles at that zero.

**Full band.** [band.py](band.py), using the interval construction
below, proves simultaneous bounds on $[0.4145,0.4355]$ in the order
$`\sigma<\tau`$. All entries in this display are in units of $10^{-3}$.

| $\sigma$ | $\tau$ | $A$ | $B$ | $C$ | $4AC-B^2$ |
|---|---|---|---|---|---|
|682 to 733|903 to 912|−444 to −294|515 to 690|84 to 118|−684 to −364|

| $s_1$ | $s_2$ | $D_1$ | $D_2$ |
|---|---|---|---|
|−5225 to −3392|2099 to 3056|8276 to 9154|−1411 to −1267|

The Chebyshev recurrence separates $\cos(j\theta_1)$ from
$\cos(k\theta_2)$ for all $j,k\ge0$, $1\le j+k\le4$, on these
intervals with the script's unrounded endpoints. Thus the entire
interior is retained. No minimum companion gap occurs in the proof.
Closure, geometry and least periods for these analytic germs follow
from axis §§7–8 without changes, since only the pure, primitive,
nonzero tangent and the slope and projection tests there are used.
All those geometric tests hold on the band by the event table.

## Retained harmonics

Continue with two active lines. Quadratic frequency differences cannot
resonate for distinct interior angles. In total degree four the extra
possibilities are exactly

* an angle $\pi/2$,
* $\theta_1+\theta_2=\pi$,
* $3\theta_i\equiv\pm\theta_j$ modulo $2\pi$ for $i\ne j$.

This follows by listing absolute frequency pairs $(4,0),(2,2),(3,1)$
and their exchanges. In terms of indices the tests are $v_i=0$,
$v_1+v_2=0$, and $4v_i^3-3v_i=v_j$. The scan below ensures no overlap.
In the quarter case that angle can only be the companion, since if
selected it gives $q=4,d=2$, and the other line cannot be active.
Only its own fourth power coefficient changes, so strict nonvanishing
of the selected detuning suffices. This use of the average needs no
formula for the changed coefficient.

In the parabolic case we have one angle $\pi$, interpreted using just
the alternating eigenline. The only extra retained modes relevant to
the selected detuning would require $3\theta=\pi$ for the selected
interior angle (or its own quarter resonance). These are ruled out
by the tests below and the parity condition. Indeed the companion
squared contributes its constant value, the companion to power one or
three alternates, and the selected squares and fourth powers average
as before. Thus the cross coefficient equals twice the limiting
circle formula with $L_{\rm par}$ the surviving outer product, and
the companion weight is likewise doubled. At the two parabolic events
we check the selected detuning itself.

When the angles sum to $\pi$, the additional terms modify only $B$.
Writing $x,y,z,w$ for $x_1,y_1,x_2,y_2$, it becomes
```math
B\ \pm\ \tfrac32\left(T(x,x,z,z)+T(y,y,w,w)-T(x,x,w,w)
-T(y,y,z,z)-4T(x,y,z,w)\right).
```
Indeed the sum of initial phases is $0\bmod\pi$ at P and
$-\pi/2$ at C. For the part of bidegree $(2,2)$ average first at $(t,-t)$
and then at $(t,-\pi/2-t)$, since the only added modes are
$\pm(2,2)$. For the first average the cosine-square products have
means $3/8$ or $1/8$ in place of $1/4$, and the four different slots
give mean $-1/8$. Shifting the second phase by $\pi/2$ changes
the correction's sign. Terms odd under $R$ integrate to zero.
For each sign the scan proves the determinant is nonzero or at least
one detuning is nonzero, as needed for both selections.

### The third harmonic

Relabel so that $3\theta_1\equiv h_0\theta_2\bmod 2\pi$ with
$h_0=\pm1$. In this case use the first mode as driver. If the second
is selected and the driver is active, the driver's order divides $q$
and is a multiple of the order of its cube, hence equals $q$.
Thus the driver always has order $q$. For both starts at P and the
start at C take the two phases $t,h_0 3t$, using
$t=0,\pi/2,-\theta_1/2$ respectively. These give the correct
fixed lines, possibly reversing their orientations. Below we check
$q>12$ wherever this relation can hold. All quartics on this circle
therefore average as over continuous $t$, because their frequencies
have absolute value at most 12. In particular $R$-odd terms vanish.
With $x,y,z,w$ now in driver order one obtains
```math
f=A a^4+E a^3 b+B a^2b^2+C b^4,\qquad
E=T(x,x,x,z)-3T(x,y,y,z)
+h_0(3T(x,x,y,w)-T(y,y,y,w)).
```
Indeed $\cos^3t,\cos t\sin^2t$ have third cosine coefficients
$1/4,-1/4$ and $\cos^2t\sin t,\sin^3t$ have third sine coefficients
$1/4,-1/4$. The other powers give the independent moments as above.
Here $h_0=\operatorname{sgn}(4v_1^2-1)$ by the triple sine formula.

Use $`a=s,b=sk,e=e_*+s^2 t'`$ and divide as before. Eliminating
$t'=(4A+3Ek+2Bk^2)/D_1$ at zero gives
```math
-D_1E+(4D_2A-2D_1B)k+3D_2Ek^2+(2D_2B-4D_1C)k^3=0.
```
On each interval box where the relation might hold, the scan
exhibits a real bracket with strict opposite endpoint signs and
derivative separated from zero. Since $D_1\ne0$, the implicit
function theorem continues the bracketed root analytically with
the indicated mixed tangent, in each of the required shots.

## Stationary rotation and the index collision

At event 1, if selecting the nonstationary mode in a simultaneous
shot, $s_1\ne0$ follows already from the separate event check. For the stationary mode, relabel it first.
So $\theta_1$ and $A$ below belong to the larger index, which the code stores as mode 2 with coefficient $C$.
The event is a simple maximum of $\theta_1$. [events.py](events.py)
puts $\Omega(x_1,y_1)$ between $-1.209863$ and $-1.209861$
and $A$ between $0.503902$ and $0.503904$. There are no extra
retained fourth order modes. Use moving frames in the source.
For simultaneous activity put
```math
X=s(\ell_1(e)+k\ell_2(e)),\qquad e=e_*+s t.
```
The first projected equation divides by $s^3$, the second by $s^2$.
Indeed the exact projected linear coefficient in a moving frame is
$`\Omega(x_i,y_i)\sin(d(\theta_i(e)-\theta_i(e_*)))/d`$,
with no off-diagonal terms. At zero the equations become
```math
\tfrac12\Omega(x_1,y_1)\ddot\theta_1 t^2-4A-2Bk^2=0,
\qquad D_2tk=0 .
```
Either root with $k=0$ and $t\ne0$ has invertible Jacobian.

For an inactive companion use the same projected first equation,
and the companion half-shot condition divided by $s$. These equations
are sufficient. Indeed for $X\in L$ the defect
$\delta\mathcal P^d X-X$ is an invertible matrix times
$\Pi\mathcal H X$ with $`\Pi=(I-\delta B_*)/2`$, by taking differences
in $\mathcal H^{-1}$ between $\mathcal H X$ and
$`\delta B_*\mathcal H X`$, then applying $\delta\mathcal P^d$,
using (14) and oddness. The matrix at zero is, up to sign,
$2\delta S(D\mathcal H)^{-1}$. On the selected forbidden line
its image pairs nontrivially with $\ell_1$ because $D\mathcal H$
takes $\ell_1$ to the allowed line and preserves its spectral plane
between sections. Thus, when the forbidden companion component is zero,
the first equation forces the entire defect to vanish. The companion
equation at zero is a nonzero multiple of $k$, while the first at
$k=0$ has the same two nonzero roots as above. Here only the restriction
of the quartic to the selected line is needed, and conjugacy corrections
pair to zero on it. Analytic implicit continuation again applies.

At event 19 let $U_0$ be the source linear return. There is a
double elliptic index $`v_*`$ and $S_0=(U_0+U_0^{-1})/2$ has one
nontrivial Jordan block on each sign subspace of the reverser by the
permanent nonzero off-diagonals. We explain why the linear half shot
has determinant with a simple zero in $e$ for **any** resonant $`v_*`$.
Use analytic matrix functions near $`v_*`$, defined by convergent
Taylor series (one can scale Jordan bases so that the nilpotent
parts are arbitrarily small). Put
```math
\Theta=\arccos S_0,\quad J_0=(U_0-S_0)(\sin\Theta)^{-1},
\quad L(t)=\cos(t\Theta)+J_0\sin(t\Theta).
```
These vary analytically with $e$, $J_0^2=-I$, and $L(1)=U_0$.
The source reverser commutes with $S_0$ and negates $J_0$ by
conjugation. Thus $(D\mathcal H)L(-d/2)$ intertwines the reversers
by (14). Projecting the half shot in this identification reduces
its linear part on the fixed subspace to
$J_0\sin(d\Theta/2)$ for odd $q$, and $\cos(d\Theta/2)$ for even $q$.
The scalar function of the index has a simple zero at $`v_*`$ by
primitivity and $`-1<v_*<1`$. Factoring out $`S_0-v_*I`$ leaves an
analytic invertible factor. The determinant of the latter subtraction
on the fixed subspace is $`(m_0-v_*)^2-\Delta_0`$, with simple zero
by the event theorem. The rank there is one. In source coordinates
$x+kz$ with $x$ spanning the kernel, division of the nonlinear
half shot at $s(x+kz)$ by $s$ therefore gives an invertible
Jacobian in $(k,e)$ at zero (differentiate the two-column determinant).
This gives the desired analytic germ. Its tangent lies on the true
elliptic plane $`\ker(S_0-v_*I)`$ where the ordinary rotation formulas
still hold, since $J_0$ interchanges the two eigenlines and squares
to $-I$. Symplectic nondegeneracy of that plane is unnecessary.

## The P1 velocity at event 2

The only failure of a velocity test within the elliptic range is
P1 for the smaller index at event 2. It matters only in shots starting
at P1 (the other P endpoint in the last row is P3). Here is the
higher-order calculation, including why there is no unaccounted free
resonant component.

In this section let $v=\sigma$, $w=\tau$, $\theta=\arccos v$,
$\psi=\arccos w$, $P=(1,0,0,k)$, $`k=2e_*`$,
$Q_1=(M-vI)P/\sin\theta$. By [events.py](events.py) we have $q>12$
if resonant, and $w\ne\cos(j\theta)$ for $1\le j\le5$.
The ordinary active case has $s_1\ne0$, and there is no extra retained
fourth-degree harmonic here (the scan excludes the other relations
on this event box, or check the same polynomial tests directly).
In both active and inactive cases the P1 branch has an analytic odd
input parametrized by $s$ with linear term $sP$ and even parameter
$`e=e_*+s^2\alpha+O(s^4)`$. Indeed this holds by uniqueness in the
respective implicit equations. We may also take the first coordinate
of the input as $s$. By the power projection on the selected line,
```math
\alpha=4A/(D_1 |c|).
```
The factor $|c|$ corrects for the use of $P$ instead of $x$.
For an inactive companion the same formula follows by pairing the
return equation with $P$ since the unknown cubic correction maps under
$\delta S-I$ into its symplectic orthogonal.

At the successive P hits write the section inputs as
$s R_j+s^3 Z_j+O(s^5)$, $R_j=P\cos j\theta+Q_1\sin j\theta$.
They are $q$-periodic in $j$ and satisfy the exact restriction
$X_{j+d}=\delta X_j$ and reversal $X_{-j}=RX_j$. At cubic order
```math
Z_{j+1}-M Z_j=G(R_j),\qquad
G(r)=\alpha\dot M r+M X_V(r)
```
at $`e_*`$. The right side has only frequencies $\pm1,\pm3$ in
the variable $j\theta$. By finite Fourier decomposition every
remaining component of $Z$ is a homogeneous solution, necessarily
in the companion plane. A component there requires $d\psi$ compatible
with $\delta$ and is thus possible only in the active case. It must
be $\beta M^j x_2$ for real $\beta$ by reversal and the fact that
the companion frequencies are distinct from those of the forcing.

To see $\beta=0$ in this last case, take the fifth-order equation.
The left side has the same difference operator on the order-five
coefficient. Pair with $M^{j+1}x_2$ in the first slot and sum over
$q$ hits. The sum on the left vanishes by symplecticity and telescoping.
The right side comprises $DG(R_j)Z_j$ and terms of odd degree at most
five in $R_j$ (height corrections included). Apart from the term
in $\beta$, the only frequencies are $\pm1,\pm3,\pm5$, so their
pairings sum to zero. Divided by $q$, the coefficient of $\beta$ is
```math
\alpha D_2-2B/|c|.
```
Indeed the linear part is the paired derivative of $M^q$ divided by
$q$, and the cubic part is the negative second derivative of the
averaged quartic along $x_2$ at $P$. The averages over $d$ and $q$
agree by the common sign. This coefficient equals
$2s_1/(D_1|c|)$, hence is nonzero. This step avoids computing the
quintic map.

For reproducibility let $g,h$ be the cosine and sine coefficients
of $G(P\cos t+Q_1\sin t)$ at frequency $j=1$ or $3$. The cosine
coefficient of $Z$ contributes to $Z_0$ through the functional
$L_0(z)=z_3-k z_0$ by
```math
\frac{L_0\{M^{-1}(g\cos j\theta-h\sin j\theta)-g\}}
{2(w-\cos j\theta)}.
```
Indeed eliminate the sine coefficient from the two shift equations
to obtain the operator $M^2-2\cos(j\theta)M+I$, and multiply by
$M^{-1}$ before applying $L_0$, which kills the selected plane.
In the code the four evaluations at $P,Q_1,P+Q_1,P-Q_1$ recover
the coefficients of the homogeneous cubic, multiplying the linear
term by $u^2+v^2$ on inputs $uP+vQ_1$ before polarization. The harmonic vectors
in the loop include a factor four compensated in the denominator.

At P1, $B=(s,0)$, $a=z$, $v_{\rm longitudinal}= -iL/z$. The
momentum formula in axis §2 shows that $\dot y$ is a positive factor
times
```math
Y_2-2er s+L s/z^2
```
where $Y_2$ here means the second component of the pair $Y$. Its
linear term vanishes and its cubic coefficient is
```math
L_0(Z_0)+k-2e_*(1+d(P))-2\alpha
```
with $d(P)$ the quadratic expression of the moving chart at $\phi=0$.
[events.py](events.py) gives respectively
$-0.873510\le\alpha\le-0.873508$,
$2.812306\le L_0(Z_0)\le2.813288$ and a final coefficient between
$3.960257$ and $3.961241$. Thus the P1 crossing persists.

## Physical orbits, including mixed tangents

All shots close by two or four reflections as in axis §7. Consecutive
section windows, positivity of $r$ outside C windows and the uniqueness
of the C section hit within each such window are as in axis §2.
We spell out what must be checked at first order. In a power-reparametrized
germ use $s>0$ as the scale, with input divided by $s$ converging to
its nonzero tangent direction. This is enough everywhere below.

For pure tangents the true eigenspace projects isomorphically to $B$
at both sections, even at event 19. Indeed each of its two lines has
nonzero first component in its corresponding block by the nonzero
off-diagonals, and the transfers identify these planes. The event table
excludes every relevant P slope defect except the one just treated.
At C, nonzero first variation of $B$ at a fixed hit already guarantees
the normal crossing by the dominant momentum term in axis §8.
Thus the clearance and geometry arguments there apply.

For the mixed case use the driver order above, with the certified
ratio $k$. At P the tangent curve is
```math
X(t)=x\cos t+y\sin t+k(z\cos 3t+h_0 w\sin 3t).
```
A P return increments $t$ by $\theta_1$. At P1 or P3 the applicable
$t$ is $0$ or $\pi/2$ modulo $\pi$. Indeed at C the corresponding
phase variable is $s'=t+\theta_1/2$ and every half transfer advances
this angular label by $\theta_1/2$. The initial label is $0$ or
$\pi/2$ at P, or $0$ at C. In a shot it advances by a multiple
of $\pi$ for odd $q$ and an odd multiple of $\pi/2$ for even $q$,
by primitivity of the driver. At P1 the velocity test on $X(0)$
is component 3 minus $2e$ times component 0. At P3 on $X(\pi/2)$
it is component 2 plus $2e$ times component 1. These are precisely
the linear terms from axis §8 in dimensionless units.

For a mode with frame $x,y$ and angle $\theta$ put
```math
p=F(x\cos(\theta/2)-y\sin(\theta/2)),\qquad
r=F(x\sin(\theta/2)+y\cos(\theta/2)).
```
They lie on the C1 and C3 lines respectively by reversal. Use subscripts
for the two modes and square brackets for zero-based coordinates.
Put $\rho=\operatorname{sgn}(2v_1-1)$, the sign of
$\cos(3\theta_1/2)$, so that
$3\theta_1=h_0\theta_2+2\pi j$ has $(-1)^j=\rho$.
At C the two horizontal components of the tangent in order 1,0 are
```math
(P'+U'(4\cos^2s'-3))\cos s',\qquad
(Q'+V'(4\cos^2s'-1))\sin s',
```
where
$P'=p_1[1], Q'=r_1[0], U'=k\rho p_2[1], V'=kh_0\rho r_2[0]$.
The certificate checks $P'+U'\ne0$, $Q'-V'\ne0$ and either a
nonvanishing factor over the full range or
$P'V'-Q'U'-2U'V'\ne0$, which prevents a common zero of the two
affine factors. This proves clearance for every phase. The same
two axial inequalities guarantee the C normal velocities.
In addition, the code checks $X(0)[0]$ and $X(\pi/2)[1]$ nonzero
and the C coordinates $p_1[2]+k\rho p_2[2]$,
$r_1[3]-kh_0\rho r_2[3]$ nonzero. Thus also the in-plane
horizontal positions at those hits are nonzero by axis §8. All these
checks, including both P velocities, are required at the very same
root bracket in [relations.py](relations.py).

Thus for fixed $q$ all C hits have $B\ne0$ simultaneously for
sufficiently small nonzero amplitudes. A collision would require
$a=B=0$ and hence be a C hit, so the orbits are collision-free.
Closure in the quotient gives physical closure, since the phase
quotient agrees with the physical state space away from collision.
No earlier return $j$, $`0<j<q`$, can identify the starting input,
because the leading vector has a nonzero component of exact order
$q$ in a direct invariant plane. This includes the mixed case by the
driver argument and event 19 by its true eigenplane. The section
windows exclude every other possibility for a shorter period.
The two endpoints are separated by half the least period for odd
$q$ and a quarter for even $q$ by reversal and preservation of $r$.
The time integrals give convergence to $`qT(h_*)`$ and the positions
converge in normalized physical time by axis §7.

To check nonplanarity, scale physical horizontal positions by $1/s$.
The limiting P positions are at height $`h_*`$ with horizontal vectors
$`2h_*\operatorname{pr}_B X(t)`$ in the mixed case, with phases on
a translated $q$-grid. These vectors are not collinear. Indeed an
affine relation would give a trigonometric polynomial of degree at
most three with more than six zeros. Its first harmonic coefficients
would force its linear part to kill both driver projections, which
span. For pure tangents use the ellipse argument of axis §8 for
$q\ge3$. A rescaled C position tends to the origin as $a=O(s^2)$
there, giving four affinely independent points in either case.

For odd $q$ we exclude even an extra reflection of the position
trace. For pure tangents axis §8 uses the odd polygon of rescaled
P points. For mixed tangents one must allow a possible repeated
horizontal point at the same height. Suppose along a sequence of
shrinking amplitudes the trace has both reflections, hence their
product. The limiting rescaled trace would be invariant under the
horizontal half turn by compactness and uniform convergence on each
regularized transfer as in axis §8. On an open height interval just
below $`h_*`$ this trace is a finite union of analytic graphs of horizontal
first variations over vertical height, from the two sides of each P
hit. The negative of any descending graph must agree identically with
one of the graphs on this interval (zeros of nonidentical analytic
functions are isolated). Use signed physical time from the corresponding
vertical apex. Height there is even and strictly monotone on each
side, so the agreement is either at equal times or at opposite times.
These horizontal variations solve the linearized Hill equations
```math
\ddot x=2\dot y+(3-z^{-3})x,\qquad
\ddot y=-2\dot x-z^{-3}y
```
on the vertical arc. Time shifts from varying parameters contribute
nothing to them since the base horizontal motion is identically
zero. Agreement at opposite times would force both velocities to
vanish by subtracting the reversed equations, hence the variations
to vanish by nonconstant height. At equal times it forces opposite
horizontal states at P by analytic continuation, hence opposite
section tangents by the nonsingular momentum formulas. Both are
impossible since the driver component is a nonzero rotation of odd
order. Thus each odd branch has only the stated vertical reflection.
The even branches are distinct by the two possible $R_1$ phases on
a primitive orbit. They differ by half a period and have the same
height since that translation acts by $Z$. The two entries have
disjoint limiting $R_1$ heights. This proves all geometric conclusions.

## Certified computation

We use the axis theorem's formulas (3)–(10), (14) and its section
arguments, and the [exceptional heights proof](../hill-problem-exceptional-heights/proof.md)
as lemmas. Specifically we use the event table's arc and sign
information, simple zeros, bracket endpoints, and the nonexistence of
other heights with an index in $(-1,1)$. Thus the coverage needed for
two real indices in $[-1,1]$ with one in the interior is contained in
```math
0<e\le 47/100,\qquad 1057/1000\le e\le1071/1000.
```
This follows by squaring the endpoint inequalities at events 4,
18 and 19 using $2e^2=h^3$. Other heights with a resonant index
and a hyperbolic companion need only the nonstationary inactive
argument. Event 19 has already been treated separately. We do not
assume the companion is ever exactly resonant or that any event angle
is rational.

The new computations are integer interval proofs. Use [build.sh](build.sh)
to generate the six data files and [verify.py](verify.py) for the
inequalities. Details follow so that the error constants and decisions
can be checked independently.

### One parameter sample

[sample.cpp](sample.cpp) is generated from the event proof's
[transfer.cpp](../hill-problem-exceptional-heights/transfer.cpp) by
[make_sampler.py](make_sampler.py), adding [extra.hpp](extra.hpp)
and using only mode zero. Balls have integer midpoint and radius
in units $2^{-320}$ using GMP with the same Linux LP64 ABI as the
earlier proof. Addition is exact, multiplication pays for the product
of radii and both cross terms plus two units for flooring, and positive
integer division also pads by two units. Positive inverse and square
root use the low endpoint rounded down as center and the rounded-up
high endpoint minus center as radius. Parameter samples are rationals
rounded down with one unit radius.

On the first part of the quarter turn use $u=\sin\phi$ from 0 to
$4/5$, on the second $u=\cos\phi$ from $3/5$ to 0. Subdivide and use
$t\in[0,1]$ increasing, $u$ affine with absolute slope $l$.
Write $f=1-u^2$, $w=m^2$ (so $w=f$ on the first part and $u^2$
on the second), $D^2=1+e^2(w+w^2)$, $`Q_*=fD^2`$,
$G=1+2e^2 w^3$. Then
```math
d\phi/dt=l/\sqrt{Q_*},\qquad mn/D=uf/\sqrt{Q_*}.
```
The polynomial matrix numerator $H$ in $`\Psi'=H\Psi/\sqrt{Q_*}`$
is axis (5)'s numerator times $l$. On the disk $|t|\le3$,
the sampler checks by sums of absolute coefficients times powers of 3
that $|u|\le2$, $|w|,|1-w|,|f|\le4$ and
$\Re D^2,\Re G\ge1/4$, $`\Re Q_*\ge1/8`$. It also checks
$`\|H\|_\infty^2\le4\inf\Re Q_*`$ by the row sums and the constant
term minus the absolute variation. Failure causes bisection.

With $`C=\Psi/\sqrt{Q_*}`$ the two recurrences are coefficient matching
in $\Psi'=HC$, $`Q_* C'=H\Psi-Q_*'C/2`$. Store through degree
124 and use Horner evaluation. At each point in $[0,1]$ and at the end,
the Taylor tail in each entry is bounded by
$`729 b_* 3^{-124}`$ where $`b_*`$ bounds each initial entry on this step.
Indeed radial integration on the disk gives entry bound
$`\exp(6)b_*<405 b_*`$ by Gronwall column by column. Sum Cauchy's
bounds for the remaining terms. This reproduces the base transfer
proof with the additional interior evaluations.

We integrate every coefficient of $`H_4(\phi,\Psi\xi)\,d\phi/dt`$.
The implementation uses real polynomial extensions of the formulas
(no complex conjugation of the independent variable). The two-index
and four-index arrays give ordinary monomial coefficients in
nondecreasing index order. In [extra.hpp](extra.hpp), `wd` is
$wd$, `s` is $wd+Q$ with $Q=|B|^2$, and `mn` stands for $mn/D$.
The three products added are exactly the terms involving $L$,
the square in $s$, and the $X^2$ term, with common scalar
$`l/(2\sqrt{Q_*})`$ times the quadrature weight.

Here is an explicit bound on the disk. In a scalar majorant replace
each transverse linear form by 1, using absolute operations on products
before expanding. Thus $Q,|Y|^2,L$ cost at most 2 each. With
$|e|\le1.1$ we can bound $k$ by 62,
$d$ by $`4(2+124+12\cdot1.21\cdot16+4\cdot1.1\cdot4\cdot2)<2048`$,
$wd+Q$ by 8194 and $mn/D$ by 24. Substitution in $2D H_4$
and multiplication by $`l/(2\sqrt{Q_*})`$ costs less than $2^{32}$.
Each quartic coefficient is consequently bounded by
$`2^{32}\cdot24(405 b_*)^4\le 2^{75} b_*^4`$, since there are at most
24 assignments of the indices to four linear forms.

[quadrature.py](quadrature.py) takes 68 distinct dyadic nodes in
$(0,1)$, integrates the Lagrange basis exactly by synthetic division
and fractions, and encloses each weight by a ball of radius one unit.
Only the resulting dyadics are used. It checks for the monic node
polynomial $P$ that $\max_{[0,1]}|P|\le2^{6-136}$ by 4096 equal
cells, maximizing each factor separately. On $|t|=3$ its modulus
is at least $2^{68}$. The Cauchy interpolation formula, obtained by
integrating $g(z)P(t)/((z-t)P(z))$ around this circle and taking
residues, bounds the interpolation error by the disk bound times
$(3/2)2^{6-204}$. The same bound applies after integration over unit
length. We therefore add $`2^{82-204} b_*^4`$ rounded up per coefficient
and step, as in the last lines of `add_step`.

### Enclosure over parameter intervals

[schedule.py](schedule.py) uses the following intervals in $e$,
with affine parameter $x\in[-1,1]$ from left to right.
```math
[-1,1]/16,\ [1,3]/16,\ [3,5]/16,\ [5,7]/16,\ [7,8]/16,
\ [1.05,1.075].
```
On the last interval we make the fixed symplectic substitution
$(X,W,Y_1,Y_2)\mapsto(X,W,Y_1-W,Y_2-X)$ at P to improve conditioning.
It commutes with $R$. Thus $F$ is right multiplied by this substitution,
$U$ is composed with it, and $M$ is conjugated automatically by the
return formula. P velocity tests undo the shear. The array transformation
uses direct binomial expansion.

For each entry of $F$ and monomial coefficient of $U$ after any
substitution, take the bound $10^{13}$ on the first slab and
$10^{33}$ on all others on the disk $|x|\le6$.
Here are details. On the first five disks $|\Im e|\le3/8$,
$|e|\le3/4$, with $|e|\le3/8$ on the first. Hence
$\Re D^2,\Re G\ge23/32$ along real $\phi$. On the last disk
$|e|\le1.14$, $\Re(e^2)>0$ so both lower bounds can be 1.
The solutions and integrals are holomorphic by the uniform iterated
integral expansion of the linear system and compactness. For
$E\ge|e|$, $d_0\le|D|$, integration of the row sums bounds each
entry before substitution by
```math
\exp\left[\frac{\pi}{2d_0}(1+E+\tfrac{35}{8}E^2)\right]
```
using the means of $m^2,m^4$. This is less than 42 on the first
disk and less than $3\cdot10^5$ on all disks, with at most a
further factor 2 from the shear. For the scalar majorant above
with $|m|,|n|\le1$, $`1/|D|<1.2`$, $`1/|G|<1.4`$, use
$|d|\le1.4(2+2(1+4E^2)+12E^2+8E)$, at most 15 on the first
and 56 on all disks. The scalar majorant for $H_4$ itself is below
$10^3$ and $10^5$ respectively by substitution. Multiplying by
24, the fourth power of the entry bound and $\pi/2$ suffices.

[enclose.py](enclose.py) uses outward integer endpoints at the same
scale as the sampler, with integer floor and ceiling for products
and reciprocals, integer square roots and explicit padding.
The 52 interpolation abscissae are dyadic. The program verifies
their distinctness, range and the bound $64/2^{52}$ for the monic
node polynomial on $[-1,1]$ by 8192 cells. Pairing opposite-order
nodes $u,v$ gives $|uv|+6|u+v|\le1$ by direct check. Thus the
polynomial has modulus at least $35^{26}$ on $|x|=6$.
The Lagrange polynomial coefficients are enclosed by multiplication
and synthetic division. For disk bound $`M_*`$ the contour formula
above gives uniform error at most
$`2 M_* (64/2^{52})/35^{26}`$, and the derivative error is bounded
by this times $52^2+1$ by Markov's polynomial inequality on the
node polynomial and differentiation of the Cauchy kernel. Derivatives
in $e$ divide by the slab half-width.

On slab zero we instead enclose the interpolation error on
$|x|\le3/2$ by $`\eta=2 M_* ((13/4)/35)^{26}`$ using the same pairs.
The Taylor coefficient errors are bounded by
$\eta(3/2)^{-j}$. The tail from degree 52 is folded into that slot
with bound $6\eta(3/2)^{-52}$, sufficient also for evaluation of
the derivative on $[-1,1]$ since $`\sum_{r\ge0}(1+r/52)(2/3)^r<6`$.
For products at a fixed $x$ the folded coefficient can be chosen to
give the exact value there. Lower coefficients still enclose their
actual Taylor values, permitting removal of proven zero terms.

On this first slab the entries $g_0,a_0,b_0$ vanish to order at
least three by axis §4. Compute them by polynomial products divided
by $x^3$ to get the two slopes, restoring the factor for the indices.
The off-block entries of $M$ vanish at zero and are divided by $e$.
The $R$-even part of $U$ vanishes to order at least two. Indeed at
zero $H_4=0$, and in its first derivative only
$-2(m^2 d+Q)L$ survives. Under the zero-parameter linear flow the
angular momentum $L$ and sum of squares are constant and
$B(\phi)=mB(0)+nY(0)$. The integral of the resulting
$m^2d+Q$ is $B(0)\cdot Y(0)$ as the $n^2-m^2$ term integrates to
zero. The product with $L$ is $R$-odd. Thus one may divide the
even coefficients by $e^2$. With the rescaled $b,c$, this computes
$A,B,C$ divided by $e^4$, preserving the determinant sign. On this
slab the strict tests
$4v(1-v^2)>2\sqrt{\Delta_0}$ for both indices are made after
division by $e^2$, up to and including the limiting test at zero.
They exclude quarters, opposite indices and both third harmonics,
as $4v^3-3v=v-4v(1-v^2)$.

### Verification logic

[pieces.py](pieces.py) implements the formulas for the two frames,
weights and quartic contractions. Square roots of $\Delta_0$ need
only enclose the real-index part of a box, so the radicand is clipped
at zero. The sign of $b-c$ supplies $\operatorname{sgn}(b)$ in the
elliptic interior and its continuous limiting sign where needed.
[scan.py](scan.py) covers the two closed ranges specified above, with
the right limit at zero, by subdivision. A box that cannot pass must
be split and both children proved, with a hard assertion on the depth.
No box is discarded for a small divisor.

* On every accepted box, including possible relations, the scan
  proves $`4AC-B^2<0`$ for the independent average wherever the
  two indices are elliptic. There are 614 terminal boxes across
  the six slabs. The separate
  event checks handle the stationary and boundary cases.
* In possible quarter boxes it demands the appropriate strict detuning.
  For possible other relations it first demands separation from all
  other tests, nonzero weights and $v_1>-1$. [relations.py](relations.py)
  checks both signs for opposite indices. In the third harmonic case
  it orders the modes by driver, uses the Chebyshev recurrence for
  the order test, and evaluates $T$ by averaging over distinct
  permutations of each monomial. A rational grid and bisection provide
  the bracket for the cubic and interval Horner evaluation checks its
  endpoint signs and derivative. The geometry checks use the entire
  final bracket. In particular the certificate does not approximate a
  near resonance by an equality. It proves an implication for every
  height where the relation holds.
* [events.py](events.py) uses the full published height brackets of
  width $10^{-8}$ for events 1,2,4,18. It also checks $s_1\ne0$ at
  event 1 and $s_2\ne0$ at events 4 and 18. The checks at event 2
  use the full $U$, including the odd part.

All replay commands and the resulting log are in [README.md](README.md).
