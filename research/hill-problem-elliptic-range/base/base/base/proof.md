# Two local families at an eighth iterate in the spatial Hill problem

## 1. Result and conventions

Use the limiting Hamiltonian of [Aydin and Batkhin, §2.1](https://arxiv.org/pdf/2410.21245v2#page=5),
with $q=(x,y,z)$, $r=|q|$,

$$
 H=\tfrac12|p|^2-1/r+yp_x-xp_y+\tfrac12(r^2-3x^2),
 \qquad \Gamma=-2H.
$$

Write $R_1,R_3$ for their (6),(9), the reversers reflecting positions
in $y=0,x=0$ respectively and momenta by the negatives of these
reflections. Write $Z=R_1 R_3$ for rotation by $\pi$ about the vertical.
We use the two planes as in their Step 5 and the paragraph before the
conjecture in [§2.4.2](https://arxiv.org/pdf/2410.21245v2#page=12).
Their printed subscript 2 in the conjecture cannot give the specified
apex geometry. The fixed set of (7) has $z=0$.

**Theorem.** Parameterize the upper rectilinear collision orbit by its
maximum height $h$, so $\Gamma=g(h)=2/h-h^2$. In the closed interval
$$
 I=[0.4253432181042,0.4253432181044]
$$
there is exactly one $h_*$ for which a stability index equals
$\cos(2\pi/8)=1/\sqrt2$. It lies in the interior, with
$4.5211682274<g(h_*)<4.5211682275$. The crossing is simple.
Let $T_*$ be its physical time between successive maxima after collision
regularization.

There are two distinct local families of collision-free spatial periodic
orbits limiting to its eighth traversal. Each has a real analytic
parametrization in regularized section coordinates through zero amplitude.
For all sufficiently small nonzero amplitudes the physical orbit has
least period $T$ satisfying $T\to8T_*$ as amplitude tends to zero.
There is an $R_1$ crossing and a quarter period later an $R_3$ crossing.
The velocities there are nonzero and orthogonal to the respective
planes. For one family both positions tend to $(0,0,h_*)$. For the other
both tend to $(0,0,0)$. Signed amplitudes of opposite sign in the same
parametrization describe a single orbit up to time shift. Local uniqueness
holds for each indicated two-return shooting problem near its critical
point, modulo this identification. No classification of nonsymmetric
orbits, quantitative continuation distance or global uniqueness in energy
is asserted.

### Structure of the proof

Only a linear initial value problem with a parameter derivative needs
validated integration. A simple zero of a determinant gives an invertible
two-variable implicit equation after division by amplitude. An
injective position projection at a second section rules out collisions,
even though there is no uniform positive distance from collision as
amplitude tends to zero. Sections, return counts and convergence below
are in the regularized space modulo the circle action. We justify the
passage back to physical orbits.

## 2. A regularization regular at both sections

Identify a horizontal pair with a complex number. Use $u=(a,b)$,
$w=(v,c)$ in $\mathbb C^2$ with the real Euclidean pairing, and put
$$
 x+iy=2\bar a b,\quad z=|a|^2-|b|^2,\quad
 r=|a|^2+|b|^2,\quad J=\Im(\bar a v+\bar b c).
$$
This is a choice of KS coordinates. We derive the needed formulas to
fix the signs and time normalization. Write $Q$ for the position map.
Away from $u=0$, its three differential rows are orthogonal of squared
norm $4r$ by differentiation, with common kernel spanned by $iu$.
The fibres are common phase circles, as follows by recovering $|a|,|b|$
and the relative phase. Thus $J=0$ is equivalent there to
$$
 2w=DQ(u)^T p,\quad
 p=DQ(u)w/(2r),\qquad p_x+ip_y=(\bar v b+\bar a c)/r .
$$
In particular $|w|^2=r|p|^2$. The lifted infinitesimal rotation
$(-ia/2,ib/2)$ gives $xp_y-yp_x=L=\Im(\bar b c-\bar a v)$.
Take the Hamiltonian with canonical variables $u,w$
$$
 K=\tfrac12|w|^2-1+\tfrac12\Gamma r+\tfrac12 r(r^2-3x^2)-rL .
$$
It preserves $J$ since the latter generates common phase and $K$ is
invariant. On $J=K=0$, the motion projects for $r>0$ to Hill motion with
$dt/ds=2r$, where $s$ is regularized time. Indeed the pullback of
$p\cdot dq$ is $2w\cdot du$ on $J=0$ and $K=r(H+\Gamma/2)$ there.
Taking exterior derivatives and testing the Hamilton equations against
all tangent vectors to $J=0$ gives the asserted factor since the
projection is a submersion. The phase action on pairs $(u,w)$ remains
free at $u=0$ on $K=0$ since $|w|^2=2$ there.

We can subtract $ir(u,w)$ from the equations without changing the
quotient flow, by a common phase rotation depending on time. Direct
differentiation gives, with $D_0=\Gamma+3r^2-3x^2-2L$,
$$
 a'=v,\quad b'=c-2irb,\quad
 v'=-D_0 a+6rx b,\quad c'=-D_0 b+6rx a-2ir c .                 \tag{1}
$$
The lifts of $R_1$ and $Z$ are respectively
$(u,w)\mapsto(\bar u,-\bar w)$ and
$(a,b,v,c)\mapsto(a,-b,v,-c)$. They reverse and preserve (1),
respectively, and preserve the constraints. These facts also give the
lift of $R_3$. All the equations are real polynomial.

On the vertical orbit take $b=c=0$, $a=A$, $v=V$ real, starting at
$A=\sqrt h,V=0$. Then
$$
 A'=V,\quad V'=-g A-3 A^5,\quad V^2=2-g A^2-A^6 .
$$
The physical configuration goes from the apex to the origin and back by
the time $(A,V)$ reaches $(-\sqrt h,0)$, the same point modulo phase.
This is its primitive regularized period by strict descent between
turns. For $A=\sqrt h\cos\phi$ on this arc,
$$
 \phi' = D(\phi)=\sqrt{2/h+h^2(\cos^2\phi+\cos^4\phi)},\qquad
 T(h)=\int_0^\pi 2h\cos^2\phi\,d\phi/D(\phi).
                                                               \tag{2}
$$
These expressions follow by factoring $V^2$ and extend to the turns.
In particular $T_*=T(h_*)$.

Work at fixed $g(h)$ with two local sections in the quotient.

* At $P$ (apex), choose phase so $a>0$ is real and set $\Re v=0$.
  At the vertical point the derivative of this section condition is
  $-g\sqrt h-3h^{5/2}\ne0$. Solve $J=K=0$ for $\Im v,a$.
  The diagonal derivatives are $\sqrt h$ and $g\sqrt h+3h^{5/2}$,
  with cross derivatives zero there.
* At $C$ (collision on the vertical orbit), choose phase so $v<0$ is
  real and set $\Re a=0$. The section derivative is $-\sqrt2$.
  Solve for $\Im a,v$ with diagonal derivatives $\sqrt2,-\sqrt2$
  and cross derivatives zero there. In particular
  $$ a=i\eta,\qquad \eta=\Im(\bar b c)/v .                    \tag{3} $$

Phase adjustment differentiates to a purely imaginary change on the
real vertical variables and leaves the stated real derivatives unchanged.
The analytic implicit function theorem gives coordinates
$X=(\Re b,\Im b,\Re c,\Im c)$ on each section. The solved variables have
zero first variation in $X$ by $Z$ symmetry. On both sections $Z=-I$.
With $R=\operatorname{diag}(1,-1,-1,1)$, $R_1$ acts by $R$ at $P$
and $-R$ at $C$ (an extra phase $-1$ restores the sign of $v$).
$R_3$ acts by the opposite matrix in each case.

Transversality, analytic dependence for a polynomial ODE over a compact
solution segment, and the analytic implicit function theorem give
analytic passage maps from $P$ to $C$ and from $C$ to $P$, depending on
$h$. Shrinking neighborhoods ensures that any fixed finite number of
these passages is defined. These are consecutive local hits. Indeed the
vertical orbit stays outside sufficiently small section neighborhoods
on the compact complement of small time intervals about its hits.
Within each time interval the section equation is strictly monotone
in its phase chart. Both facts persist under small changes in data.
This observation applies also at the ends of a segment by extending
slightly in time.

## 3. Linear data and symmetry

Along the vertical orbit in (1), the transverse variations
$(B,W)=(\delta b,\delta c)$ satisfy a closed system given by
$$
 B'=W-2i A^2 B,\qquad
 W'=-(g+3A^4)B+12 A^4\Re B-2i A^2 W .                       \tag{4}
$$
Corrections to event time and phase have no transverse effect at first
order since the vertical transverse variables vanish identically.
Let $F$ be the fundamental matrix from the apex to first collision in
the real order of $X$. No sign adjustment is needed on this first
passage. The next passage has derivative $-R F^{-1}R$ by time reversal
with the two section actions. Put
$$
 G=R F^{-1}R,\qquad M=-GF,\qquad N=-FG=F M F^{-1}.             \tag{5}
$$
Thus $M,N$ are the first return derivatives at $P,C$ respectively.
Equivalently, $G$ is the transfer along the upward segment starting
at $A=0,V=+\sqrt2$ and ending at $A=\sqrt h$. This follows by
$s$ reversal and conjugation with $R$ in (4). The sign in front of $G$
in the section map accounts for phase. Omitting it would change the
stability indices.

At $P$, the physical coordinates are regular and the fixed-energy
section is transverse to the flow. Hence the eigenvalues of $M$ are
the reduced multipliers (linearization modulo flow at fixed energy).
This also follows by varying the hitting time, which only adds a flow
vector at the endpoint. In conventions with the full monodromy, the
flow direction and energy quotient contribute two unit eigenvalues
by autonomy and energy conservation. A fixed physical time map across
the regularized arc near the apex exists analytically by (1) and the
time integral, whose endpoint derivative is nonzero. Consequently
the half sums of reciprocal transverse pairs used below agree with
the stability indices in §2.3, Step 4, as one may also check by
substitution in the trace formula there. In detail, for half sums
$\sigma,\tau$ the full traces of the matrix and its square are
$2+2(\sigma+\tau)$ and $4(\sigma^2+\tau^2)-2$. This makes the
discriminant of Step 4 equal to $4(\sigma-\tau)^2$.

Both return matrices are symplectic for the standard $(B,W)$ pairing.
Indeed the real generator in (4) has opposite-transpose diagonal blocks
and symmetric off-diagonal blocks. Thus $F$ is symplectic and $R$ is
antisymplectic. Both $U=M,N$ satisfy $RUR=U^{-1}$ by (5).
Let $E_+$ have coordinates $(\Re B,\Im W)$ and $E_-$ have
$(\Im B,\Re W)$, i.e. indices $(0,3),(1,2)$ starting at zero.
Define
$$
 S_U=(U+U^{-1})/2 .
$$
It is block diagonal on $E_+\oplus E_-$, with blocks equal to the
corresponding diagonal blocks of $U$. It is self-adjoint for the
symplectic pairing since $U$ has adjoint $U^{-1}$. The two spaces
are Lagrangian and paired nondegenerately, so the blocks have the same
characteristic polynomial (transpose in dual bases). Conjugacy by $F$
identifies the two return spectra as well. Denote the roots of the
$M$ plus block by $\sigma<\tau$, real and distinct by §4.

For $\lambda=\sigma,\tau$ the $\lambda$-eigenspace of $S_U$ is a
two-plane comprising one line in each block. It is invariant under
$U$, which there satisfies $U^2-2\lambda U+I=0$. Since
$-1<\lambda<1$, the two eigenvalues of this real restriction are
$\lambda\pm i\sqrt{1-\lambda^2}$. In particular at the crossing the
$\sigma$ pair is primitive of order eight and the $\tau$ pair is not an
eighth root pair. On either symmetry space $E$ with projection $\Pi_E$
along the other, writing $D_E=S_U|_E$, we have
$$
 \Pi_E U^2|_E=2D_E^2-I                                         \tag{6}
$$
by averaging $U^2$ with $U^{-2}=RU^2R$.

## 4. The finite lemma

The two standalone integer verifications below establish the following
bounds. All terminating decimals in this proof are exact rationals.
Throughout $I$,
$$
 4.5211682274<g<4.5211682275,\qquad
 .70<\sigma<.71,\qquad .90736<\tau<.90738,\qquad
 .1994<d\sigma/d\Gamma<.1996 .
$$
At the left endpoint $\sigma-1/\sqrt2>0$ and at the right endpoint
$\sigma-1/\sqrt2<0$. Since $g'=-2/h^2-2h<0$, there is a unique
crossing in $I$ with nonzero $h$ derivative. The other index never
equals the target there.

At $h_*$ the following table bounds the $\sigma$ line in each block.
Its coordinates are $(1,k)$, with
$k=(\sigma-U_{ii})/U_{ij}$ for the indicated indices. The denominator
has the displayed sign throughout $I$.

| $U$ | $(i,j)$ | sign | open interval for $k$ |
|---|---|---|---|
| $M$ | $(0,3)$ | $-$ | $(2.23,2.24)$ |
| $M$ | $(1,2)$ | $+$ | $(-3.29,-3.28)$ |
| $N$ | $(0,3)$ | $-$ | $(1.31,1.32)$ |
| $N$ | $(1,2)$ | $+$ | $(-1.96,-1.95)$ |

In particular on the entire resonant plane of $N$, projection to $B$
is an isomorphism. This is stronger than checking one near miss at
one passage.

## 5. Bifurcation and closing up

Choose either section and write $\mathcal P_h$ for its first return
map. Take $E$ to be the fixed space of $R_1$ there, and $E'$ the
opposite space, fixed by $R_3$. Thus $E=E_+$ at $P$ and $E=E_-$
at $C$. In the ordered coordinates on $E$ the shooting equation is
$$
 f_h(X)=\Pi_E\mathcal P_h^2(X)=0,\qquad X\in E.
$$
It is analytic and odd by $Z$, with trivial solution $X=0$ for all $h$.
Its derivative there is
$$
 H(h)=2D_E(h)^2-I=
 \begin{pmatrix}a_0&b_0\\c_0&d_0\end{pmatrix},\qquad
 \det H=(2\sigma^2-1)(2\tau^2-1).
$$
The off-diagonal $b_0=2(\sigma+\tau)U_{ij}$ is nonzero. The determinant
has a simple zero at $h_*$ since its derivative there is
$4\sigma\sigma'(2\tau^2-1)\ne0$. Its kernel there is precisely the
$\sigma$ line in the table.

Set $X=e(1,k)$ and divide $f_h(X)$ by $e$. Its convergent power series
has no pole since the constant term vanishes for every $(k,h)$, and
the extension is even in $e$. On this divided output apply the invertible
row operation
$$
 (p_1,p_2)\longmapsto(p_1,d_0 p_1-b_0 p_2).
$$
At $e=0$ the resulting function of $(e,k,h)$ takes the value
$(a_0+b_0 k,\det H)$. Its derivative in $(k,h)$ at the zero is upper
triangular with nonzero diagonal $b_0,(\det H)'$. The analytic implicit
function theorem yields unique local analytic $k(e),h(e)$, both even,
through the tabulated direction and critical height. This proves the
branch assertion without assuming a nonlinear twist coefficient.
All nearby nontrivial solutions of this shooting problem are included.
Otherwise along a sequence tending to $(X,h)=(0,h_*)$, normalize $X$
by its norm and pass to a convergent subsequence. Taylor expansion with
uniform first-order remainder gives a unit limit in $\ker H(h_*)$,
so its first component is nonzero and the ratios tend to the slope
just used. This contradicts the divided equation's local uniqueness.

On the section denote $R_1$ by $R_s$. Reversibility gives
$\mathcal P_h R_s\mathcal P_h=R_s$ where defined, and $Z$ commutes
with $\mathcal P_h$. Suppress $h$ and take $Y=\mathcal P^2 X$.
Then $R_s X=X$ and $R_s Y=Z Y$, hence
$$
 Z\mathcal P^4 X=\mathcal P^2 R_s\mathcal P^2 X=X,\qquad
 \mathcal P^8 X=X .
$$
When $e\ne0$, $\mathcal P^4 X=ZX=-X\ne X$. The least return count
divides eight by division with remainder and cannot divide four.
The opposite sign of $e$ is this fourth return. The two arcs between
$X$ and $Y$ and between $Y$ and $ZX$ have equal durations by reflection
at $Y$, and the second half repeats their durations by $Z$. These
equalities hold also for the physical time integral since $r$ is
invariant under both operations.

For clarity, the two passages defining the quarter-period shooting
condition are **two returns to the chosen section**. There are four
transfers between unlike sections in that interval. In particular
interchanging which plane is used first at that section just shifts
the starting point. One can also start the same proof in $E'$ and
use uniqueness there.

## 6. Collision clearance, spatial character and period

On either branch, the derivative of the initial data with respect to
$e$ in section coordinates at zero is the nonzero vector $(1,k(0))$
in $E$. Its $h$ variation vanishes by evenness. At every subsequent
$C$ hit in the eight returns the derivative is nonzero in the
$\sigma$ plane of $N$. Indeed the first such derivative is either the
initial vector at $C$ or its image under $F$ from $P$. The relation
$S_N F=F S_M$ and invariance under $N$ prove the assertion at all
hits. The $B$ projection in §4 now implies
$b=e B+O(e^2)$ with $B\ne0$ at each hit. There are only finitely many,
so all of them have $b\ne0$ simultaneously for all sufficiently small
$0<|e|$. A collision would require $a=b=0$. Outside the small time
intervals about the vertical collisions, $r$ stays bounded away from
zero by compactness and continuous dependence. Within any such interval
a collision would be the unique hit of $\Re a=0$ in the $C$ chart, just
excluded. Thus the whole regularized orbit projects to a nonsingular
physical orbit.

The time change is now strictly positive, and phase quotient and
physical phase space are in one-to-one correspondence at fixed energy
by §2. A shorter physical period would give a smaller positive return
count to the initial point since the section hits are consecutive.
Thus the period is least. The physical time integral varies continuously
with data over the eight returns and tends to $8T_*$. The section map
and regularized passages converge to those of the eighth iterate,
including at the collision phases. Position convergence can equally
be taken in normalized physical time. Indeed after rescaling to a common
regularized time interval the normalized time integrals converge uniformly
to a strictly increasing continuous map (the zeros of $r$ are isolated).
Their inverses converge uniformly by uniform continuity of the inverse
limit and monotonicity. This makes no assertion of momentum convergence
at a collision.

The derivative of $Y$ is $U^2$ applied to the initial direction.
It is nonzero in the opposite line of the same resonant plane.
Consequently at both endpoints of each shooting arc the signed
position component $\beta$ of $b$ in its allowed axis is of first order
in amplitude with nonzero coefficient. The other allowed component
of $(b,c)$, in $c$, is $k_0\beta+o(\beta)$ with $k_0$ the matching table
entry. The fixed sets imply normal velocity since $\dot q$ transforms
by minus the position reflection. We check it is nonzero.

* At $P$, for $R_1$ take $b=\beta$, $c$ imaginary. From the momentum
  formula in §2 and $\dot y=p_y-x$,
  $\dot y/\beta\to(k_0-2h_*)/\sqrt{h_*}$. For $R_3$ take
  $b=i\beta$, $c$ real. From $\dot x=p_x+y$,
  $\dot x/\beta\to(k_0+2h_*)/\sqrt{h_*}$. Both limits are nonzero
  by §4. At these two points respectively $x=2a\beta$ and $y=2a\beta$,
  and both heights tend to $h_*$.
* At $C$ the roles of the two axes in $b$ are reversed.
  For $R_1$ take $b=i\beta$, $c$ real, and for $R_3$ take
  $b=\beta$, $c$ imaginary. By (3), $\eta/\beta^2$ has a nonzero
  limit since $k_0\ne0$ and $v\to-\sqrt2$. Thus $x=2\eta\beta$
  or $y=-2\eta\beta$, respectively, is nonzero. We have
  $r=\beta^2+O(\beta^4)$, $z=-\beta^2+O(\beta^4)$.
  The formula for $p_x+ip_y$ gives $\beta\dot y\to-\sqrt2$ for
  $R_1$ and $\beta\dot x\to-\sqrt2$ for $R_3$. Both positions tend
  to the origin.

In fact no affine plane contains the orbit. The differences of positions
at the two endpoints with their half-period translates span the two
horizontal directions. The heights vary since there are both $P$ hits
near $h_*$ and $C$ hits near zero. Finally an orbit cannot occur in
both families. Two phases fixed by the same reverser on a primitive
periodic orbit differ by zero or half a period modulo the period, since
the composition of the corresponding time reflections is a translation.
The half-period shift preserves height by $Z$. The $R_1$ heights of
the two families are in disjoint neighborhoods for small amplitude.

## 7. Verification of the finite lemma

Both programs take the same 34 integers in **certificate.txt**. The first
two divided by $10^{13}$ are the endpoints of $I$. The next 16 and last
16 in row order give centers for $F$ and $dF/dh$ respectively in units
of $10^{-5}$, with allowed error strictly less than one such unit over
$I$. These deliberately coarse witnesses come from a separate exploratory
calculation. Both programs recompute enclosures, test the witnesses and
use their own tighter results for all ensuing tests. No precision is
inferred from the probes or from agreement between the programs.

All operations on bounds in the checkers are integer operations.
An endpoint pair represents the closed interval obtained by dividing
by $10^{53}$ in **check.py**, or $2^{166}$ in **verify.py**.
Addition and subtraction are exact. Products use the least and greatest
of four products with floor division for lower bounds and negated floor
division of the negative for upper bounds. Right shift of signed Python
integers is floor division by a power of two. Reciprocation reverses
endpoints on either component off zero. Square roots take the integer
floor root after multiplying the endpoint numerator by the scale,
adding one on the upper side. All domain and sign tests must succeed.
These rules enclose exact real operations by monotonicity and the
endpoint extrema of bilinear functions. All computations are over
arbitrary-length integers. No floating point library, compiler rounding
mode, event-time estimate or data from a paper is required.

### 7.1 Descending transfer via half-angle and analytic tails

In **check.py** a Jet is an interval for a function and one for its
$h$ derivative. The operations implement value and derivative rules
on the full input interval. Put $t=\tan(\phi/2)$, $d=1+t^2$,
$n=1-t^2$, $z=h(n/d)^2$. From (2) and (4) the system matrix for
$0\le t\le1$ is
$$
 \mathcal A=\frac{2}{dD}
 \begin{pmatrix}
 0&2z&1&0\\ -2z&0&0&1\\
 9z^2-g&0&0&2z\\0&-3z^2-g&-2z&0
 \end{pmatrix}.
$$
To generate Taylor coefficients let
$$
 \mathcal D=(2/h)d^4+h^2(n^2d^2+n^4),\qquad \mathcal Q=d^6\mathcal D .
$$
Multiplying $\mathcal A$ by $\sqrt{\mathcal Q}$ replaces its four quantities
$1,2z,9z^2-g,-3z^2-g$ inside the common factor by
$2d^4,4h n^2d^2,18h^2n^4-2gd^4,-6h^2n^4-2gd^4$ respectively,
with no common factor left. At each step start, expand in the displacement
and write $Q_j$ for the coefficients of $\mathcal Q$ in that expansion.
The coefficients $s_j$ of its inverse square root obey
$$
 s_0=1/\sqrt{Q_0},\qquad
 2k Q_0 s_k=\sum_{j=1}^k(j-2k)Q_j s_{k-j},
$$
from $2\mathcal Q s'+\mathcal Q' s=0$. Multiplication yields the coefficients
$\mathcal A_j$. With $Y_0$ the incoming column, compute
$(k+1)Y_{k+1}=\sum_{j=0}^k\mathcal A_j Y_{k-j}$ through degree 32.
The program uses 32 steps of length $1/32$ and Horner evaluation.

Here is a uniform analytic remainder proof, also for the differentiated
series. For complex displacement $|\delta|\le1/4$ about any real
$t_0\in[0,1]$, the triangle inequality gives
$$
 |d|\ge 1+t_0^2-t_0/2-1/16\ge7/8,\qquad
 |n|\le1-t_0^2+t_0/2+1/16\le9/8.
$$
Use $.425<h<.426$. Then $|(n/d)^2|<1.66$, $|z|<.71$ and
$|D^2-2/h|\le .426^2(1.66+1.66^2)$, so the square root extends
holomorphically with $|D|>1.9$. Also $g<4.53$, $|g'|<12$ and
$|\partial_h D^2|\le 2/.425^2+2(.426)(1.66+1.66^2)<15$.
In max row-sum norm,
$$
 \|\mathcal A\|\le\frac{2(2(.71)+4.53+9(.71)^2)}{(7/8)1.9}<14,\qquad
 \|\partial_h\mathcal A\|\le
 \frac{2(2(1.66)+12+18(.71)(1.66))}{(7/8)1.9}
 +\frac{14(15)}{2(1.9)^2}<100 .
$$
The routine **disk_estimates** checks the rational bounds used here.
The strict norm bounds persist on a slightly larger disk by continuity.
Each incoming column is checked to have sup norm below 4 with derivative
below 16. On radial segments of length $\ell\le1/4$, the fundamental
solution norm from any intermediate point is bounded by the exponential
of 14 times the remaining length by the integral equation. Thus the column
and its derivative are bounded by $4e^{14\ell}$ and
$e^{14\ell}(16+400\ell)$ respectively by variation of constants. Both
are below $2^{16}$ (even $e^4<3^4$ suffices). The analytic linear
system and its differentiated system have holomorphic solutions on the
disk, for example by uniformly converging iterated integration along
segments with the exponential-series majorant. Cauchy's estimate
therefore bounds each omitted coefficient of order $k$ by
$2^{16}4^k$. The error added to **each** component, including each
parameter derivative, is rounded up from
$$
 2^{16}(1/8)^{33}/(1-1/8).
$$
This inductively validates $F,F_h$. The inverse is computed as
$-J_0 F^T J_0$ for the standard symplectic matrix $J_0$.
After (5) the two indices and their derivatives follow from the quadratic
formula on the plus block. Division by $g'$ gives the crossing derivative.
The checker encloses the two endpoint differences from $1/\sqrt2$
using a second solve at the midpoint and the mean value theorem with
the entire-interval derivative. It checks the slope ratios using the
enclosed smaller index. All inequality tests are strict.

### 7.2 Ascending transfer via a real time event and Taylor's theorem

**verify.py** uses neither the half-angle equation nor an analytic
tail estimate. It integrates the scalar oscillator and (4) from
$A=0,V=\sqrt2$ with identity initial matrix, taking partial derivatives
with respect to $\Gamma$ at fixed regularized time. All initial partials
are zero. The matrix uses the order $(\Re B,\Re W,\Im B,\Im W)$ until
the end of the integration. Thus the first two rows couple to the last
two via $+2A^2$, the last two to the first two via $-2A^2$. Within
each pair the first row differentiates to the second, and the second
to the first multiplied by $-\Gamma+9A^4$ or $-\Gamma-3A^4$
respectively, in addition to the coupling.

In detail, the extended polynomial system comprises these 18 scalar
equations and their 18 differentiated equations. With $z=A^2,w=z^2$
and a dot denoting the partial derivative, the latter use
$\dot z=2A\dot A,\ \dot w=2z\dot z,\ \dot\Gamma=1$ and the product
rule. The routine **coefficients** computes ordinary Taylor coefficients
including the factorial divisor by the following induction. Start with
the state at order zero. At order $j$ form products by convolution
through $j$, then append the order $j$ right side divided by $j+1$.
Rows appended earlier in the same iteration never contribute above
order $j$. This works on an interval box of possible initial values by
inclusion arithmetic, since all coefficient functions are polynomials
in the extended data and parameter with rational coefficients.

For a step of length $\Delta=1/64$, let $X_0$ be the incoming box.
For the extended field $f$, the code enlarges a trial box $B_0$ until
$$
 X_0+[0,\Delta]f(B_0)\subset\operatorname{int} B_0.
$$
Failure aborts. The integral equation rules out a first exit, and
boundedness allows continuation throughout the step. For any
$0\le s\le\Delta$, Taylor's theorem with real Lagrange remainder
componentwise now gives an enclosure by orders 0 through 18 computed
at $X_0$, plus $s^{19}$ times coefficient 19 computed on $B_0$.
This follows by restarting the autonomous equation at the intermediate
Taylor remainder point. The same bound applies to all 36 variables.
The method evaluates these polynomials at the step endpoint until a
positive-to-negative $V$ bracket is found.

The event step is required to have zero-based index from 40 through 49.
The first turn has time $\int_0^{\pi/2}1/D\,d\phi$ by symmetry of (2),
with $2<D<2.3$. The following turn takes three times the first turn
time measured from the initial collision, by oscillator symmetry.
In particular there is only one possible zero of $V$ before $50/64$.
For the bracket $L$ relative to its step start and midpoint $m$, the
mean value theorem retains each true event in
$$
 L\ \cap\ \big(m-V(m)/V'(L)\big).
$$
The acceleration enclosure is checked negative at every refinement.
The event exists for every parameter by the endpoint signs. No
accuracy assumption on the final event interval is required.

At this enclosure let $Y$ denote the transfer and $s_*$ the event time.
The total derivative used is
$$
 \frac{ds_*}{d\Gamma}=-\frac{\dot V}{V'},\qquad
 \frac{dG}{d\Gamma}=\dot Y+Y'\frac{ds_*}{d\Gamma}.
$$
After reordering, compute $H_0=G^{-1}$ by signed complementary minors
since (4) has trace zero and hence $\det G=1$. Then
$F=R H_0 R$ and $dF/d\Gamma=-R H_0(dG/d\Gamma)H_0 R$.
Multiplication by $g'$ gives the derivative for the certificate.

For the plus block $D_+$ of $M$, write $p(x)=x^2-lx+m$ with
$l=\operatorname{tr}D_+$ and $m=\det D_+$. Signs at
$.70710,.70711,.90736,.90738$ isolate the two roots and
$$
 d\sigma/d\Gamma=(\sigma\,dl/d\Gamma-dm/d\Gamma)/(2\sigma-l).
$$
At the critical point use $1/\sqrt2$ in the eigenvector ratios. Two
further integrations at the height endpoints give respectively positive
and negative $p(1/\sqrt2)$, which are the required signs since the
second root is larger. The program verifies the remaining bounds
directly. Thus the same finite lemma has a second proof using a different
time variable, direction, parameter derivative, tail method and spectral
test.

## 8. Scope of verification

The finite lemma can be audited by reading either short integer program
with §7, then running it. Commands and negative controls are in README.md.
The analytical proof uses classical results on smooth and analytic
ODEs, the analytic implicit function theorem, elementary symplectic
linear algebra, Taylor's theorem and Cauchy's estimate. The Lean component
checks selected abstract implications in §§3–6. Details of its inputs
are given in lean/faithfulness.md. The complete theorem combines the
paper proof with the integer computations.
