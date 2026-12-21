# Resonant local families on the positive vertical axis of Hill's problem

## 1. Statement

Use the rotating Hamiltonian
$$
 H=\tfrac12|p|^2-1/r+yp_x-xp_y+\tfrac12(r^2-3x^2),
 \qquad Q=(x,y,z),\quad r=|Q|,\quad \Gamma=-2H .
$$
Let $R_1,R_3$ reflect position in $y=0,x=0$, respectively, and act
on momentum by the negatives of the same reflections. They reverse time.
Their product $Z$ is rotation by $\pi$ about the vertical axis. These
are the vertical planes preceding the conjecture in
[Aydin and Batkhin §2.4.2](https://arxiv.org/pdf/2410.21245#page=12).
We use their geometry throughout. The printed subscript 2 would impose
$z=0$ at a fixed point, incompatible with a positive apex limit.

Write $h>0$ for the upper vertical apex height,
$\Gamma=g(h)=2/h-h^2$, and $T(h)$ for the time from one apex to the
next on the regularized vertical orbit. The energy parameter is injective
since $g'<0$. The two indices are half sums of reciprocal transverse
multipliers, equivalently the roots of the quadratic in §3. Follow
each **simple real** root $\lambda$ while $-1<\lambda<1$ (an elliptic
arc), and put $u=\arccos(\lambda)/(2\pi)\in(0,1/2)$. We count arcs
with their branch labels.

**Theorem.** There is a single set $E\subset(0,\infty)$ finite in
every $(0,H_0]$, $H_0<\infty$, with the following properties.

Take a height $h_*\notin E$ on any such arc with
$$
 u(h_*)=p/q,\qquad \gcd(p,q)=1,\qquad q>2.                 \tag{1}
$$
Here $p$ in a fraction is an integer. Assume no multiplier of the
other index has $q$th power one. Then there are two distinct real
analytic germs in regularized sections through the $q$-fold orbit.
All sufficiently small nonzero amplitudes give collision-free orbits
in no affine plane, of least physical periods tending to $qT(h_*)$.
They have the following orthogonal crossings with nonzero velocities,
separated in forward time by the stated fractions of their least periods.

| $q$ | first germ | second germ | fraction |
|---|---|---|---|
| odd | P1 to C1 | P3 to C3 | $1/2$ |
| $2\bmod 4$ | P1 to C3 | P3 to C1 | $1/4$ |
| $0\bmod 4$ | P1 to P3 | C1 to C3 | $1/4$ |

P and C denote limiting positions $(0,0,h_*)$ and $0$. The subscript
specifies the corresponding $R_i$. Each odd family lacks the other
vertical reflection, even on position traces. Opposite amplitudes
are exchanged by $Z$ and give time translates exactly for even $q$.

For any compact interval $J\subset(0,\infty)$ take $E_J=E\cap J$.
Let $N_J(q)$ count qualifying **height–index pairs** in $J$ outside
$E_J$, with the companion exclusion just stated. Then
$$
 N_J(q)=\varphi(q)\sum_{\text{elliptic arcs in }J}\operatorname{Var}(u)
          +O_J(q^{2/3}+2^{\omega(q)}),                         \tag{2}
$$
where $\varphi$ is Euler's totient and $\omega$ counts distinct prime
divisors. Variation is taken separately along each arc, using one-sided
limits at open ends. Every interval of positive variation supplies
every sufficiently large denominator.
In fact (2) holds uniformly for intervals contained in $(0,H_0]$
with the constant allowed to depend on $H_0$. This includes intervals
open at zero.

The neighborhoods can depend on the resonance. We make no assertion of
global continuation or exhaustion of asymmetric families. We adapt the
[band proof](base/proof.md), deriving the nonidentity of **all** the
required analytic tests at small height. In particular the proof below
needs no numerical integration. The count uses lattice directions and
requires no uniform bound on curvature at the ends.

## 2. Phase quotient and sections for arbitrary height

We give the reduction to specify all signs and time factors. In real
canonical coordinates written as complex pairs $u_0=(a,b),w_0=(v,c)$
use the Kustaanheimo–Stiefel map and constraint
$$
 x+iy=2\bar a b,\quad z=|a|^2-|b|^2,\quad r=|a|^2+|b|^2,\qquad
 J_0=\Im(\bar a v+\bar b c)=0 .
$$
For $r>0$ differentiation gives $DQ\,DQ^T=4rI$ and
$\ker DQ=\mathbb R i u_0$. The fibres are common phases by recovering
the moduli and relative phase when both entries are nonzero. Thus
$w_0\perp iu_0$ gives mutually inverse formulas
$$
 2w_0=DQ^T p,\qquad p=DQ\,w_0/(2r),\qquad
 p_x+ip_y=(\bar v b+\bar a c)/r .
$$
In particular $|w_0|^2=r|p|^2$. Pairing with the lifted rotation
$(-ia/2,ib/2)$ gives $xp_y-yp_x=\ell=\Im(\bar b c-\bar a v)$.
The regularized Hamiltonian
$$
 K=\tfrac12|w_0|^2-1+\tfrac12\Gamma r+\tfrac12 r(r^2-3x^2)-r\ell
$$
is invariant under common phase and hence preserves its generator $J_0$.
On $J_0=0$ at $r>0$ we have $K=r(H+\Gamma/2)$ and the pullback of
$p\cdot dQ$ is $2w_0\cdot du_0$. On $K=0$ this gives the projected
Hill flow with $dt/ds=2r$, where $s$ is regularized time. Indeed,
test the two-form identity from the one-forms on the vector field
of $K$ and any tangent to $J_0=0$. There $dK=r\,dH$ on such tangents
at energy zero for $K$, and their projections span by the displayed
formulas. The phase action is free even at $r=0$ on $K=0$, where
$|w_0|^2=2$.

Subtracting the phase vector $ir(u_0,w_0)$ changes only the representative.
Real differentiation of $K$ then gives, with $D_0=\Gamma+3r^2-3x^2-2\ell$,
$$
 a'=v,\quad b'=c-2irb,\qquad
 v'=-D_0 a+6rx b,\quad c'=-D_0 b+6rx a-2ir c .              \tag{3}
$$
Substitution verifies the lifts $(\bar u_0,-\bar w_0)$ for $R_1$ and
$(a,-b,v,-c)$ for $Z$, reversing and preserving (3), respectively.
They preserve the constraint levels used here and $r$.

Here primes are derivatives in $s$. On the vertical solution
$a=A,v=V$ are real, $b=c=0$, and
$$
 A'=V,\quad V'=-g A-3A^5,\qquad V^2=2-g A^2-A^6 .
$$
Start at $A=\sqrt h,V=0$. With $A=\sqrt h\cos\phi$, factoring $V^2$
on the descending segment yields
$$
 D=\phi'=\sqrt{2/h+h^2(\cos^2\phi+\cos^4\phi)},\qquad
 T(h)=\int_0^\pi 2h\cos^2\phi\,\frac{d\phi}{D}.
$$
Indeed $V^2=h\sin^2\phi\,D^2$. The formulas extend through the turns
by substitution into the equations. The speed $D$ is positive at every
height. Strict descent gives a single collision at $\pi/2$ and first
return modulo phase at $\pi$, with phase change $-1$.

Use fixed-energy sections in the quotient.
At P set $a>0$ real by phase, $\Re v=0$. The section derivative is
$-\sqrt h(g+3h^2)\ne0$ since $g+3h^2=2/h+2h^2$.
The Jacobian of $(J_0,K)$ in $(\Im v,a)$ is diagonal at the base
point with entries $\sqrt h,\sqrt h(g+3h^2)$.
At C set $v<0$ real by phase, $\Re a=0$. The section derivative is
$-\sqrt2$ and the diagonal entries in $(\Im a,v)$ are
$\sqrt2,-\sqrt2$. In fact
$$
 a=i\eta,\qquad \eta=\Im(\bar b c)/v .                        \tag{4}
$$
Phase adjustment is analytic by division by a nonzero modulus and its
infinitesimal contribution is imaginary on real vertical variables.
The analytic implicit function theorem therefore gives local coordinates
$$
 \kappa=\sqrt{h/2},\qquad X=(\Re b,\Im b,\kappa\Re c,\kappa\Im c)
$$
at either section. Solved coordinates are even in $X$ by $Z=-I$.
Writing $R=\operatorname{diag}(1,-1,-1,1)$, the actions of $R_1$
at P and C are $R,-R$ respectively. At C the extra sign restores
$v<0$. The actions of $R_3$ are their negatives.

Analytic dependence of polynomial flows along compact solution segments
and the section derivatives give analytic successive passage maps and
times in $X,h$, locally at every $h>0$. Backward flow gives local
inverses. For any fixed finite number of passages the hits are consecutive
after shrinking neighborhoods. Indeed choose small symmetry-invariant
section patches about the two vertical hits. Outside small time windows
around the hits the compact base arc misses the closed patches. Inside
each window the corresponding section function is strictly monotone
in its phase chart, with a transverse zero in the patch. Both facts
persist by continuity, extending slightly past segment ends. The windows
and patches can first be chosen on a single vertical circuit and repeated.
A reverser thus exchanges a forward passage with its backward counterpart.

## 3. An analytic return on a fixed interval

Use the increasing analytic parameter $\epsilon=h\kappa=h^{3/2}/\sqrt2$,
a diffeomorphism on the positive axis. Linearizing (3) at the vertical
solution gives
$$
 B'=W-2iA^2B,\qquad
 W'=-(g+3A^4)B+12A^4\Re B-2iA^2 W,
 \qquad (B,W)=(\delta b,\delta c).
$$
Time and phase corrections at hits contribute zero to these variations
since $b=c=0$ identically there along the base solution. Identify complex
numbers with real columns of length two, put $Y=\kappa W$, let $I$
denote the identity of the indicated size, and set
$$
 L=\begin{pmatrix}0&-1\\1&0\end{pmatrix},\quad
 m=\cos\phi,\quad n=\sin\phi,\quad f=m^2+m^4,\quad
 D_1=I+m^4\operatorname{diag}(9,-3).
$$
Since $\kappa D=\sqrt{1+\epsilon^2 f}$ and $\kappa^2 g=1-\epsilon^2$,
the transfer equation in section units is
$$
 \frac{d}{d\phi}\binom{B}{Y}=
 \frac1{\sqrt{1+\epsilon^2 f}}
 \begin{pmatrix}
 -2\epsilon m^2 L&I\\
 -I+\epsilon^2 D_1&-2\epsilon m^2 L
 \end{pmatrix}\binom{B}{Y}.                                    \tag{5}
$$
Denote its fundamental matrix from $0$ to $\phi$ by $\Psi(\phi)$,
suppressing the parameter when convenient.
All entries depend real analytically on $\epsilon$ even across zero.
Indeed the coefficients on $[0,\pi]$ extend to a common complex disk
around each real parameter, with the square root chosen positive for
real parameters. On a smaller closed disk the iterated integral series
converges uniformly by the exponential majorant. Only the linear
equation in scaled coordinates is extended to zero. The section
charts themselves will always be used at strictly positive height.

Let $F=\Psi(\pi/2)$ be the P to C derivative. No phase adjustment is
needed there. By reversal the C to P derivative is $-RF^{-1}R$.
The return derivatives at P and C are
$$
 M=-RF^{-1}RF=-\Psi(\pi),\qquad N=FMF^{-1}.                    \tag{6}
$$
The second expression for $M$ uses the restoring phase $-1$ at the
next P. Its eigenvalues are the reduced multipliers since the section
is transverse in physical variables at fixed energy and varying the
return time just adds a flow vector. A fixed physical time map near
this return exists analytically by inversion of the time integral at
the endpoint, where $2r>0$. The two trivial directions in the full
trace convention contribute two units by autonomy and energy
conservation (the flow line and energy quotient).

The coefficient in (5) is Hamiltonian for the standard $(B,Y)$ pairing
since the off-diagonal blocks are symmetric and the diagonal blocks
are opposite transposes. Thus $F$ is symplectic, and $R$ is
antisymplectic. Each $U=M,N$ is symplectic with $RUR=U^{-1}$ by (6).
Define
$$
 S_U=(U+U^{-1})/2,\quad E_+=\ker(R-I),\quad E_-=\ker(R+I).
$$
These subspaces use the respective ordered coordinate pairs $(0,3)$
and $(1,2)$, indexed from zero. In this splitting $S_U$ has exactly
the diagonal blocks of $U$ and zero off-block entries. It is
symplectically self-adjoint because the symplectic adjoint of $U$ is
$U^{-1}$. The two Lagrangian spaces $E_+,E_-$ pair nondegenerately,
so the blocks are transposes in dual bases. Also $S_N F=F S_M$.
Consequently all four blocks have the same characteristic polynomial
(their monic squares agree)
$$
 P(X)=X^2-a_1 X+a_0,\qquad \Delta=a_1^2-4a_0.                  \tag{7}
$$
Here $a_1,a_0$ are the trace and determinant of the plus block
of $M$. Equations (5) and (6) define the entries for all real
$\epsilon$ by using $F$ and its inverse, which exists by uniqueness.

For distinct real roots, each eigenspace $V_\lambda(U)$ of $S_U$
consists of one line from each block, and the two planes sum directly.
Each is invariant under $R,U$. On it $U^2-2\lambda U+I=0$.
It is symplectic since distinct eigenspaces of the self-adjoint
operator are orthogonal for the symplectic form, which is nondegenerate
on their sum. Thus the restriction has determinant one and the
multipliers are the reciprocal pair of index $\lambda$ (for
$\lambda\ne\pm1$ the quadratic has distinct roots and neither alone
can give determinant one). In particular if one simple root is elliptic
the other is real, and if $|\lambda|>1$ neither multiplier can be a
root of unity. The transfer $F$ identifies corresponding planes, as
does $MF^{-1}$ in the opposite direction.

For an elliptic root put $\theta=\arccos\lambda$ and, on its plane,
$$
 D_\lambda=(U-\lambda I)/\sin\theta,\qquad
 L_\lambda(t)=\cos t\,I+\sin t\,D_\lambda .
$$
Then $D_\lambda^2=-I$, $R D_\lambda R=-D_\lambda$ and
$L_\lambda(s)L_\lambda(t)=L_\lambda(s+t)$, with
$U=L_\lambda(\theta)$. All these facts follow from the quadratic
and reversibility.

## 4. Splitting at small height

The common first-order rotation alone gives a double index. We compute
the first term that separates the two indices. Set
$$
 \mathcal O(\phi)=\begin{pmatrix}mI&nI\\-nI&mI\end{pmatrix},
 \qquad \mathcal L=\operatorname{diag}(L,L).
$$
At zero parameter $\Psi=\mathcal O$. For $\mathcal O^{-1}\Psi$ the generator through
degree two in $\epsilon$ is
$$
 \epsilon A(\phi)+\epsilon^2 B_2(\phi)+O(\epsilon^3),\quad
 A=-2m^2\mathcal L,\quad
 B_2=\mathcal O^T\begin{pmatrix}0&-f I/2\\D_1+f I/2&0\end{pmatrix}\mathcal O .
$$
This follows by expanding (5) and using commutation of $\mathcal O$ and
$\mathcal L$. With bars denoting means on $[0,\pi]$ one obtains
$$
 \bar A=-\mathcal L,\qquad
 \bar B_2=\frac18
 \begin{pmatrix}
 0&0&-12&0\\
 0&0&0&-6\\
 30&0&0&0\\
 0&0&0&0
 \end{pmatrix}.                                                \tag{8}
$$
Indeed the diagonal blocks from $D_1$ are $\mp mn D_1$ of mean zero.
The off-diagonal blocks are $-n^2D_1-fI/2$ and $m^2D_1+fI/2$.
Use $\overline{m^2}=1/2$, $\overline{m^4}=3/8$,
$\overline{m^6}=5/16$, from the constant term of the even cosine
powers (all nonconstant even frequencies integrate to zero).

Since all $A(\phi)$ commute, their second ordered integral is half
the square of their integral, by the two triangles of the square.
As $\mathcal O(\pi)=-I$, (6) gives
$$
 M=I+\epsilon C+\epsilon^2(C^2/2+D_2)+O(\epsilon^3),
 \qquad C=\pi\bar A,\quad D_2=\pi\bar B_2 .
$$
The unknown cubic coefficient cancels in $S_M$. In fact
$2(S_M-I)=(M-I)^2M^{-1}$, so
$$
 S_M=(1-\pi^2\epsilon^2/2)I+
   \tfrac12\epsilon^3(CD_2+D_2 C)+O(\epsilon^4).
$$
Conjugation by $F$ preserves the scalar terms exactly, and the cubic
term for $S_N$ is obtained by conjugation with $F(0)=\mathcal O(\pi/2)$.
Multiplying (8) gives these cubic coefficients in units of $\pi^2/8$.

| section | plus block | minus block |
|---|---|---|
| P | $\left(\begin{smallmatrix}0&-9\\-15&0\end{smallmatrix}\right)$ | $\left(\begin{smallmatrix}0&9\\15&0\end{smallmatrix}\right)$ |
| C | $\left(\begin{smallmatrix}0&-15\\-9&0\end{smallmatrix}\right)$ | $\left(\begin{smallmatrix}0&15\\9&0\end{smallmatrix}\right)$ |

[expansion.py](expansion.py) independently multiplies the real
matrices before averaging, integrates polynomial entries exactly by
the cosine formula and checks all four blocks with rational arithmetic.

Subtract the scalar part and divide by $\pi^2\epsilon^3/8$.
Each resulting block is analytic through zero with simple limiting
roots $\pm\sqrt{135}$. The quadratic formula thus gives analytic
labels $\sigma<\tau$ for small positive $\epsilon$, with
$$
 \lambda_{\pm}=1-\pi^2\epsilon^2/2\ \pm
       \pi^2 b_0\epsilon^3+O(\epsilon^4),\quad
 b_0=\sqrt{135}/8,\quad (\lambda_-,\lambda_+)=(\sigma,\tau).
$$
Both are elliptic there. Using
$u=\arcsin\sqrt{(1-\lambda)/2}/\pi$ and extracting the positive
$\epsilon$ from the square root gives analytic extensions from the
right and
$$
 u_{\pm}=\epsilon/2\ \mp b_0\epsilon^2/2+O(\epsilon^3).       \tag{9}
$$
In particular the derivatives in $\epsilon$ are nonzero, and their
ratio is nonconstant. In each block $(i,j)$ the entry $U_{ij}$ is
nonzero for small positive $\epsilon$. The line in that block has
coordinates
$$
 (1,k),\qquad k=(\lambda-U_{ii})/U_{ij}.                       \tag{10}
$$
The table gives limiting absolute slopes $\sqrt{15/9}$ at P and
$\sqrt{9/15}$ at C for both roots. In particular they avoid zero
at C and $\pm 2\epsilon$ at P.

## 5. One exceptional set for all denominators

Derivatives in this section are in $\epsilon$. We construct a finite
list of analytic functions on the **whole** parameter axis, including
zero. Thus no continuation of a particular root through a multiple
root, or of an angle through a parabolic point, is needed.

* Include $\Delta$, $P(1)$ and $P(-1)$.
* For $U=M,N$ and $(i,j)=(0,3),(1,2)$ include $U_{ij}$.
  For each of these four choices include
  $P(U_{ii}+t U_{ij})$ for $t=\pm 2\epsilon$ at P and $t=0$ at C.
  By (10) these tests exclude exactly the listed slope equalities
  when the roots are simple real and the off-diagonals nonzero.
* Write $l(X)=a_1'X-a_0'$ and include
  $$
   D_l=(a_1')^2a_0-a_1'a_0'a_1+(a_0')^2 .
  $$
  For roots $x,y$ this is $l(x)l(y)$. At simple roots
  $(2x-a_1)x'=l(x)$ and $(2x-a_1)^2=\Delta$. This detects stationary
  roots.
* Include one more test for curvature. Form
  $$
  \begin{aligned}
   B_s={}&(a_1')^2(a_1^2-2a_0-2a_0^2)
       -2a_1'a_0'(a_1-a_1a_0)+(a_0')^2(2-a_1^2+2a_0),\\
   C_s={}&D_l^2 P(1)P(-1),\qquad
   K_s=(B_s^2)' C_s-B_s^2 C_s' .
  \end{aligned}                                                 \tag{11}
  $$
  The test is $K_s$. Indeed $B_s=l(x)^2(1-y^2)+l(y)^2(1-x^2)$
  by $x+y=a_1,xy=a_0$, and $P(1)P(-1)=(1-x^2)(1-y^2)$.
  On two simple elliptic branches with nonzero angle derivatives
  $u',w'$ corresponding to $x,y$, respectively,
  $$
    (2\pi u')^2=\frac{l(x)^2}{\Delta(1-x^2)},\qquad
    \frac{B_s^2}{C_s}=\left(\frac{u'}{w'}+\frac{w'}{u'}\right)^2 .
                                                                    \tag{12}
  $$
  The derivative of the quotient on the left is $K_s/C_s^2$.
  If $u'w''-w'u''=0$, the right side has zero derivative. Thus
  $K_s\ne0$ suffices. This symmetric choice can discard extra
  points with equal absolute speeds, which is harmless.

All the tests before (11) are nonzero for sufficiently small positive
$\epsilon$ by §4, including $D_l$ since the roots have nonzero
derivatives there. For (11) take $u=u_-$ and $w=u_+$ in (9).
The ratio $u'/w'=1+4b_0\epsilon+O(\epsilon^2)$ is positive and
different from one near zero on the right. The square in (12) is
strictly greater than four there and tends to four. It cannot be
constant, hence $K_s$ is not identically zero. This proves nonidentity
of every test on the connected analytic domain, including those
involving derivatives. As a separate check, the bounds of
[the band proof §4](base/proof.md) witness the same nonidentities.
The slopes there use $W$ and must be multiplied by $\kappa$. The
graph derivative there lies between $.239$ and $.279$ and its second
derivative is negative, so (12) has nonzero derivative as well.

Take $E$ to be the positive heights where any of these fifteen
tests vanishes (three spectral boundary tests, four off-diagonals,
six slope evaluations, $D_l$ and $K_s$).
Nonzero real analytic functions have isolated zeros, so after
including parameter zero in the compactness argument $E\cap(0,H_0]$
is finite for every finite $H_0$. This uses only (5) through (12).
In particular the exceptional set is independent of $q$. Away from
it each root type is locally constant, and on each elliptic part
$u'$ is nonzero. When both roots are elliptic, viewing $w$ as a function
of $u$ gives
$$
 \frac{d^2w}{du^2}=\frac{u'w''-w'u''}{(u')^3}\ne0 .            \tag{13}
$$
Also the projection to $B$ is an isomorphism on **either** real
spectral plane at either section. The two lines in (10) project
to $1,i$ in complex notation.

## 6. A reversible shot with an arbitrary real companion index

Fix a pair as in (1) and the theorem, and one of the two entries
of its row. Work on an open height neighborhood, restricting the
limiting height only. The two spectral planes vary analytically there
by (7), (10). Use the starting reverser of the entry, calling its
actions $A$ at the source and $B_*$ at the target. The shot consists
of $d$ successive transfers with the target condition $B_*X=\delta X$,
where
$$
 (d,\delta)=
 \begin{cases}(q,1)&q\text{ odd},\\(q/2,-1)&q\text{ even} .
 \end{cases}
$$
Indeed $Z=-I$ and the end reverser is the same for odd $q$, the other
for even $q$. In the first two rows $d$ is odd, taking P to C.
In the third row it is even, taking P to P or C to C.

Write $\mathcal H_h$ for this forward map, $\mathcal P_h$ for the
source first return, and $H_d,U$ for their derivatives at zero.
Reversing the shot gives the backward shot from the source. Going
backwards $d$ returns and then forwards $d$ transfers gives the same
map, by cancellation of successive inverse transfers. Thus
$$
 B_*\mathcal H_h A=\mathcal H_h\mathcal P_h^{-d},\qquad
 B_* H_d=H_d U^{-d} A .                                        \tag{14}
$$
Here $H_d=FM^{(d-1)/2}$ for odd $d$, or $U^{d/2}$ for even $d$.
It identifies corresponding planes.

Let $x$ be the vector (10) on the $A$-fixed line in the selected
elliptic plane, and let $y=D_\lambda x$. Then $Ay=-y$ and $x,y$
form an analytic basis. Set $\alpha=d\theta/2$ and
$$
 b^+=H_d L_\lambda(-\alpha)x,\qquad b^-=H_d L_\lambda(-\alpha)y.
$$
On this plane (14) gives
$B_*H_d L_\lambda(-\alpha)=H_d L_\lambda(-\alpha)A$ since
$U^{-d}=L_\lambda(-2\alpha)$ and $A$ reverses angles.
Thus $b^+,b^-$ form a target basis with signs $+,-$ under $B_*$,
and $H_d x=\cos\alpha\,b^++\sin\alpha\,b^-$.
Projecting by $\Pi=(I-\delta B_*)/2$ gives $a(h)b^{-\delta}$ with
$$
 a(h)=\begin{cases}
 \sin(\pi q u(h))&q\text{ odd},\\
 \cos(\pi q u(h)/2)&q\text{ even}.
 \end{cases}                                                   \tag{15}
$$
At $h_*$ this has a simple zero. For even $q$ the numerator is odd,
and in both cases $|da/dh|=\pi d\,|du/dh|>0$ by §5.

On the companion plane let $z$ be its normalized $A$-fixed vector.
Put $b_c=\Pi H_d z$. If $b_c=0$ at $h_*$ then $B_*H_d z=\delta H_d z$.
By (14) and injectivity $U^{-d}z=\delta z$, so $U^q z=z$ for
either parity. This contradicts the companion hypothesis by the
spectrum of the power on that plane. In particular no angle was
needed on a hyperbolic companion. The vector $b_c$ remains nonzero
nearby and spans the forbidden line there, since $B_*$ preserves
the companion plane. Together $b_c,b^{-\delta}$ are an analytic
basis of the forbidden target space.

In these coordinates write $f_h(X)$ for $\Pi\mathcal H_h(X)$ on
$AX=X$. Then $f_h(0)=0$ and its differential in source basis $z,x$
is $\operatorname{diag}(1,a(h))$. Set
$$
 X=e(x(h)+kz(h)),\qquad
 \Phi(e,k,h)=f_h(X)/e,\qquad \Phi(0,k,h)=(k,a(h)).
$$
Here the value at zero is the extension of the quotient. The joint
analytic extension follows by expanding in $e$, with
zero constant term identically in $k,h$. The map is even in $e$
by $Z$ equivariance. The derivative in $(k,h)$ at $(0,0,h_*)$ is
invertible by (15). The analytic implicit function theorem gives
unique local analytic $k(e),h(e)$ solving $\Phi=0$ beginning at $0,h_*$, even by
uniqueness. Hence $X'(0)=x(h_*)\ne0$, $X(-e)=-X(e)$, and the shot
satisfies both fixed conditions. In particular the germ is nontrivial.
This proves the local shooting statement separately for every table
entry, including at interval endpoints.

## 7. Closure, collision clearance and physical period

Let $s_1$ be the regularized duration of the shot and $\mathcal R$
its initial reverser. Write $D_*=1$ (identity) for odd $q$ and $Z$
for even $q$. The endpoint reverser is $D_*\mathcal R$. For the
phase-quotient solution $\gamma$ the two fixed conditions and uniqueness
give
$$
 \gamma(-s)=\mathcal R\gamma(s),\quad
 \gamma(s_1+s)=D_*\mathcal R\gamma(s_1-s),\quad
 \gamma(2s_1+s)=D_*\gamma(s).
$$
These identities also construct the continuation. There are two
successive reflected arcs for odd $q$, four for even $q$, giving
$2q$ consecutive transfers, hence $q$ returns to the starting section,
with closure. All arcs have equal integrals of $2r$ by symmetry.

At each successive hit the section derivative in amplitude at zero
is a nonzero vector in the selected plane there. Indeed the initial
one is $x(h_*)$, the transfer derivatives are the isomorphisms $F$
and $MF^{-1}$, and the height derivative of each map at $X=0$
vanishes since the vertical points always go to zero in the charts.
For every C hit, including any not used as shot endpoints, §5
therefore gives
$$
 b(e)=eB_1+O(e^2),\qquad B_1\ne0 .
$$
For fixed $q$ there are only $q$ such hits, so all have $b\ne0$
simultaneously on a small punctured interval. A collision requires
$a=b=0$. Within a C window this would be the unique section hit
$\Re a=0$ in the chart of §2, where $v$ stays nonzero. Outside
these windows $r>0$ persists by compactness. Thus the entire
physical orbit is collision-free.

For $1\le j<q$ the amplitude derivative at zero of
$\mathcal P_{h(e)}^j X(e)-X(e)$ is
$(U^j-I)x(h_*)$, with $U$ evaluated at $h_*$. This is nonzero
because the two selected multipliers are primitive $q$th roots.
Divide each difference by $e$ and shrink once for the finitely many
$j$. None of these returns equals the starting point. Since now
$2r>0$, physical time is strictly increasing and the physical state
determines the phase class by §2. Any shorter physical period would
give an earlier hit of that same section point, among precisely
those just excluded. Thus the arc fractions are fractions of the
least physical period. The physical period tends to $qT(h_*)$ by
continuity of the time integrals over the successive regularized arcs.
The equalities of regularized solutions also give the corresponding
symmetries in physical time because $r$ is preserved.

In particular the limiting traversal is also the limit of the positions
in normalized physical time. Parametrize the closed regularized curves
on a common interval by scaling each transfer to unit duration. The
curves of positions and the normalized time integrals converge uniformly
by continuous dependence, including the durations. The limiting time
integral is strictly increasing since $r$ has only isolated zeros.
The inverses therefore converge uniformly by uniform continuity of
the limiting inverse. No momentum limit at collision is required.

## 8. Physical geometry and distinctness

At a fixed point of the indicated reverser the position lies in its
plane, and the velocity is normal if nonzero, by
$\dot x=p_x+y,\ \dot y=p_y-x,\ \dot z=p_z$. At each of the two
endpoints of the shot let $\beta$ be the allowed real component of
$b$ (real or imaginary part). It has nonzero amplitude derivative
by §7. Since the hit variation lies on the indicated eigenline, the
allowed component of $c$ equals $k_0\beta+o(\beta)$ with
$k_0=k/\kappa(h_*)$ from (10).

* At P1, $b=\beta$, $c$ is imaginary and $x=2a\beta$.
  At P3, $b=i\beta$, $c$ is real and $y=2a\beta$.
  Since $a\to\sqrt{h_*}$ and $v\to0$, the momentum formula gives
  $$
    \dot y/\beta\longrightarrow(k_0-2h_*)/\sqrt{h_*}\quad(\mathrm{P1}),
    \qquad
    \dot x/\beta\longrightarrow(k_0+2h_*)/\sqrt{h_*}\quad(\mathrm{P3}).
  $$
  Neither limit is zero by the $\pm 2\epsilon$ tests.
* At C1, $b=i\beta$, $c$ is real. At C3, $b=\beta$, $c$ is imaginary.
  By (4), $\eta/\beta^2$ tends respectively to $-k_0/(-\sqrt2)$
  and $k_0/(-\sqrt2)$, nonzero by §5. The horizontal coordinates
  $x=2\eta\beta$ at C1 and $y=-2\eta\beta$ at C3 are nonzero.
  Here $z=-\beta^2+O(\beta^4)$, $r=\beta^2+O(\beta^4)$ and
  $\bar a c=O(\beta^3)$. Thus $v b/r$ gives the leading horizontal
  momentum, with $\beta\dot y\to-\sqrt2$ at C1 and
  $\beta\dot x\to-\sqrt2$ at C3.

These are transverse crossings with the stated position limits.
To exclude an affine plane apply the invertible linear rescaling
$(x,y,z)\mapsto(x/e,y/e,z)$ for $e\ne0$. Starting at any P hit,
write $v_P$ for its nonzero section variation. The rescaled positions
at successive P hits tend to
$$
 (2\sqrt{h_*}\,\operatorname{pr}_B M^j v_P,h_*),
 \qquad 0\le j<q,                                               \tag{16}
$$
where $\operatorname{pr}_B$ projects onto the first two real
coordinates. In the basis $v_P,D_\lambda v_P$ these section vectors
before projection have coordinates $(\cos(j\theta),\sin(j\theta))$.
By (1) they run over a regular $q$-gon in some order. Any three
vertices are noncollinear since a line meets a circle at most twice.
The horizontal projection on this plane is invertible by §5.
A rescaled C position tends to zero since $b,c=O(e)$ and
$a=O(e^2)$ by (4). Three limiting P points at $h_*>0$ and this
fourth point are affinely independent. Their difference determinant
stays nonzero for small nonzero amplitude.

If the other vertical reflection preserved an odd orbit even just
as a position trace, the trace would be invariant under $Z$. If
this happened arbitrarily near zero, take a sequence $e\to0$.
The rescaled position curves converge uniformly after parametrizing
each transfer on a unit interval of normalized regularized time.
Indeed the unscaled positions are jointly analytic along the compact
pieces in these coordinates, with horizontal components identically
zero at amplitude zero, so division by $e$ extends continuously.
The limiting trace would also be $Z$-invariant since rescaling commutes
with $Z$ and the parameter domain is compact (take convergent
subsequences of parameters for the images). At limiting height $h_*$
it consists exactly of (16), as only P times of the vertical orbit
attain that height. These $q$ distinct nonzero horizontal vectors
cannot pair into opposites for odd $q$. This proves the odd obstruction
and distinguishes the two odd families.

Opposite amplitudes are related by $Z$ by §6, and for even $q$ that
is a half-period shift by §7. For odd $q$ the trace obstruction
excludes such equivalence. Finally on a primitive periodic phase orbit
any two $R_1$-fixed phases must coincide or differ by half a period
modulo the period, since composing their time reflections gives a
translation by twice their difference. In the even case both such
phases have the same $z$ by the half turn. In each even row one
family has an $R_1$ point near the apex and the other near the origin.
Their height ranges there are disjoint after shrinking the amplitude
intervals. Thus they cannot share a nonzero orbit.

## 9. Counting with the simultaneous resonances removed

By §5 the simple elliptic arcs on $J$ split into finitely many open
pieces by deleting $E_J$ and the interval endpoints. Values at any
remaining singletons or endpoints affect the count by $O_J(1)$.
Indeed on the complementary intervals $\Delta$ has constant nonzero
sign. If positive, the ordered real roots are analytic and cannot
cross either boundary $\pm1$. No elliptic root exists for negative
sign. Each elliptic rotation on a piece is strictly monotone.
It has one-sided limits since its range lies in $(0,1/2)$. Variation
on that piece is its image length. The sum of these lengths gives
the variation sum in (2) since at internal cuts of a simple elliptic
arc the rotation is continuous. This argument also covers arcs with
vertical tangents at their ends and a singleton $J$.

For one image interval $I$ of length $l$ count integers $p\in qI$
coprime to $q$. Each divisor $d$ given by a subset of the prime
divisors of $q$ contributes $ql/d$ multiples up to an error of at
most one, by counting integers in the interval scaled by $1/d$.
Inclusion–exclusion gives
$$
 ql\prod_{r\mid q,\ r\ \mathrm{prime}}(1-1/r)+O(2^{\omega(q)})
 =l\varphi(q)+O(2^{\omega(q)}).
$$
Each numerator gives one height on this piece. For a hyperbolic
companion none are removed.

If both roots are elliptic write $w=Y(u)$ for the companion.
The graph is strictly monotone and $Y''$ has strict constant sign by
(13) and continuity. The exclusion is precisely $qw\in\mathbb Z$.
On the graph dilated by $q$ count **all** integer points, even with
unreduced first coordinate. Order them by increasing abscissa, which
is possible since the graph is single-valued and bounded. The slopes
of successive chords are strictly ordered by the mean value theorem
applied on the consecutive intervals and strict monotonicity of $Y'$.
Thus their integer displacement vectors are distinct (even their
primitive directions are distinct). Their total $\ell^1$ length is
at most $q$, since the two coordinates are monotone in intervals
of length at most $q/2$ each. No derivative bound near an end is used.

For any positive integer $R$ there are at most $R^2$ chords of length
less than $R$ since their pairs of absolute displacements belong to
$\{0,\ldots,R-1\}^2$, with signs fixed by monotonicity. At most
$q/R$ other chords are possible by the total length bound. Taking
$R=\lceil q^{1/3}\rceil$ gives at most $1+R^2+q/R=O(q^{2/3})$
integer points, also valid for zero or one point. This upper bounds
the number removed for this ordered choice of rotation. Summing
over the finitely many pieces and both eligible labels proves (2).
In particular repeats of the same angle at distinct heights are
counted separately.

More explicitly, let $m_J$ count the open pieces with their index
labels and $A_J$ denote the variation sum. Each of the two endpoints
can contribute at most two pairs. For $t=q^{1/3}\ge1$ the chosen
cutoff satisfies $t\le R\le 2t$, so $1+R^2+q/R\le 6t^2$. Hence
$$
 |N_J(q)-\varphi(q) A_J|\le 4+m_J(2^{\omega(q)}+6q^{2/3}).      \tag{17}
$$
For intervals in $(0,H_0]$ this proof works also with open ends,
including zero, by (9). Moreover $m_J\le 2(1+\#(E\cap(0,H_0]))$,
since each gap between cuts meets $J$ in at most one interval and
has at most two labels.
This gives the stated uniformity.

Finally $\varphi(q)\ge q^{5/6}/3$ because the factors for 2 and 3
in $\varphi(q)/q$ together contribute at least $1/3$, and
$1-1/r\ge4/5>r^{-1/6}$ for primes $r\ge5$ by $5(4/5)^6>1$.
Also $8^{\omega(q)}/q\le\prod_{r\mid q,\ r\ \mathrm{prime}}8/r
\le 8^4/(2\cdot3\cdot5\cdot7)<27$.
The error is therefore $o(\varphi(q))$ through all integers.
Positive variation gives existence for every sufficiently large $q$,
including on any larger interval containing such a compact subinterval.
This proves the theorem.
