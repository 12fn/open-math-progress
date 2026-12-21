# Local bifurcations from the upper vertical collision orbit in Hill's problem

## 1. Statement

In rotating coordinates let
$$
 H=\tfrac12|p|^2-1/r+yp_x-xp_y+\tfrac12(r^2-3x^2),\qquad
 r=|(x,y,z)|,\qquad \Gamma=-2H .
$$
The symbol $p$ in a fraction denotes an integer, separate from the
momentum, and $q$ is a positive integer. For $i=1,3$ let $R_i$ reflect positions in $y=0,x=0$,
respectively, acting on momenta by the negative of the same reflection.
These maps reverse time. Their product $Z$ is the half turn about the
vertical axis. These are the two vertical planes in the paragraph
preceding the conjecture of [Aydin and Batkhin, §2.4.2](https://arxiv.org/pdf/2410.21245#page=12).
The subscript 2 printed in the conjecture would put a fixed point at
$z=0$, incompatible with the positive apex.

Use height $h$ at the top of the upper vertical collision orbit as
energy parameter, so $\Gamma=g(h)=2/h-h^2$. Write $T(h)$ for its
primitive physical period after collision regularization. For its
stability indices $\sigma<\tau$ (half sums of reciprocal transverse
multipliers) define
$$
 u_\lambda(h)=\frac{\arccos\lambda(h)}{2\pi},\qquad
 \lambda=\sigma,\tau,\qquad \xi=u_\sigma,\qquad Y\circ\xi=u_\tau.
$$
All decimals are rational. Put $L=[.4145,.4355]$ and $I=(.12,.13)$.

**Theorem.** On $L$ both rotations exist, are real analytic and have
positive derivatives. Take either ordering $(u,w)$ of the two rotations.
At every $h_*\in L$ with
$$
 u(h_*)=p/q,\quad (p,q)=1,\quad q>2,\qquad q w(h_*)\notin\mathbb Z,       \tag{1}
$$
there are two distinct real analytic local families through the
$q$-fold traversal. Analyticity is in regularized section coordinates.
For every sufficiently small nonzero amplitude on each family, the
physical orbit is free of collisions, contained in no affine plane,
and has least period tending to $qT(h_*)$. The following pairs of
orthogonal crossings have nonzero velocities, with elapsed times the
indicated fractions of that least period.

| Denominator | Family A | Family B | Fraction |
|---|---|---|---|
| odd | P1 to C1 | P3 to C3 | $1/2$ |
| $2\bmod 4$ | P1 to C3 | P3 to C1 | $1/4$ |
| $0\bmod 4$ | P1 to P3 | C1 to C3 | $1/4$ |

Here P means the position tends to $(0,0,h_*)$, C means it tends to
the origin, and 1 and 3 specify the planes of $R_1$ and $R_3$.
In the odd case the second vertical reflection is absent.
For even $q$ the amplitude signs give the same orbit up to time
translation. For odd $q$ the signs are exchanged by $Z$ and give
different orbits. The assertion is existence of the two germs in the
table, with no global classification claim. Sizes of neighborhoods
can depend on the resonance.

For every integer $q\ge511$ there is a reduced $p/q\in I$ for which
(1) holds for $u=\xi$ at a unique height in the interior of $L$.
The cutoff is sharp on $I$ since 510 admits no reduced fraction there.

We use the supplied [proof](base/proof.md) for the uniform numerical
lemma. We recall the reduction with its phase conventions, then use a
single shooting argument for all rows. The key observation is that
each transfer contributes half the rotation angle in suitable endpoint
bases. No approximation of high iterates is needed.

## 2. The regularized sections

Here are the details of the reduction used from [§§2–3 of the base proof](base/proof.md).
Use complex pairs $u_0=(a,b)$ and $w_0=(v,c)$ as real canonical
Kustaanheimo–Stiefel (KS) variables. For position $Q$ and constraint $J$ put
$$
 x+iy=2\bar a b,\qquad z=|a|^2-|b|^2,\qquad
 r=|a|^2+|b|^2,\qquad J=\Im(\bar a v+\bar b c).
$$
The three rows of $DQ$ have squared norm $4r$, are orthogonal and
kill $iu_0$, by differentiation. When $r>0$ the fibres are common
phase circles, since $Q$ specifies the two moduli and, if both are
nonzero, the relative phase. On $J=0$ the condition $w_0\perp iu_0$
then gives the mutually inverse relations
$$
 2w_0=DQ^T p,\qquad p=DQ\, w_0/(2r),\qquad
 p_x+ip_y=(\bar v b+\bar a c)/r .
$$
In particular $|w_0|^2=r|p|^2$. Pairing with the lifted rotation
$(-ia/2,ib/2)$ gives $xp_y-yp_x=\ell_0=\Im(\bar b c-\bar a v)$.
The polynomial
$$
 K=\tfrac12 |w_0|^2-1+\tfrac12\Gamma r
        +\tfrac12 r(r^2-3x^2)-r\ell_0
$$
is invariant under common phase, hence preserves its generator $J$.
On $J=0$ away from collision, $K=r(H+\Gamma/2)$, and the physical
canonical one-form pulls back to $2w_0\cdot du_0$. Thus on $K=J=0$
the Hamiltonian flow of $K$ projects to the flow of $H$ with
$dt/ds=2r$. Indeed pair its vector field with arbitrary tangents to
$J=0$ using the canonical two-form. The differential of $K$ there
equals $r$ times the pulled-back differential of $H$ at $K=0$,
and the projected tangents span by the displayed position and momentum
formulas. The factor two comes from the one-form. At collision the
common phase still acts freely since $|w_0|^2=2$.

Subtract the vertical phase vector $ir(u_0,w_0)$ from the vector
field. This only changes representatives. With
$D_0=\Gamma+3r^2-3x^2-2\ell_0$ the resulting equations are
$$
 a'=v,\quad b'=c-2irb,\qquad
 v'=-D_0 a+6rx b,\quad c'=-D_0 b+6rx a-2ir c .                   \tag{2}
$$
They follow by differentiating $K$ in real coordinates. The lifts of
$R_1,Z$ take $(u_0,w_0)$ to $(\bar u_0,-\bar w_0)$ and $(a,-b,v,-c)$
respectively. Substitution verifies reversal and equivariance, also
on the constraints. All symmetries preserve $r$.

On the vertical solution let $a=A,v=V$ be real, $b=c=0$. Then
$$
 A'=V,\quad V'=-g A-3A^5,\qquad V^2=2-g A^2-A^6 .
$$
Start at $A=\sqrt h,V=0$. The next turn at $A=-\sqrt h,V=0$
is the same point modulo phase and is the first return by strict
descent. Factoring $V^2$ with $A=\sqrt h\cos\phi$ gives
$$
 D=\phi'=\sqrt{2/h+h^2(\cos^2\phi+\cos^4\phi)},\qquad
 T(h)=\int_0^\pi \frac{2h\cos^2\phi}{D}\,d\phi .
$$
There is one collision at $\phi=\pi/2$. The formulas extend by
continuity at the turns.

Use the following two local sections at fixed $\Gamma=g(h)$.

* At P choose $a>0$ real by phase and set $\Re v=0$. The section
  derivative along the vertical solution is $-g\sqrt h-3h^{5/2}$.
  Solve $J=K=0$ for $\Im v,a$. The Jacobian there is diagonal with
  entries $\sqrt h,g\sqrt h+3h^{5/2}$.
* At C choose $v<0$ real by phase and set $\Re a=0$. The section
  derivative is $-\sqrt2$. Solve for $\Im a,v$ with diagonal
  entries $\sqrt2,-\sqrt2$. In particular
  $$
   a=i\eta,\qquad \eta=\Im(\bar b c)/v .                         \tag{3}
  $$

Phase choice is analytic by division by the modulus of a nonvanishing
coordinate. Infinitesimal phase changes are imaginary on the real
vertical variables, leaving the stated section derivatives unchanged.
By the analytic implicit function theorem each section has coordinates
$X=(\Re b,\Im b,\Re c,\Im c)$. The solved variables are even in $X$
since $Z$ acts by $-I$. With $R=\operatorname{diag}(1,-1,-1,1)$
the actions of $R_1$ at P and C are $R,-R$ respectively. The extra
minus restores the sign of $v$ at C. Those of $R_3$ are the opposite
ones.

Polynomial flow on compact solution arcs depends analytically on data
and parameters. Transversality gives analytic hitting times and local
diffeomorphisms between successive sections, with inverses by backward
flow. The vertical orbit misses the closures of sufficiently small
section patches outside small time windows about its hits. Inside
the windows the section functions are strictly monotone in their
phase charts. By compactness these properties persist for any fixed
finite sequence of passages after shrinking the data neighborhood,
extending slightly past the ends to cover endpoint events. Thus all
hits used below are consecutive, with the two types alternating.
Take the patches invariant under the symmetries. A reverser then
conjugates each forward passage to the corresponding backward passage.
These statements hold on open height neighborhoods, including at
endpoints of $L$.

## 3. The two spectral planes

Write $(B,W)=(\delta b,\delta c)$. Linearizing (2) along the vertical arc gives
$$
 B'=W-2iA^2 B,\qquad
 W'=-(g+3A^4)B+12A^4\Re B-2i A^2 W .                            \tag{4}
$$
Time and phase corrections contribute zero since $b=c=0$ identically
along the arc. Let $F$ be the fundamental matrix from P to C in the
order of $X$. That arc needs no phase correction. By reversal the next
passage has derivative $-R F^{-1} R$. Thus with $G=R F^{-1}R$ the
derivatives of first returns to P and C are
$$
 M=-GF,\qquad N=-FG=FMF^{-1}.                                   \tag{5}
$$
At P the fixed-energy section in physical variables is transverse.
The multipliers here are therefore the reduced multipliers. In
particular the projection to that section removes the hitting-time
variation along the flow. Even through the intervening collision the
fixed physical time map near the next P is analytic by integration of
$2r$ and inversion at the endpoint where $r>0$. See also
[base §3](base/proof.md) for the full trace convention.

Use the symplectic form $\Omega$ with matrix
$J_0=\left(\begin{smallmatrix}0&I_2\\-I_2&0\end{smallmatrix}\right)$.
In (4) the two diagonal blocks are negative transposes of one another,
and the two off-diagonal blocks symmetric. Hence $F$ is symplectic,
and $R$ is antisymplectic. For both $U=M,N$, (5) gives a symplectic
$U$ with $RUR=U^{-1}$. Define
$$
 S_U=(U+U^{-1})/2,\qquad E_+=\ker(R-I),\qquad E_-=\ker(R+I).
$$
In the ordering of $X$, $E_+,E_-$ use index pairs $(0,3),(1,2)$,
respectively. The average $S_U$ consists of the two diagonal blocks
of $U$ in this splitting. It is self-adjoint for $\Omega$, since
$U$ has adjoint $U^{-1}$. The spaces $E_+,E_-$ are Lagrangian and
paired nondegenerately, so the two diagonal blocks are transposes
in dual bases and have the same characteristic polynomial.
Also $S_N F=F S_M$.

Write $\sigma,\tau$ for the roots of the plus block of $M$. By §4
they are distinct and in $(0,1)$. Thus the eigenspace $V_\lambda(U)$
of $S_U$ for either root $\lambda$ consists of one line in each block,
and the two planes sum directly to the entire space. Each is invariant
under $U$ and $R$. On it $U^2-2\lambda U+I=0$. Set
$$
 \theta_\lambda=\arccos\lambda,\qquad
 D_\lambda=\frac{U-\lambda I}{\sin\theta_\lambda},\qquad
 L_\lambda(t)=\cos t\,I+\sin t\,D_\lambda
$$
on this plane. Then $D_\lambda^2=-I$, $R D_\lambda R=-D_\lambda$
and $L_\lambda(s)L_\lambda(t)=L_\lambda(s+t)$.
In particular $U=L_\lambda(\theta_\lambda)$ there, with multipliers
$\exp(\pm i\theta_\lambda)$. These identities also hold with either
section reverser $\pm R$ in place of $R$.

## 4. Uniform estimates and the slope swap

We invoke the finite lemma [base §§4 and 8](base/proof.md), with
the same $F$, $M$, $N$ as in (4)–(5). The interval tests are replayed
in [checks.sh](checks.sh). On all of $L$ they give
$$
\begin{aligned}
 .68&<\sigma<.74,& .90&<\tau<.92,\\
 -2.6&<\sigma_h<-2.2,& -.38&<\tau_h<-.35,\\
 \sigma(.4145)&>.731,&\sigma(.4355)&<.683 .
\end{aligned}                                                    \tag{6}
$$
The positive discriminant gives analytic roots by the quadratic
formula, since the return entries are analytic in height.
Thus both rotations are analytic with
$u_\lambda'=-\lambda_h/(2\pi\sqrt{1-\lambda^2})>0$.
Moreover $\cos(\pi/4\pm\pi/100)$ lies strictly between .683
and .731 by $\pi/100<.032$, $1-t^2/2\le\cos t\le1$ and
$|\sin t|\le|t|$. This proves $I\subset\operatorname{int}\xi(L)$
and uniqueness of each corresponding height. By analytic inversion
$Y$ is defined near $\xi(L)$, and the same lemma gives
$$
 .239<Y'<.279,\qquad -3.6<Y''<-2.8,
 \quad .06904<Y(1/8)<.06905,\quad .258<Y'(1/8)<.259 .            \tag{7}
$$

For each ordered block $(i,j)$ the first-row off-diagonal $U_{ij}$
is negative on $E_+$ and positive on $E_-$. Thus each line of
$V_\lambda(U)$ has normalized coordinates $(1,k_\lambda)$ in its
block, where
$$
 k_\lambda=(\lambda-U_{ii})/U_{ij}.
$$
The following are open bounds on the whole band.

| Return | Block | $k_\sigma$ | $k_\tau$ |
|---|---|---|---|
| $M$ | $E_+$ | $(2.17,2.30)$ | $(-3.32,-3.25)$ |
| $M$ | $E_-$ | $(-3.32,-3.25)$ | $(2.17,2.30)$ |
| $N$ | $E_+$ | $(1.28,1.36)$ | $(-1.98,-1.93)$ |
| $N$ | $E_-$ | $(-1.98,-1.93)$ | $(1.28,1.36)$ |

In fact the exchange between columns is exact. Distinct eigenspaces
of the self-adjoint $S_U$ are $\Omega$-orthogonal by multiplying
the pairing by the eigenvalue difference. The pairing of
$(1,0,0,k)$ with $(0,1,l,0)$ is $l-k$. Consequently the plus slope
for one root equals the minus slope for the other, at the same
height. This proves the second column of bounds from the first.
The first follows already from the outward-rounded millionths in
the base computation. Both were also checked directly by
[directions.py](directions.py), as detailed in §9.

For either plane at either section, the projection to $B$ is a
real-linear isomorphism. Indeed the two normalized lines project
to $1,i$. Thus any nonzero vector in that plane has nonzero
regularized position component $B$. The slopes are nonzero, and at P their
absolute values exceed $2h$ throughout $L$.

## 5. One shooting equation for all parities

Fix (1), and take either entry in the appropriate row of the theorem.
Let $d$ be the number of transfers in the shot, and let $\delta$
indicate whether we use the same reverser or its product with $Z$ at
the end. Use
$$
 (d,\delta)=
 \begin{cases}
 (q,+1)&q\text{ odd},\\
 (q/2,-1)&q\text{ even}.
 \end{cases}                                                    \tag{8}
$$
In the first two rows $d$ is odd and the source is P, so the target
is C. In the third row $d$ is even and the target equals the source.
Use the initial subscript in the table to choose the reverser, with
actions $A$ at the source and $B$ at the target. Here $A,B$ denote
operators, separate from the scalar vertical coordinate and the
position variation in (4). The endpoint must lie in $\ker(B-\delta I)$.
Indeed $Z=-I$ on the target.

Let $\mathcal H_h$ be the forward $d$-transfer map, $H_d$ its
derivative at zero, $\mathcal P_h$ the source first return and $U$
its derivative. Conjugating a forward shot by the same reverser at its
ends gives the backward shot. Taking $d$ returns backwards and then
$d$ transfers forwards gives that same backward shot. Hence as germs
$$
 B\mathcal H_h A=\mathcal H_h\mathcal P_h^{-d},\qquad
 B H_d=H_d U^{-d} A.                                          \tag{9}
$$
For example if $d=2m+1$ then $H_d=FM^m$ and
$B F M^m x=F M^m M^{-(2m+1)}x$ for $Ax=x$. This agrees with
$B F=F M^{-1} A$ from (5). If $d=2m$ then $H_d=U^m$.
In both cases $H_d$ takes a source spectral plane isomorphically
to the corresponding target plane.

### Endpoint bases and simple zeros

For either rotation $v=u,w$ use $\theta=2\pi v$ and the
corresponding $D_\lambda,L_\lambda$ of §3 on the source. Write $x_v$
for the normalized vector of §4 on the $A$-fixed line of this plane,
and $y_v=D_\lambda x_v$. Then $Ay_v=-y_v$ and $x_v,y_v$ form
a basis since $D_\lambda^2=-I$. All these choices depend analytically
on $h$. Put $\alpha_v=d\theta/2$ and
$$
 b_v^+=H_d L_\lambda(-\alpha_v)x_v,\qquad
 b_v^-=H_d L_\lambda(-\alpha_v)y_v .
$$
Since $A L_\lambda(t)=L_\lambda(-t) A$ and
$U^{-d}=L_\lambda(-2\alpha_v)$, (9) gives
$$
 B H_d L_\lambda(-\alpha_v)
 =H_d L_\lambda(-2\alpha_v)L_\lambda(\alpha_v)A
 =H_d L_\lambda(-\alpha_v)A
$$
on the source plane. Thus $b_v^+,b_v^-$ are $B$-eigenvectors of
signs $+,-$ respectively. They form a basis of the target plane.
Applying $H_d L_\lambda(-\alpha_v)$ to
$L_\lambda(\alpha_v)x_v$ now gives
$$
 H_d x_v=\cos\alpha_v\, b_v^+ + \sin\alpha_v\, b_v^- .          \tag{10}
$$
In particular the two vectors $b_w^{-\delta}, b_u^{-\delta}$ are a
basis of the forbidden target eigenspace. Along the source fixed space
use the analytic defect
$$
 f_h(X)=\text{coordinates in this ordered basis of }
            \tfrac12(I-\delta B)\mathcal H_h(X),\qquad AX=X .
$$
Its zero is the required shooting condition. In the source basis
$x_w,x_u$ its differential is diagonal with entries $a_w,a_u$, where
$$
 a_v(h)=
 \begin{cases}
 \sin(\pi q v(h)) & q\text{ odd},\\
 \cos(\pi q v(h)/2) & q\text{ even}.
 \end{cases}                                                    \tag{11}
$$
For $4\mid q$ this is also the same-section Chebyshev projection
of [base (6)](base/proof.md).

At $h_*$ the selected factor $a_u$ vanishes. In the even case $p$
is odd by reduction. In both cases the absolute derivative is
$\pi d\,u'(h_*)>0$. A zero of $a_w$ would force $qw(h_*)$ integral
(odd integral for even $q$). Thus $a_w(h_*)\ne0$. This is exactly
where we use the nonintegrality hypothesis. If both factors vanish,
the differential has rank zero and this proof does not apply.
For even $q$ the excluded even-integral companion would not itself
annul the cosine. We keep (1) throughout.

### Analytic division

Write
$$
 X=e(x_u(h)+k x_w(h)),\qquad \Phi(e,k,h)=f_h(X)/e .
$$
For every nearby $k,h$, $f_h(0)=0$. Analytic expansion in $e$
therefore gives a joint real analytic extension through zero. It
is even in $e$ by $Z$ equivariance and has value
$$
 \Phi(0,k,h)=(k a_w(h),a_u(h)).
$$
At $(0,0,h_*)$ the derivative in $(k,h)$ is diagonal with entries
$a_w(h_*),a_u'(h_*)$, both nonzero. The analytic implicit function
theorem gives unique local analytic $k(e),h(e)$ with $k(0)=0$,
$h(0)=h_*$ solving $\Phi=0$. Both are even by uniqueness. Thus
$X'(0)=x_u(h_*)\ne0$, $X(-e)=-X(e)$, and $X(e)\ne0$ off zero.
When $h_*$ is an endpoint, the analytic maps on its open neighborhood
are used. Only the limiting height is required to lie in $L$.

In fact these data exhaust the nearby nonzero solutions of this
particular shooting condition. Otherwise take solutions tending to
$(0,h_*)$ outside the germ and pass to a subsequence with $X/|X|$
convergent. Uniform differentiability forces the limit into the
kernel $\mathbb R x_u(h_*)$. In the moving basis the coefficient
$e$ of $x_u$ is then eventually nonzero and the ratio $k$ tends
to zero. This contradicts the local uniqueness just proved.

## 6. Closure, clearance and the least physical period

Let $\gamma$ be the quotient solution starting at the constructed
point, and $s_1$ the regularized duration of the shot. Write
$\mathcal R$ for its initial reverser, $D_*=1$ (identity) in the
odd case and $D_*=Z$ in the even case. The endpoint reverser is
$D_*\mathcal R$. Uniqueness gives
$$
 \gamma(-s)=\mathcal R\gamma(s),\qquad
 \gamma(s_1+s)=D_*\mathcal R\gamma(s_1-s),\qquad
 \gamma(2s_1+s)=D_*\gamma(s).
$$
This also constructs the continuation by reflection. In the odd
case there are two arcs of $d=q$ transfers, in the even case four
arcs of $d=q/2$ transfers. Either way there are $2q$ consecutive
transfers and $q$ returns to the starting section. The arcs have
equal regularized times and equal integrals of $2r$. In the even
case the second half is the $Z$ image of the first.

Write $U$ now at $h_*$. For $1\le m<q$, the derivative at zero of
$$
 \mathcal P_{h(e)}^m X(e)-X(e)
$$
is $(U^m-I)x_u(h_*)$, since $\mathcal P_h^m(0)=0$ for all nearby
$h$. On the selected plane the two multipliers are primitive
$q$-th roots by (1). Thus this derivative is nonzero. Dividing each
difference by $e$ and using continuity excludes all these shorter
returns simultaneously on a sufficiently small punctured interval,
as there are only finitely many for this $q$. The least return
count is $q$.

At every hit of either type the derivative in section coordinates
is a nonzero vector in the selected plane. Indeed $F$ carries the
plane to its counterpart, the other transfer has derivative
$M F^{-1}$, and all are invertible. There is no contribution from
height variation at zero. By §4 at each C hit we have
$b=eB+O(e^2)$ with $B\ne0$. For all sufficiently small $e\ne0$
this holds with $b\ne0$ at all $q$ C hits. A collision would require
$a=b=0$, and within a collision window it would be the unique hit
of $\Re a=0$ in that phase chart. Outside these windows $r$ stays
positive by compactness and continuity from the vertical solution.
The entire orbit is therefore collision-free.

The time change is now strictly positive. The correspondence between
physical states and phase classes is bijective here by §2, so a
shorter physical period would yield an earlier return to the very
same section point. That would be one of the excluded positive
return counts below $q$. The common integral of $2r$ on one arc
therefore gives the fraction of the **least** period in the table.
The sum over the $q$ returns varies analytically in the regularized
data and tends to $qT(h_*)$. The regularized arcs converge, and the
positions converge also in normalized physical time. Indeed on a
common rescaled regularized interval the normalized time integrals
converge uniformly to a strictly increasing continuous map (only
isolated zeros of $r$). The inverses converge uniformly by uniform
continuity of the limiting inverse. No convergence of momentum at
collision is asserted.

## 7. Geometry, symmetries and distinctness

### Transverse hits

The two endpoints of each shot are fixed by the required physical
reversers. Physical velocity transforms by the negative of the
position reflection, by $\dot x=p_x+y$, $\dot y=p_y-x$,
$\dot z=p_z$. Thus the velocity at each is normal if nonzero.
At either endpoint the allowed real component $\beta$ of $b$
has nonzero first derivative by the projection argument in §6.
The allowed component of $c$ is $k_0\beta+o(\beta)$ with $k_0$
the appropriate slope of §4, since the endpoint variation lies in
the fixed line of that reverser in the selected plane.

* At P1, $b=\beta$, $c$ is imaginary and $x=2a\beta$. At P3,
  $b=i\beta$, $c$ is real and $y=2a\beta$. As $v\to0$,
  $a\to\sqrt{h_*}$, the momentum formula gives
  $$
   \frac{\dot y}{\beta}\longrightarrow
          \frac{k_0-2h_*}{\sqrt{h_*}}\quad(\mathrm{P1}),\qquad
   \frac{\dot x}{\beta}\longrightarrow
          \frac{k_0+2h_*}{\sqrt{h_*}}\quad(\mathrm{P3}).
  $$
  Both are nonzero by §4. The positions tend to the apex.
* At C1, $b=i\beta$, $c$ is real. At C3, $b=\beta$, $c$ is
  imaginary. In (3), $\eta/\beta^2$ tends to $-k_0/(-\sqrt2)$
  and $k_0/(-\sqrt2)$ respectively. Hence $x=2\eta\beta$ at C1
  and $y=-2\eta\beta$ at C3 are nonzero. Here
  $r=\beta^2+O(\beta^4)$ and $z=-\beta^2+O(\beta^4)$. The leading
  term in horizontal momentum is $v b/r$, since $\bar a c=O(\beta^3)$.
  Thus $\beta\dot y\to-\sqrt2$ at C1 and
  $\beta\dot x\to-\sqrt2$ at C3. Both positions tend to the origin.

### No affine plane

A single argument works even without a half turn. For $e\ne0$ apply
the invertible linear rescaling $(x,y,z)\mapsto(x/e,y/e,z)$.
Start counting at any P hit and let $v_P\ne0$ be its section
variation at zero. The $q$ consecutive rescaled P positions tend to
$$
 \big(2\sqrt{h_*}\,\operatorname{pr}_B M^j v_P,\ h_*\big),
       \qquad 0\le j<q,                                         \tag{12}
$$
where $\operatorname{pr}_B$ extracts the first two real coordinates.
By §3 and (1) the vectors $M^j v_P$ in the basis
$v_P,D_\lambda v_P$ are the vertices of a regular $q$-gon in
some order. By §4 the horizontal map is invertible on that plane.
Any three distinct vertices are noncollinear, since a line meets the
unit circle at most twice, and $q>2$. A rescaled C position tends
to zero since $b,c=O(e)$ and $a=O(e^2)$ there by (3).
The limiting four points, three at height $h_*>0$ and one at zero,
are affinely independent. Their difference determinant stays nonzero
by continuity. This proves nonplanarity.

### Which reflections can occur

For odd $q$, if the other vertical reverser also preserved the orbit,
their product $Z$ would preserve it. Any commuting symmetry preserving
a primitive periodic phase orbit acts there as a time translation
by uniqueness. For $Z$ the shift must be zero or half the period
since $Z^2=1$. Zero is impossible at a P hit with nonzero horizontal
position. The half shift permutes the $q$ P hits, which are preserved
as a set since the section is $Z$-invariant. This would be a fixed-point-free
involution of an odd set.

For odd $q$ the unparametrized position trace itself also lacks the
other coordinate reflection for sufficiently small $e\ne0$. Otherwise,
along a sequence $e\to0$ the traces would be invariant under $Z$.
The full rescaled position curves converge uniformly in rescaled
regularized time. Indeed positions depend analytically on amplitude
over compact arcs, their horizontal components at zero vanish identically,
and one may rescale each successive transfer to a unit interval.
The limiting trace at height $h_*$ consists exactly of the points
(12), since only P times have that limiting height. It would be
$Z$-invariant by compactness of the parameter interval and uniform
convergence. But the $q$ nonzero horizontal vectors there are
distinct and cannot pair into opposites for odd $q$.

For completeness, a vertical-plane time reflection through the
vertical axis must be one of these two on a nonplanar orbit.
In position form the Hill equation is
$$
 \ddot Q+2e_z\times\dot Q=-Q/r^3+\operatorname{diag}(3,0,-1)Q .
$$
A vertical reflection anticommutes with $e_z\times$. Substituting
the reflected time-reversed solution forces the reflection to
commute with the diagonal matrix on all positions. These span
three-space by nonplanarity, so the distinct diagonal entries force
a coordinate reflection.

It follows that the two odd families are distinct. Opposite
amplitudes are related by $Z$, and in the odd case they cannot be
time translates by the same argument. For even $q$ they are time
translates by §6. Two phases of a primitive orbit fixed by $R_1$
must differ by zero or half a period modulo its period, since
composing the two time reflections gives translation by twice the
difference. On an even branch both such phases have the same
height by $Z$. In each even row one family has an $R_1$ point near
the apex and the other has one near the origin. The height ranges
are disjoint after shrinking neighborhoods. Thus the two families
in either even row cannot share a nonzero orbit.

## 8. Every denominator from 511

Consider only $u=\xi$ in this section. For integers $p\in qI$,
the companion test is $f(p)\notin\mathbb Z$, with $f(t)=qY(t/q)$.
We adapt [base §5](base/proof.md) without a divisibility restriction.

### The possible exceptional set

By (7), $-4/q<f''<0$. Take integer $a<b<c$ in $qI$ with integer
values of $f$. Strict concavity makes
$$
 D=(c-a)(f(b)-f(a))-(b-a)(f(c)-f(a))
$$
a positive integer. Subtract the chord from $a$ to $c$ and a multiple
of $(t-a)(t-c)$ chosen to make the remainder zero also at $b$.
Twice applying Rolle's theorem gives the multiplier $f''(s)/2$
for some $a<s<c$. Consequently
$$
 1\le D<\frac{2}{q}(c-a)(b-a)(c-b)\le\frac{(c-a)^3}{2q}.
$$
Each interval of length at most $q^{1/3}$ therefore contains at most
two such abscissae. Subdivision of $qI$ into
$\lceil q^{2/3}/100\rceil$ equal pieces gives at most
$2\lceil q^{2/3}/100\rceil$ exceptions, including unreduced fractions.

### The infinite tail

Let $\omega(q)$ count the distinct prime divisors. Inclusion–exclusion
over these primes gives a reduced count at least
$\varphi(q)/100-2^{\omega(q)}$. Indeed for each subset product $d$
the number of multiples of $d$ in $qI$ differs from $q/(100d)$ by
at most one, by scaling the open interval. Summing the main terms
gives the Euler product for $\varphi(q)/100$.

The factors of $\varphi(q)/q$ for 2 and 3 contribute at least $1/3$
together, including when either is absent. For every prime $r\ge5$,
$1-1/r\ge4/5>r^{-1/6}$ by $5(4/5)^6>1$.
The product of the distinct primes $\ge5$ dividing $q$ is at most
$q$. Thus $\varphi(q)\ge q^{5/6}/3$. Also
$$
 \frac{(2^{\omega(q)})^3}{q}
 \le\prod_{r\mid q,\ r\ \mathrm{prime}}\frac{8}{r}
 \le \frac{8^4}{2\cdot3\cdot5\cdot7}<27.
$$
For $q\ge8\,000\,000$ let $t=q^{1/6}$, so $t\ge14$.
The reduced count exceeds
$$
 t^5/300-3t^2>t^4/50+2\ge 2\lceil q^{2/3}/100\rceil .
$$
Indeed $(14/300-1/50)14^2>3+2/14^2$. This proves existence on
the entire tail. Moreover the possible exceptional proportion among
reduced numerators is $O(q^{-1/6})$ through all integers.

### The finite prefix and sharpness

[denominators.py](denominators.py) checks $511\le q<8\,000\,000$
with integer arithmetic. The exact candidates are the integers from
$\lfloor 12q/100\rfloor+1$ through $\lceil 13q/100\rceil-1$.
No parity restriction is imposed.

* For 7,999,440 denominators it finds $p,p+2$ in the interval with
  $\gcd(p(p+2),q)=1$. By (7) and the mean value theorem
  $.478<f(p+2)-f(p)<.558$, so at least one value is nonintegral.
* For the other 49 it finds a reduced candidate with a strict
  Taylor enclosure inside consecutive integer bounds. With
  $a=8p-q$ the enclosure is the interval sum
  $$
    q[.06904,.06905]+(a/8)[.258,.259]
             +(a^2/(64q))[-1.8,-1.4] .
  $$
  This follows from (7) at $1/8$ and Taylor's theorem with second
  derivative remainder. Both outer endpoints are strict because
  the constant term is strictly enclosed. The program multiplies by
  $100000\cdot64q$, orders the linear endpoints according to sign
  and checks equal integer floors after division by this scale.
  Strictness covers possible equality of the lower bound with an integer.

These counts sum to $8\,000\,000-511$. At $q=510$ the only candidates
$62,63,64,65,66$ have gcds $2,3,2,5,6$ with 510. Thus the cutoff
cannot be decreased. Combining with §§4–7 proves the theorem.

### A shorter independent verification of the prefix

[prefix.py](prefix.py) gives a second route. From 511 to 4850 inclusive,
it finds a reduced witness by the Taylor test alone, evaluating all
eight corners of the enclosure in rational arithmetic. For
$4851\le q<8\,000\,000$ it suffices to check seven short rows.
Represent even $q$ by $\pm r$ modulo 16 and odd $q$ by $\pm r$
modulo 8. The table is for $+r$. For $-r$ replace every offset $a$
by $-a-16$.

| $r$ | offsets $a$ | lower bound on $q$ if all pairs fail |
|---|---|---|
| 0 | $-8$ | impossible |
| 8 | $-32$ | impossible |
| 2 | $-10,22,-74,-122,118,166$ | 20,947,773 |
| 4 | $-12,4,-44,52,-92,148,-188$ | 41,262,585 |
| 6 | $-14,2,34,-62,-158,178$ | 15,260,385 |
| 1 | $-9,-17,-41,31,-89,-113$ | 55,975,305 |
| 3 | $-11,-3,37,-59,-83,133$ | 11,192,685 |

Each offset gives the integers $p=(q+a)/8$ and $p+2=(q+a+16)/8$.
For even $q$ they are odd. Both belong to $qI$ since
$\max(|a|,|a+16|)\le194<q/25$. If the pair fails coprimality,
an odd prime divides both $q$ and $p(p+2)$, hence divides the odd
part $m_a$ of $|a(a+16)|$. Within each row the $m_a$ are pairwise
coprime. If one equals 1, that pair always works. Otherwise failure
of all pairs forces $q$ to be divisible by a product of distinct
primes, one for each offset. The product of the least divisors
above 1 of the $m_a$ gives the last column. The sign replacement
preserves every $m_a$. This proves the claim by (7) and the same
two-point test. The script checks each residue, the gcd conditions
and these product bounds by trial division.

## 9. Computational proof and dependencies

[verification.log](verification.log) records the replay of
[checks.sh](checks.sh) and the Lean proofs by [run.sh](run.sh).
All interval and counting operations are integer or rational, with
outward rounding. The underlying finite lemma is used with its proof
in [base §8](base/proof.md). Here are the inputs and error controls
so that the dependence on that lemma and the extra direction tests
can be checked separately.

1. The 8 rows of [samples.txt](base/samples.txt) encode $F,F_h$ at
   $h=j/2000$ for $j=829,835,\ldots,871$. Each integer $n$ represents
   an enclosure $(n-1,n+1)10^{-19}$. [samples.py](base/samples.py)
   verifies strict containment twice. The [ascending solver](base/base/verify.py)
   evolves (4) from the collision with $V=\sqrt2$ and identity
   transfer, using interval Taylor steps of length $1/64$ with a
   Picard tube for the degree-19 remainder, also for the partials
   in $\Gamma$. It brackets the first $V=0$, refines by interval
   Newton, and adds $G_s(-V_\Gamma/V_s)$ to the fixed-time derivative.
   Then $F=RG^{-1}R$ by reversal, with the derivative of the inverse
   and the factor $g'(h)$ included. The [descending solver](base/base/check.py)
   uses $t=\tan(\phi/2)$ from 0 to 1, 32 steps of degree 32 with
   differentiated intervals. On the complex disks of radius $1/4$
   about step starts the bounds on each solution component and
   its derivative are $2^{16}$ by the norm estimates of base §8.1.
   The omitted series at distance $1/32$ costs at most
   $2^{16}(1/8)^{33}/(1-1/8)$ in each component.
2. For each entry $f$ of $F$, the polynomial of degree at most 15
   interpolating the true values and derivatives has errors through
   order $k=0,1,2$ bounded by
   $$
    3000\cdot 5^{16}\frac{16!}{(16-k)!}(.021)^{16-k}.
   $$
   In brief, complexify the four real equations (4) in $h$ using
   $A^2=h\cos^2\phi$, $0\le\phi\le\pi/2$. On radius $1/5$ about
   each $h\in L$, $.2<|h|<.64$, $|D|>1.5$ with a holomorphic
   branch by factoring out $2/h$, and $|g|<10.5$. Scaling $W$ by
   $1/4$ bounds the coefficient row sums in $\phi$ by
   $(4+2(.64))/1.5$, hence $|f|\le4e^6<3000$ by iterated
   integration. Cauchy bounds $|f^{(16)}|$ by $3000\cdot 5^{16}16!$.
   The interpolation error has 16 zeros counting multiplicity, so its
   $k$th derivative has at least $16-k$ by Rolle. At any other point
   subtract a multiple of the monic product with those $16-k$ roots
   so as to vanish there too. Repeated Rolle bounds the multiplier
   by $\sup|f^{(16)}|/(16-k)!$. Bounding each distance by $.021$
   proves the asserted error, without differentiating a pointwise
   remainder.
3. [enclose.py](base/enclose.py) encloses this polynomial by repeated-node
   Newton interpolation with the sample boxes. On 420 closed cells
   it applies Horner evaluation in $h-.425$, with two derivatives,
   then adds the three errors. It uses $F^{-1}=-J_0 F^T J_0$ in
   (5) and the quadratic formula on the plus block of $M$,
   with positive discriminant checked. It verifies (6) and (7)
   via the derivatives of $\arccos$, including a bracket for
   $\xi=1/8$ at $.4253432,.4253433$ and rational cosine bounds.
   [crosscheck.py](base/crosscheck.py) independently uses an exact
   inverse of the Hermite data matrix, dyadic boxes on 16800 cells
   and implicit spectral derivatives. The precise differentiation,
   center and rounding arguments are in base §§8.2–8.4.
4. [directions.py](directions.py) reuses the primary interpolation
   and transfer functions. Cell $n$, $0\le n<420$, uses
   $h-.425\in[-21\cdot420+42n,-21\cdot420+42(n+1)]/(2000\cdot420)$.
   For each matrix and $j=0,1$ it checks the sign by taking the
   positive reciprocal of $-U_{0,3}$ or $U_{1,2}$ and restoring the
   sign. It multiplies the interval for $\lambda-U_{jj}$ by the
   signed reciprocal to check strict inclusion in §4 for both roots.
   The line index for the second root is interchanged only in
   selecting the proposed bounds, never in the quotient. The
   resulting hulls are printed rounded out to millionths. The exact
   slope swap supplies a second proof from the first-root tests.
5. [denominators.py](denominators.py) and [prefix.py](prefix.py)
   have no input data and use only (7) as numerical premises.
   Both tests are justified in §8. [Negative controls](base/negative.py) are
   diagnostic and play no role in the logical implication.

The proof relies on exact Python integer, rational and integer-square-root
semantics. It gives a neighborhood for each selected crossing without
specifying a numerical amplitude size. Neither simultaneous resonances
nor continuation outside these neighborhoods is required or resolved.
