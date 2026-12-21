# Spatial Hill resonances for all sufficiently large multiples of four

## 1. Theorem

For the spatial circular Hill Hamiltonian of
[Aydin and Batkhin, §2.1](https://arxiv.org/pdf/2410.21245#page=5), put
$$
 H=\tfrac12|p|^2-1/r+yp_x-xp_y+\tfrac12(r^2-3x^2),
 \qquad r=|(x,y,z)|,\qquad \Gamma=-2H .
$$
Here $p$ in the Hamiltonian is momentum. In fractions $p/q$ it denotes
an integer. Denominators are positive. Use the geometric reversers $R_1=\rho_1$ and $R_3=\rho_3$
reflecting positions across $y=0$ and $x=0$, respectively, with
momenta acted on by the negatives of those reflections. Their product
$Z$ rotates through $\pi$ about the vertical axis. This choice follows
the paragraph before the [conjecture in §2.4.2](https://arxiv.org/pdf/2410.21245#page=12).
A point fixed by the printed $\rho_2$ would have $z=0$, incompatible
with a limit at the positive apex.

Parameterize the upper vertical collision orbit by its maximum height
$h$, with $\Gamma=g(h)=2/h-h^2$. Write $T(h)$ for its primitive
physical period with collision regularization. Use the two stability
indices $\sigma<\tau$ (half sums of reciprocal transverse multipliers)
and the principal rotation numbers
$$
 \xi(h)=\frac{\arccos\sigma(h)}{2\pi},\qquad
 Y(\xi(h))=\frac{\arccos\tau(h)}{2\pi}.
$$
Set
$$
 L=[.4145,.4355],\qquad I=(.12,.13).
$$
Terminating decimals denote exact rationals.

**Theorem.** On $L$ the indices are real, simple as roots of the
index polynomial and strictly between zero and one. The function $\xi$
is analytic with positive derivative and its image contains $I$ in
its interior. For **every** $q=4n\ge396$ there is an integer $p$
with
$$
 \gcd(p,q)=1,\qquad p/q\in I,\qquad qY(p/q)\notin\mathbb Z.       \tag{A}
$$
For any positive $q=4n$ and any $p$ satisfying (A), let $h_*$ be the unique
height in $L$ with $\xi(h_*)=p/q$. There are two distinct real
analytic local branches through the $q$-fold traversal at $h_*$,
in regularized section coordinates. For each sufficiently small
nonzero signed amplitude, the physical orbit is collision-free, lies
in no affine plane, and has **least** period tending to $qT(h_*)$
as amplitude goes to zero. It hits $y=0$ and, a quarter of its least
period later, $x=0$ with nonzero velocities orthogonal to the planes.
On one branch both positions tend to $(0,0,h_*)$. On the other both
tend to the origin. Opposite amplitude signs on the same branch
describe time translates. The amplitude neighborhoods may depend on
the resonance.

In fact at most $2\lceil q^{2/3}/100\rceil$ integers $p$ in $qI$
fail the last condition of (A). Thus asymptotically almost all reduced
fractions there work for each such denominator. The cutoff 396 is
sharp among multiples of four for this $I$. At $q=392$ the candidates
48, 49 and 50 all have a common factor with 392.

**Proof plan and provenance.** Sections 2–3 and the local geometry
in §§6–7 adapt the supplied [eighth-cover proof](base/proof.md).
The general return identity is (6). The uniform estimates stated in
§4 and proved in §8 yield a strictly concave graph. Section 5 counts
its possible lattice hits and supplies the effective cutoff. We use
only the linear transfer on a half traversal for numerical bounds,
independently of $q$. The implicit equation and the primitive
multiplier argument give exact local conclusions at arbitrary selected
denominators.

## 2. KS regularization and two local sections

Identify a horizontal pair with a complex number. Use $u=(a,b)$,
$w=(v,c)$ in $\mathbb C^2$ with the real Euclidean pairing, and put
$$
 x+iy=2\bar a b,\quad z=|a|^2-|b|^2,\quad
 r=|a|^2+|b|^2,\quad J=\Im(\bar a v+\bar b c).
$$
These are Kustaanheimo–Stiefel (KS) coordinates. We derive the needed formulas to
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
$(-ia/2,ib/2)$ gives $xp_y-yp_x=\ell=\Im(\bar b c-\bar a v)$.
Take the Hamiltonian with canonical variables $u,w$
$$
 K=\tfrac12|w|^2-1+\tfrac12\Gamma r+\tfrac12 r(r^2-3x^2)-r\ell .
$$
It preserves $J$ since the latter generates common phase and $K$ is
invariant. On $J=K=0$, the motion projects for $r>0$ to Hill motion with
$dt/ds=2r$, where $s$ is regularized time. Indeed the pullback of
$p\cdot dQ$ is $2w\cdot du$ on $J=0$ and $K=r(H+\Gamma/2)$ there.
Let $\pi$ denote the projection from $J=0$ with $r>0$,
and use the canonical symplectic form $-d(p\cdot dQ)$ downstairs.
The pulled back form is twice the restricted canonical form upstairs.
Pair the Hamiltonian vector of $K$ with any vector tangent to $J=0$.
On $K=0$ this gives $dK=r\,d(H\circ\pi)$ on such vectors. Hence the
projection of the vector field pairs against every projected vector
as $2rX_H$ does. The projections span by the position submersion and
the displayed momentum formula. This proves the time factor.
The phase action on pairs $(u,w)$ remains
free at $u=0$ on $K=0$ since $|w|^2=2$ there.

We can subtract $ir(u,w)$ from the equations without changing the
quotient flow, by a common phase rotation depending on time. Direct
differentiation gives, with $D_0=\Gamma+3r^2-3x^2-2\ell$,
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
Near each section the phase choice is analytic, using a nonzero
complex coordinate divided by its modulus to choose the phase.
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
Section conditions here include the chart neighborhoods, chosen disjoint
with closures meeting the vertical orbit only in the appropriate small
arcs.
The same argument applies at segment ends by extending slightly in
time. The passage maps are local diffeomorphisms by flowing backward.
The sections are invariant under each reverser with symmetric chart
neighborhoods. Hence a forward passage, conjugated by a reverser,
is a backward passage between the same sections, including at the
vertical solutions.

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
passage. By time reversal the next passage is the inverse of the
first conjugated by the two section actions. Its derivative is
$R F^{-1}(-R)=-R F^{-1}R$. Put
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
$\lambda\pm i\sqrt{1-\lambda^2}$.
In particular $U$ on this plane is diagonalizable over $\mathbb C$.

Let $E$ be either symmetry space, $\Pi_E$ projection along the other,
and $D_E=S_U|_E$. For all integers $m\ge0$,
$$
 \Pi_E U^m|_E=T_m(D_E),\qquad T_m(\cos\theta)=\cos(m\theta).
                                                               \tag{6}
$$
Indeed $R U^m R=U^{-m}$, so the left side is the restriction of
$(U^m+U^{-m})/2$ to $E$. These averages start with $I,S_U$ and
obey the recurrence $A_{m+2}=2S_U A_{m+1}-A_m$ by multiplication.
This is the Chebyshev recurrence and the cosine formula follows by
angle addition. Here $T_m$ with a subscript denotes a polynomial,
whereas $T(h)$ is a time.

## 4. Uniform estimates and the rotation graph

The finite lemma proved in §8 gives the following open bounds on $L$.
Subscripts $h$ mean derivatives with respect to height.
$$
 \begin{aligned}
 .68&<\sigma<.74, &.90&<\tau<.92,\\
 -2.6&<\sigma_h<-2.2,&-.38&<\tau_h<-.35,\\
 \sigma(.4145)&>.731,&\sigma(.4355)&<.683 .
 \end{aligned}                                                 \tag{7}
$$
These indices are analytic by the quadratic formula with positive
discriminant, and $\xi_h=-\sigma_h/(2\pi\sqrt{1-\sigma^2})>0$.
For $\delta=\pi/100<.032$, both
$\cos(\pi/4\pm\delta)$ lie between
$(1-.032^2/2-.032)/\sqrt2>.683$ and $(1+.032)/\sqrt2<.731$.
Thus every $\xi\in I$ occurs exactly once in $L$, in its interior.
Analytic inversion defines $Y$ on a neighborhood of $\xi(L)$.
The additional certified estimates are
$$
 .239<Y'<.279,\qquad -3.6<Y''<-2.8,                             \tag{8}
$$
and
$$
 .06904<Y(1/8)<.06905,\qquad .258<Y'(1/8)<.259 .                \tag{9}
$$

For each block with ordered indices $(i,j)$ the following table holds
throughout $L$. The $\sigma$ eigenline has coordinates $(1,k)$ where
$k=(\sigma-U_{ii})/U_{ij}$ by its first row.

| Matrix | $(i,j)$ | sign of $U_{ij}$ | bounds for $k$ |
|---|---|---|---|
| $M$ | $(0,3)$ | $-$ | $(2.1,2.3)$ |
| $M$ | $(1,2)$ | $+$ | $(-3.4,-3.2)$ |
| $N$ | $(0,3)$ | $-$ | $(1.2,1.4)$ |
| $N$ | $(1,2)$ | $+$ | $(-2,-1.9)$ |

The two lines of the $\sigma$ plane therefore project to independent
axes of $B$ at **each** section. The projection is an isomorphism on
that plane. The slope bounds will also ensure nonzero normal velocities
and horizontal offsets.

## 5. Selecting the numerator

### 5.1 At most order $q^{2/3}$ exceptions

Consider the curve $f(t)=qY(t/q)$ on $qI$. It is strictly concave,
with $|f''|<4/q$. Three distinct integer abscissae $a<b<c$ at which
$f$ is integer give a positive integer
$$
 D=(c-a)(f(b)-f(a))-(b-a)(f(c)-f(a)).
$$
To bound it, subtract the chord and then a multiple of
$(t-a)(t-c)$ making the difference zero at $b$ too. Two applications
of Rolle's theorem show that this multiple is $f''(u)/2$ for some
$u\in(a,c)$. Hence
$$
 1\le D<\frac{2}{q}(c-a)(b-a)(c-b)
 \le\frac{(c-a)^3}{2q}.
$$
No three such points fit in an interval of length $q^{1/3}$. Splitting
$qI$ into $\lceil q^{2/3}/100\rceil$ intervals of at most that length
proves the exceptional count, even before requiring coprimality.

### 5.2 A lower bound for available numerators

For $4\mid q$, let $s$ count the odd primes dividing $q$. Start with
odd integers and use inclusion–exclusion on those primes. For a product
$d$ of any subset, odd multiples of $d$ are one residue class modulo
$2d$. Their count in the open interval $qI$ differs from $q/(200d)$
by at most one, by counting integers in a translated and rescaled
interval. The reduced count therefore differs from $\varphi(q)/100$
by at most $2^s$, using the elementary product formula for Euler's
totient.

We have $\varphi(q)\ge q^{5/6}/3$. The factors of $\varphi(q)/q$
for 2 and possibly 3 contribute at least $1/3$. Each prime $r\ge5$
has $(1-1/r)\ge4/5>r^{-1/6}$ since $5(4/5)^6>1$.
Also
$$
 \frac{(2^s)^3}{q}\le\frac14\prod_{r\mid q,\ r\text{ odd prime}}\frac8r
 \le\frac14\frac83\frac85\frac87=\frac{128}{105}<(5/4)^3.
$$
Consequently the reduced count is at least
$q^{5/6}/300-(5/4)q^{1/3}$. For $q\ge10^6$ this exceeds
$q^{2/3}/50+2$. Indeed after division by $q^{2/3}$ it suffices that
$10/300>1/50+5/400+2/10000$. This proves existence for all those
denominators, and the exceptional fraction among reduced numerators
is $O(q^{-1/6})$ as $q\to\infty$ through multiples of four.

### 5.3 Effective prefix

The integer loop [count.py](count.py) covers $396\le q<10^6$ in
steps of four. In $[\lfloor12q/100\rfloor+1,
\lfloor(13q-1)/100\rfloor]$ it scans the odd integers.

* In 249865 cases it finds $p,p+2$ both in range with
  $\gcd(q,p(p+2))=1$. The corresponding $f$ values differ by
  between $.478$ and $.558$ by (8). At least one is nonintegral.
* In the other 36 cases it finds a coprime $p$ by bounding $f(p)$
  strictly between consecutive integers. Put $d=p-q/8$. Taylor's
  theorem and (8)–(9) enclose $f(p)$ in
  $$
    q[.06904,.06905]+d[.258,.259]+(d^2/q)[-1.8,-1.4].
  $$
  The code multiplies by $100000\cdot64q$, using $8d=8p-q$ and
  sorting the linear endpoints to allow either sign. Equal floors
  after division by this scale suffice since the bounds are strict.

This proves (A) for the full claimed range. None of this argument
assumes irrationality of the second rotation number.

## 6. Local shooting at any selected crossing

Fix (A) with $q=4n$. For either choice of section let $\mathcal P_h$
be its analytic first return, $U$ its derivative at zero and $R_s$
the section action of $R_1$. Take $E=\operatorname{Fix}R_s$ and
$E'=\operatorname{Fix}(ZR_s)$. Thus $E=E_+$ at $P$ and $E=E_-$
at $C$. Shooting from $R_1$ to $R_3$ means solving
$$
 f_h(X)=\Pi_E\mathcal P_h^n(X)=0,\qquad X\in E .
$$
This uses $n$ returns to the same section, or $2n$ transfers between
unlike sections. The map is odd by $Z$ symmetry. By (6) its derivative
at zero and determinant are
$$
 H(h)=T_n(D_E(h))=\begin{pmatrix}a_0&b_0\\c_0&d_0\end{pmatrix},
 \qquad \det H=T_n(\sigma)T_n(\tau).
$$

At $h_*$, $T_n(\sigma)=\cos(\pi p/2)=0$ since $p$ is odd. The
height derivative is $-2\pi n\sin(\pi p/2)\xi_h\ne0$.
Also $T_n(\tau)=\cos(\pi qY(p/q)/2)\ne0$ by (A).
The determinant therefore vanishes simply and the kernel is precisely
the $\sigma$ line in §4. On the two eigenlines of $D_E$ one sees that
$$
 H=T_n(\sigma)I+
 \frac{T_n(\tau)-T_n(\sigma)}{\tau-\sigma}(D_E-\sigma I).
$$
In particular $b_0(h_*)\ne0$ by the table, so $b_0$ stays nonzero
on a neighborhood that can depend on $n$.

Use $X=e(1,k)$ in the ordered coordinates of $E$. Divide $f_h(X)$
by $e$. Its analytic power series near $(0,k_*,h_*)$, with $k_*$
the table direction, has vanishing constant term in $e$ for every
nearby $(k,h)$. Division gives an analytic extension even in $e$.
Apply the invertible row operation
$$
 (z_1,z_2)\longmapsto(z_1,d_0z_1-b_0z_2).
$$
At $e=0$ this gives $(a_0+b_0k,\det H)$ since the divided map there
is $H(1,k)$. The derivative in $(k,h)$ at the zero is upper triangular
with diagonal $b_0,(\det H)'$, both nonzero. The real analytic
implicit function theorem gives unique local analytic $k(e),h(e)$
through $(k_*,h_*)$. Both are even by uniqueness. This supplies a
nontrivial solution for every sufficiently small $e\ne0$. The section
germs contain all nontrivial solutions to this local shooting condition
sufficiently near $(X,h)=(0,h_*)$. Otherwise normalize a sequence of
such $X$ by its norm and take a convergent subsequence. Uniform
first-order expansion forces the unit limit into the kernel. Its
first coordinate is nonzero, so the sequence has defined slopes
eventually and they tend to $k_*$. This contradicts uniqueness
for the divided equation.

Suppress $h=h(e)$ and put $Y_s=\mathcal P^n X$. By reversibility
$\mathcal P^n R_s\mathcal P^n=R_s$ as local maps. The shooting
conditions give $R_sX=X$ and $R_sY_s=ZY_s$. Since $Z$ commutes with
$\mathcal P$ and squares to the identity,
$$
 Z\mathcal P^{2n}X=\mathcal P^n R_s\mathcal P^n X=X,
 \qquad \mathcal P^{2n}X=ZX,\qquad \mathcal P^q X=X.             \tag{10}
$$
The half shift is the point at amplitude $-e$. Reflection at $Y_s$
makes the first and second $n$-return arcs equal in duration, and $Z$
repeats those times for the second half. This applies to both
regularized time and the integral of $2r$ since the symmetries
preserve $r$.

**Least return count.** The half shift alone would leave possible odd
reductions of the return count. For each $1\le m<q$ the analytic
difference
$$
 \mathcal P_{h(e)}^m X(e)-X(e)
$$
vanishes at zero and has derivative $(U^m-I)v_*$ there, with
$v_*=X'(0)=(1,k_*)$ embedded in $E$, $U$ evaluated at $h_*$.
Indeed $\mathcal P_h^m(0)=0$ for every nearby $h$, so the partial
height derivative contributes zero. On the $\sigma$ plane, $U$ has
eigenvalues $\exp(\pm 2\pi i p/q)$ of exact order $q$ by (A).
Neither has $m$-th power one, so this derivative is nonzero. Division
by $e$ and continuity exclude every such equality simultaneously in
a punctured neighborhood, since the list is finite for the chosen $q$.
Thus (10) gives least return count $q$.

## 7. From section returns to physical orbits

On either branch, the derivative of the initial data with respect to
$e$ in section coordinates at zero is the nonzero vector $(1,k(0))$
in $E$. Its $h$ variation vanishes by evenness. At every subsequent
$C$ hit in the $q$ returns the derivative is nonzero in the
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
with data over the $q$ returns and tends to $qT(h_*)$. The section map
and regularized passages converge to those of the $q$-fold iterate,
including at the collision phases. Position convergence can equally
be taken in normalized physical time. Indeed after rescaling to a common
regularized time interval the normalized time integrals converge uniformly
to a strictly increasing continuous map (the zeros of $r$ are isolated).
Their inverses converge uniformly by uniform continuity of the inverse
limit and monotonicity. This makes no assertion of momentum convergence
at a collision.

The derivative of $Y_s$ is $U^n$ applied to the initial direction.
It is nonzero by invertibility and is in the opposite line of the
same resonant plane by (6) and the shooting condition.
Consequently at both endpoints of each shooting arc the signed
position component $\beta$ of $b$ in its allowed axis is of first order
in amplitude with nonzero coefficient. The other allowed component
of $(b,c)$, in $c$, is $k_0\beta+o(\beta)$ with $k_0$ the matching table
entry. The fixed sets imply normal velocity since velocity transforms
by minus the position reflection. We check it is nonzero.

* At $P$, for $R_1$ take $b=\beta$, $c$ imaginary. From the momentum
  formula in §2 and $\dot y=p_y-x$,
  $\dot y/\beta\to(k_0-2h_*)/\sqrt{h_*}$. For $R_3$ take
  $b=i\beta$, $c$ real. From $\dot x=p_x+y$,
  $\dot x/\beta\to(k_0+2h_*)/\sqrt{h_*}$. Both limits are nonzero
  by §4 since $2h_*<.871$. At these two points respectively $x=2a\beta$ and $y=2a\beta$,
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

In fact no affine plane contains the orbit. Each endpoint and its half-period translate give a horizontal
difference vector. The two differences span the horizontal directions
by the nonzero offsets just proved. The heights vary since there are both $P$ hits
near $h_*$ and $C$ hits near zero. Finally an orbit cannot occur in
both families. Two phases fixed by the same reverser on a primitive
periodic orbit differ by zero or half a period modulo the period, since
the composition of the corresponding time reflections is a translation.
The half-period shift preserves height by $Z$. The $R_1$ heights of
the two families are in disjoint neighborhoods for small amplitude.

## 8. Proof of the finite lemma

This appendix proves (7)–(9) and the direction table. All nontrivial
numerical inputs are checked by integer arithmetic. The commands are
in [README.md](README.md).

### 8.1 Eight samples and their checks

The rows of [samples.txt](samples.txt) start with $j=829,835,\ldots,871$.
They refer to $h=j/2000$. The next 16 and last 16 integers in each
row encode $F$ and $F_h$, respectively, in row order. Each integer
$m$ is a claim that the entry lies in
$((m-1)10^{-19},(m+1)10^{-19})$. The table is untrusted.
[samples.py](samples.py) verifies every entry by strict containment,
with a choice of two different integrators. Either suffices. It imports
the low-level routines of the supplied [check.py](base/check.py)
and [verify.py](base/verify.py). Their original top-level tests were
specific to a narrow interval and are bypassed. We detail the
estimates that apply to the new nodes below.

All boxes are closed. The decimal routines use integer endpoints in
units $10^{-53}$ and the binary routines use $2^{-166}$. Sums and
differences are exact. Products use the four endpoint products and
round the minimum down and maximum up after scaling. Reciprocals
reverse endpoints on either component away from zero. Square roots
use the integer square root after multiplying by the scale and add
one on the high side. Division rounds the lower endpoint by floor and
the upper by negated floor of the negative, including signed shifts
for powers of two. These rules contain the true outputs by monotonicity
or bilinearity. Domain, sign and strict containment failures stop
the computation. Rational constant checks use exact fractions.

#### Ascending integration

The ascent routine is [base/verify.py](base/verify.py) through
`apex`, with the conversions in `samples.ascending`. It starts at
$A=0,V=\sqrt2$ and evaluates the transfer $G$ up to the first turn.
It integrates the scalar oscillator and (4) from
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
with $2<D<2.3$ since
$2/.436>4$ and $2/.414+2(.436)^2<2.3^2$. The following turn takes three times the first turn
time measured from the initial collision, by oscillator symmetry.
In particular there is only one possible zero of $V$ before $50/64$.
For the bracket $B$ relative to its step start and midpoint $m$, the
mean value theorem retains each true event in
$$
 B\ \cap\ \big(m-V(m)/V'(B)\big).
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
Multiplication by $g'$ gives the height derivative for the samples.

#### Descending integration

In [base/check.py](base/check.py) a Jet is an interval for a function and one for its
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
Use $.414<h<.436$. Then $|(n/d)^2|<1.66$, $|z|<.725$ and
$|D^2-2/h|\le .436^2(1.66+1.66^2)$, so the square root extends
holomorphically with $|D|>1.9$. Also $g<4.67$, $|g'|<12.6$ and
$|\partial_h D^2|\le 2/.414^2+2(.436)(1.66+1.66^2)<16$.
In max row-sum norm,
$$
 \|\mathcal A\|\le\frac{2(2(.725)+4.67+9(.725)^2)}{(7/8)1.9}<14,\qquad
 \|\partial_h\mathcal A\|\le
 \frac{2(2(1.66)+12.6+18(.725)(1.66))}{(7/8)1.9}
 +\frac{14(16)}{2(1.9)^2}<100 .
$$
The routine `samples.descending` checks the rational bounds directly, retaining the unrounded upper bounds for $g$, $|g'|$ and $|\partial_h D^2|$.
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
This inductively validates $F,F_h$. Here only the transfer and its height derivative are required from
the descending integrator.

### 8.2 Uniform interpolation with derivative errors

The following estimates avoid integrating interval data across all of
$L$. Use $\phi$ from (2) as independent variable on $[0,\pi/2]$.
For fixed real $h_0\in L$ the signed oscillator in (4) enters only via
$A^2=h\cos^2\phi$. Complexify **the four real equations**, with
the first real coordinate replacing $\Re B$ before complexification.
On $|h-h_0|\le1/5$ we have $.2<|h|<.64$ and
$$
 |D^2|\ge 2/.64-2(.64)^2>(3/2)^2,\qquad
 |g|\le 2/.2+.64^2<10.5.
$$
There is a holomorphic square root matching the positive branch.
For instance factor $2/h$ from $D^2$ and expand the remaining square
root about 1, since the perturbation has modulus at most $|h|^3<1$.
All bounds hold on a slightly larger disk as well. Scale the two
$W$ coordinates by $1/4$. The row sums in (4), before dividing by
$D$ for the change to $\phi$, are bounded by
$$
 4+2(.64),\qquad (10.5+9(.64)^2)/4+2(.64)<4+2(.64)
$$
in the first and last two rows respectively. Iteration of the linear
integral equation gives a normally convergent series of holomorphic
functions with exponential norm bound. Every initial coordinate
column has scaled sup norm at most 1. On restoring unscaled coordinates
each entry $f$ of $F$ therefore satisfies
$$
 |f|\le 4\exp((4+2(.64))\pi/3)<4\exp(6)<3000.
$$
Cauchy's estimate at the center gives
$|f^{(16)}(h_0)|\le 16!\,3000\,5^{16}$ uniformly.

Let $P$ be the degree at most 15 polynomial matching the **true**
values and first derivatives of $f$ at the eight nodes. This is
ordinary Hermite interpolation at distinct nodes (uniqueness follows
by counting double roots, hence existence by equal dimensions).
The error $g_0=f-P$ has at least 16 zeros counting multiplicity.
Each differentiation reduces that count by at most one through
order 15 by Rolle's theorem between consecutive distinct zeros and
the remaining multiplicities at multiple zeros. For $k=0,1,2$ and
any $x\in L$, choose $16-k$ zeros of $g_0^{(k)}$ with multiplicity.
If $x$ is not a zero, subtract a multiple of the monic polynomial
with those roots so that the difference vanishes at $x$ too.
Repeated Rolle gives a zero of the derivative of order $16-k$ of
this difference. It bounds the multiplier by
$\sup|f^{(16)}|/(16-k)!$, since the polynomial $P$ drops out.
At a zero the error is already zero. As $|L|=.021$ we obtain
$$
 |f^{(k)}-P^{(k)}|\le
 3000\,5^{16}\frac{16!}{(16-k)!}(.021)^{16-k}.                  \tag{11}
$$
This argument bounds the derivatives directly, without differentiating
a pointwise remainder with an unknown intermediate argument.

[enclose.py](enclose.py) uses these three upward-rounded radii.
It forms Newton divided differences on the repeated nodes. The
first difference at a coincident pair is the tabulated first derivative,
and all other differences use the difference of subtable entries
divided by the endpoint gap. This is Newton interpolation in the
coalescing-node limit, obtained by letting the second member of each
pair tend to the first. Only the first divided differences across
those pairs have a vanishing denominator in that limit. The Newton
polynomial converges coefficientwise and matches the derivatives by
taking the same first differences of its interpolation conditions.
Thus interval operations enclose the true $P$. Converting to powers
of $h-.425$ uses nested multiplication by
$(h-.425)+(850-j)/2000$. Horner evaluation with the product rule
propagates ordinary derivatives through order two. Only after
evaluating do we add the errors (11).

### 8.3 From transfer to rotations

Divide $L$ into 420 adjacent closed cells of equal length $1/20000$.
For each cell, enclose the triples $(F,F_h,F_{hh})$ as above and form
(5) using $F^{-1}=-J_0 F^T J_0$ with
$J_0=\begin{pmatrix}0&I_2\\-I_2&0\end{pmatrix}$.
In zero-based indexing the permutation in this formula toggles
the binary digit of value two to exchange the two pairs. The two signs of
$J_0$ and conjugation by $R$ are included in `returns`.
All subsequent triples use the ordinary product rule twice. For
$r=\sqrt{a}$ with $a>0$, use $r'=a'/(2r)$ and
$r''=(a''-2(r')^2)/(2r)$. For plus block
$\begin{pmatrix}a&b\\c&d\end{pmatrix}$ of $M$ compute
$$
 \sigma,\tau=\tfrac12\left(a+d\mp\sqrt{(a-d)^2+4bc}\right)
$$
with strictly positive radicand throughout. Check (7), using the
whole first and last cells for the endpoint bounds. In each of the
four blocks the reciprocal sign check on $U_{ij}$ and the quotient
in §4 give the direction table.

Write $A_1=1-\sigma^2$, $A_2=1-\tau^2$. Differentiating the
inverse cosines and taking a logarithmic derivative gives
$$
 \begin{aligned}
 R_* = Y' &=\frac{\tau_h}{\sigma_h}\sqrt{A_1/A_2},\\
 Y'' &= R_*\left(\frac{\tau_{hh}}{\tau_h}
   -\frac{\sigma_{hh}}{\sigma_h}
   -\frac{\sigma\sigma_h}{A_1}+\frac{\tau\tau_h}{A_2}\right)
   \frac{2\pi\sqrt{A_1}}{-\sigma_h}.
 \end{aligned}
$$
The checker uses $3<\pi<22/7$ here and tests (8) on the union by
taking the hull of the cell outputs.

For (9), repeat the evaluation at $.4253432$ and $.4253433$,
checking $\sigma$ above and below $1/\sqrt2$ respectively.
On the full bracket the program checks $Y'$ in $(.258,.259)$
and $\tau$ in $(.907370,.907372)$. To invert the latter, the cosine
of $2\pi(.06904)$ exceeds $.907372$ and that of $2\pi(.06905)$ is
below $.907370$. The code uses alternating cosine sums through
degrees six and eight for the respective bounds. It verifies
$3.14159<\pi<3.14160$ by alternating arctangent sums through
degrees nine and eleven in Machin's identity
$\pi=16\arctan(1/5)-4\arctan(1/239)$.
Indeed the tangent of $4\arctan(1/5)$ is $120/119$ by two doublings,
and subtracting $\arctan(1/239)$ gives tangent one with the angle
in $(0,\pi/2)$. This finishes the finite lemma and the theorem.

### 8.4 Additional checks

The preceding proof uses [enclose.py](enclose.py) after validation
of [samples.txt](samples.txt). An alternative implementation,
[crosscheck.py](crosscheck.py), checks the interpolation, the
spectral bounds, the four directions and the center tests up through
the bounds on $\tau$ and $Y'$ using the dyadic operations from
[base/verify.py](base/verify.py).

It uses $u=2000h-850$ and inverts the rational matrix whose rows
at each node are the values and $h$ derivatives of $1,u,\ldots,u^{15}$.
The inverse is checked by exact matrix multiplication. It maps
the sample centers to power coefficients, with errors at most the
absolute row sums times $10^{-19}$. After differentiating the
polynomial explicitly, the checker evaluates each derivative by
Horner's rule and adds (11). It uses 16800 cells and 10 subintervals
of the narrow center bracket. With $K_1=R J_0$, one has
$G=K_1F^T K_1$ since $J_0R=-R J_0$. This gives $M,N$ and the
first two derivatives of $M$ by matrix products. For trace $l$ and
determinant $d$ of its plus block and either root $s$,
$$
 (2s-l)s'=l's-d',\qquad
 (2s-l)s''=l''s+2(l'-s')s'-d'' .
$$
Here $2s-l$ is the signed square root of $l^2-4d$.
The code differentiates each angle separately and uses the chain
rule for the first and second derivatives of the graph. It agrees
with all the inequalities tested in common.

[negative.py](negative.py) tests rejection of an altered transfer
derivative in each integrator, a shifted interpolation input in the
center test and the empty denominator 392 in the witness search.
These are diagnostic checks. The proof relies on the positive
enclosures and the mathematical arguments above.
