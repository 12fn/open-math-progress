# Exceptional heights of the vertical Hill orbit

We prove the [23-event theorem and sign table](README.md) for all
positive heights. We take equations (5)–(12), the section conventions and
the analytic small-height splitting from [the base proof](base/proof.md).
Specifically the Hamiltonian is
$H=|p|^2/2-1/|Q|+yp_x-xp_y+(|Q|^2-3x^2)/2$,
with vertical apex $h>0$, $-2H=2/h-h^2$ and
$\epsilon=h^{3/2}/\sqrt2$. We use the fifteen analytic functions of
[base §5](base/proof.md), with its convention for the return phase.
The prior-work search is recorded separately (unpublished note).

The computation has two parts. On the bounded part we interpolate
the transfer, including its first three derivatives with rigorous
error bounds, and isolate the zeros of simpler factors of the tests.
At high energy a change of frame in the collision layer gives a
convergent expansion and bounds for the remaining semi-infinite
interval.

## Polynomial factors

Use the plus blocks with ordered coordinates (0,3). At either section,
if the plus block is $\left(\begin{smallmatrix}a&m\\j&d\end{smallmatrix}\right)$
then the minus block in order (1,2) is
$\left(\begin{smallmatrix}d&-m\\-j&a\end{smallmatrix}\right)$.
Indeed the symplectic pairing between these bases has rows $(0,1),(-1,0)$
and $S_U$ is symplectically self-adjoint. Thus the slope evaluations
at a common slope coincide. Indeed the minus block is the adjoint
of the plus block for that pairing, and for the second evaluation
the argument of the quadratic is the trace minus the first argument.
For $b=(a+d)/2$, $g=(a-d)/2$ and
$c=g^2+mj$ the indices are $b\pm\sqrt c$. The common slope test at $r$
is $m(mr^2+2gr-j)$. At C denote the plus entries by $u,n,k,v$ in
row order, giving $-nk$ for the slope test.

More generally we use these letters also for both blocks scaled by
$f>0$, with a common change of coordinates dividing the lower pair
by a positive factor. Then $b\pm\sqrt c$ are the scaled indices.
The signs and zeros of the off-diagonals persist. Use the slope in
the changed coordinates. The slope tests then have a common extra factor
$f^2$, as do $P(\pm1)$ represented by $(f\mp b)^2-c$.

In a local increasing or decreasing coordinate $x$, denote differentiation
by a prime. Put
$$
 L=fc'-2f'c,\qquad T=2(fb'-f'b),\qquad D=L^2-cT^2,
 \qquad U=f^2-b^2-c,\quad V=2b.
$$
Use a formal square root $z^2=c$. With $\lambda_\pm=(b\pm z)/f$,
$L\pm Tz=f^3(\lambda_\pm-\lambda_\mp)\lambda_\pm'$,
and $U\pm Vz=f^2(1-\lambda_\mp^2)$. Thus $D$ is $D_l$
times the positive factor $f^6(d\epsilon/dx)^2$ at simple indices by
the base implicit derivative identity. Define
$$
 A_\pm=(L\pm Tz)^2(U\pm Vz)=R\pm Wz,\quad
 [X,Y]=2c(XY'-X'Y)+c'XY,
$$
$$
 H=2[L,T](U^2-cV^2)+D[U,V].
$$
The numerator of the derivative of $(A_++A_-)^2/(A_+ A_-)$ is
$(A_++A_-)(A_+-A_-)(A_+'A_--A_+ A_-')=4RWDH$.
Indeed $z(A_+'A_--A_+ A_-')=DH$ by the product rule. Equivalently,
$[R,W]=DH$, and the two symmetric expressions in the new coordinate
are $2R$ and $R^2-cW^2$. These polynomial identities extend across
$c=0$. In the original coordinate with $f=1$
this gives precisely $K_s$. In general $A_\pm$ acquire the common
factor $f^8(d\epsilon/dx)^2$, giving its fourth power times
$d\epsilon/dx$ in the numerator transformation. Thus only the
orientation matters for the sign of the product. Individually,
$R,W$ acquire positive factors, with an extra $1/f$ for $W$ since
$z$ scales by $f$. Consequently $H$ acquires the factor
$f^{11}(d\epsilon/dx)^3$, first where the other factors are nonzero
and then by continuity. This uses no division by an index derivative
at its zero.

The small-height orders used in [diagram.py](diagram.py) are lower bounds
in $\epsilon$ with $x=8\epsilon$, $f=1$. By the base expansion $g,m,j,n,k$
are $O(\epsilon^3)$, $b=1+O(\epsilon^2)$ and $c=O(\epsilon^6)$.
Thus $P(1)$ has order at least four and the inner slope factors order
at least three. The orders of $L,T,U,V$ are at least $5,1,2,0$.
Substitution gives lower bounds $8,10,8,15$ for $D,R,W,H$.

## Finite parameter range

Use $p=\epsilon$, $f=1$ through $\epsilon=1$. Beyond that use
$t=\epsilon^{-2}=2/h^3$, $p=f=t$, dividing both lower coordinates by
$\epsilon$. In this chart the transfer $F$ solves
$$
 \frac{dF}{d\phi}=\frac1{\sqrt{t+m_0^2+m_0^4}}
 \begin{pmatrix}
 -2m_0^2 L_0&I\\(1-t)I+m_0^4 D_0&-2m_0^2 L_0
 \end{pmatrix}F,\qquad m_0=\cos\phi,
$$
with $L_0$ the base quarter-turn and $D_0=\operatorname{diag}(9,-3)$.
The scaled transfer sampled in this chart is $\widehat F=\sqrt t F$.
This diagonal change of coordinates is conformally symplectic. Hence
the usual symplectic inverse is still valid for $F$. Using the linear
formula for that inverse on $\widehat F$ instead gives $\sqrt t F^{-1}$.
Thus forming the two negative products of (6) from the sampled
matrix gives exactly the required scaled blocks. Specifically, with
$R_i$ the entries of $(1,-1,-1,1)$ and $J_i$ those of $(1,1,-1,-1)$,
the reversed matrix used in [diagram.py](diagram.py) has entries
$R_iR_jJ_iJ_j\widehat F_{j\oplus2,i\oplus2}$, where the xor toggles
the upper and lower pairs. In the first chart use $F$ unchanged.
The positive test slope is $2\epsilon$ or $2$ respectively.

### Certified samples

The schedule [nodes.py](nodes.py) specifies rational inputs. The
integers chosen near cosine nodes are stored explicitly. Each sample is
computed by [transfer.cpp](transfer.cpp). Use $u=\sin\phi$ from 0 to
$4/5$, then $u=\cos\phi$ from $3/5$ to 0. Thus $w=m_0^2$ is respectively
$1-u^2$ or $u^2$. Write $u$ affinely in a step variable $s$ going from
zero to one, with absolute step length $d$. The equation for $X=F$ is
$X'=H X/\sqrt Q$, where
$$
 Q=(1-u^2)(a+b(w+w^2)),\quad
 H=d\begin{pmatrix}-2r w L_0&I\\(b-a)I+bw^2D_0&-2r w L_0\end{pmatrix}
$$
and $(a,b,r)$ is $(1,\epsilon^2,\epsilon)$ or $(t,1,1)$. The second
coordinate goes down as $s$ increases, accounting for the positive
sign of $d$ in both pieces.

Bisect until $q=Q_0-\sum_{j>0}|Q_j|3^j>0$ and
$(\sum_j\|H_j\|_\infty3^j)^2\le4q$ (subscripts are power coefficients
and the matrix norm uses row sums). Thus on the complex disk of radius 3
the positive branch extends, and the generator has norm at most 2.
Each column has sup norm bounded by $e^6$ times its initial sup norm
by integration along radii. With $Y=X/\sqrt Q$, use
$X'=HY$, $QY'=HX-Q'Y/2$, initializing $Y$ anew at each step. Hence
$$
 kX_k=\sum_{j=0}^{k-1}H_jY_{k-1-j},\qquad
 k Q_0 Y_k=\sum_{j=0}^{k-1}H_jX_{k-1-j}
       +\tfrac12\sum_{j=1}^k(j-2k)Q_jY_{k-j}.
$$
Terms beyond the degrees of $H,Q$ vanish. At $s=1$ sum $X_0$ through
$X_K$ and widen each entry by $729\,3^{-K}$ times the initial maximum
absolute entry. This dominates the Cauchy tail since $e^6<729$ and
$\sum_{k>K}3^{-k}=3^{-K}/2$. The starting matrix is the identity.
The scaling by $\sqrt t$ in chart two comes last.

Arithmetic uses GMP integers for closed balls $(m\pm r)2^{-320}$.
Addition and integer multiplication are exact. Products round the
center down and bound the scaled radius by rounding down
$2^{-320}(|m_1|r_2+r_1(|m_2|+r_2))$ and adding two units. This
pays for both floors, also used for division by a positive integer.
Reciprocal and square root enclose the endpoints with integer floor
division or integer square root, increasing the top by one unit.
A final unit also covers the floors in the Cauchy tail. The data
files store the input, step count and sixteen row-major pairs.

### Interpolation on a whole interval

Normalize each slab affinely to $-1\le x\le1$, increasing in $p$.
Slab zero uses only $0\le x\le1$ after interpolation. These are
the slab bounds and upper bounds $M$ for each sampled entry on
$|x|\le R_0$.

| slab | parameter range | nodes | $R_0$ | $M$ |
|---|---|---:|---:|---:|
| 0 | $[-1/8,1/8]$ | 80 | 5 | $3^{22}$ |
| 1–4 | successive endpoints $1/8,1/4,1/2,3/4,1$ | 52 | 3 | $3^{37}$ |
| $4+j$, $1\le j\le26$ | $t\in[l,2l],\ l=2^{-j}$ | 48 | $11/4$ | $20\cdot 3^9\cdot2^{\lceil j/2\rceil}$ |

For the first two rows take absolute and imaginary-part bounds
$(P,I)=(5/8,5/8),(5/4,3/8)$ on $\epsilon$, respectively. The real
part under the square root is at least $1-2I^2>0$. The generator
norm integral is at most
$(\pi/2)(1+2P+10P^2)/\sqrt{1-2I^2}$, less than 22 and 37,
respectively (use $\pi<22/7$). For the last row
$\Re t\ge l/8$, $|1-t|\le1$, $|\sqrt t|<2$. With
$\delta=\sqrt{l/8}$ the integral is bounded by
$$
 \int_0^{\pi/2}\left((\delta^2+m_0^2)^{-1/2}+2m_0+9m_0^3\right)d\phi
 \le \log(3/\delta)+1+2+6.
$$
Indeed in the first term integrate in $m_0$, first with weight one
(giving $\operatorname{arsinh}(1/\delta)$), then bound the excess by
$\int_0^1((1-y^2)^{-1/2}-1)dy/y=\log2$. These estimates give the
table by the exponential bound. Analyticity follows from uniform
convergence of iterated integrals on slightly smaller disks, with
strict denominator bounds even on the stated closed disks.

Let $\omega$ be the monic node polynomial of degree $N$ and let $v$
run through the squared positive nodes. The program checks distinct
paired nodes strictly inside the interval and forms the Lagrange
basis by synthetic division. By residues the error of exact
interpolation of an entry $G$ is
$$
 \omega(x)\frac1{2\pi i}\int_{|z|=R_0}
       \frac{G(z)}{\omega(z)(z-x)}\,dz .
$$
The formula extends through the nodes by continuity. Put
$C=MR_0/\prod_v(R_0^2-v)$. On the real interval we bound $|\omega|$
by $B$ using 512 equal cells for $x^2\in[0,1]$, maximizing each
factor's absolute value at cell endpoints before multiplying. The
classical Markov polynomial inequality on $[-1,1]$, iterated, bounds
$|\omega^{(r)}|$ by $N^{2r}B$. Differentiating the integral therefore
gives additional uniform errors in derivatives $0\le j\le3$ of
$$
 CB\sum_{r=0}^j {j\choose r}
   N^{2r}\frac{(j-r)!}{(R_0-1)^{j-r+1}}.
$$
On slab zero we instead bound the error on $|x|=3/2=s$ by
$C\prod_v(s^2+v)/(R_0-s)$. Divide this bound by $s^j$ to enclose
each power coefficient. This permits division by known powers at zero.
All sample uncertainty propagates separately through the Lagrange sum.

### Polynomial interval arithmetic

[models.py](models.py) uses integer endpoints in units $2^{-320}$
with outward division and multiplication, and exact fractions for
constants. The class P represents a power series plus a function
bounded separately in derivatives $0,\ldots,k$. The initial $k$ is 3.
The last slot at cutoff $d$ can aggregate higher powers. Precisely,
the coefficients below $d$ are individually enclosed. The slot at
$d$ encloses the true degree-$d$ coefficient plus a symmetric interval
of radius
$$
 \sum_{j>d}|a_j|\,(j)_k/(d)_k,\qquad
 (j)_k=j(j-1)\cdots(j-k+1).
$$
Absent slots are zero. Thus ordinary interval Horner evaluation works
on $[-1,1]$, also after up to $k$ differentiations. The slab-zero
Cauchy bound at degree 80 is multiplied by four to absorb all higher
terms since successive weighted bounds have ratio below $3/4$.

For clarity, tail aggregation remains valid through convolution.
Moving an omitted term from $j$ to $d$ with this weight before
multiplying by a monomial of degree $i$ is conservative since
$(j+i)_k/(d+i)_k\le(j)_k/(d)_k$. Apply this argument twice for
products of two tails. The output cutoff never exceeds either input
cutoff, and reducing $k$ only decreases the required weight. If a
coefficient interval already includes a symmetric uncertainty, the
interval sum or product with another coefficient encloses all
choices of that uncertainty. For a product of two uncertain slots
which is folded again one needs the absolute sum bound, supplied
by the product of their maximum absolute values. In particular the
coefficient at the sum of the two cutoffs has no other contributing
pair. Differentiation changes $(d,k)$ to $(d-1,k-1)$ with the same
weight identity. Division by $x^r$ after removing proved zero terms
uses the extra factor $(d)_k/(d-r)_k$ on the last slot. The separate
uniform errors obey the ordinary Leibniz bounds, using the absolute
coefficient sums for derivative norms. Slab zero has no such separate
errors.

## The unbounded tail

We prove an analytic representation at the singular end of the last
chart. The two independent variables in the representation are important
because even the first corrections need not be analytic in $t$ alone.
All bounds in this section concern $\widehat F=\sqrt t F$ in the
lower coordinates $Y/\epsilon$.

### Resolving the collision

Set $\gamma=1/32$, $\alpha=\gamma w$, $t=\alpha(1-\alpha)$, $k_0=\sqrt{1-t}$.
For $0<w\le2^{-20}$ we will obtain
$$
  \widehat F=\mathcal F(w,w\log(1/w)),
  \qquad |\mathcal F_{ij}(w,r)|\le10^8
   \quad (|w|\le1/16,\ |r|\le1),
$$
where $\mathcal F$ is holomorphic in the bidisk. All square roots of
near-unit functions have their branches close to one.

Write $m_0=\cos\phi$, $v=(m_0+\sqrt{m_0^2+\alpha})^2$ and use
$$
 X=v/\gamma,\qquad Y=\alpha/v,\qquad XY=w,\qquad
 M_2=m_0^2=\gamma X(1-Y)^2/4.
$$
Here $X,Y$ are scalar variables local to this argument. The inner
segment goes from $(1,w)$ to $(w,1)$, i.e. from
$m_0=m_*(1-w)$ to zero, with $m_*=\sqrt\gamma/2$. Indeed
$t+m_0^2+m_0^4=(m_0^2+\alpha)(1-\alpha+m_0^2)$ and
$d\log v/dm_0=2/\sqrt{m_0^2+\alpha}$. With $B,C$ the upper and
lower components of a column, set
$$
 P_0=(B+C/k_0)/2,\quad Q_0=(B-C/k_0)/2,\quad
 Z=\sqrt v\begin{pmatrix}P_0\\Q_0/X\end{pmatrix},\quad A=\sqrt{1-\alpha+\alpha M_2-M_2^2}.
$$
In the $\log v$ derivative, the generator on $(B,C)$ is the negative
of the numerator of the transfer equation divided by $2A$.
Thus the generator $J$ on $Z$ is
$$
 \begin{pmatrix}E I&0\\0&-E I\end{pmatrix}
 +\frac{M_2}{A}\operatorname{diag}(L_0,L_0)
 +\frac{M_2^2}{4 k_0 A}
  \begin{pmatrix}-D_0&-X D_0\\X^{-1}D_0&D_0\end{pmatrix},
 \qquad E=(1-k_0/A)/2 .
$$
In particular the negative power is canceled, since $M_2^2$ contains
$X^2$. The transformation divides the second mode by $X$ to remove
the integer difference of the two limiting exponents.

Use the Banach algebra of matrices of power series in $X,Y$ with
norm equal to the sum of the maximum row-sum norms of all coefficient
matrices. It is complete by absolute summability, and submultiplicative
by convolution. The norm of $J$ is below $.07$ and its constant term
vanishes. In detail $\|M_2\|,\|\alpha\|\le\gamma$,
$\|1-A^2\|\le\gamma+2\gamma^2$ and $\|t\|\le\gamma+\gamma^2$.
The binomial series gives $\|1/A\|,\|1/k_0\|<1.018$,
$\|1/A-1\|<.018$, $\|k_0-1\|<.017$. Use the sums of absolute
coefficients of $(1-z)^{-1/2}$ and $1-\sqrt{1-z}$ at the indicated
bounds. Consequently $\|E\|<.018$ and
$$
 \|J\|<.018+1.018\gamma+9(1.018)^2\gamma^2<.07 .
$$
For the last term we summed four blocks separately, using that
a monomial shift preserving nonnegative powers does not raise the norm.

### An analytic change of frame

Write $\mathcal D=X\partial_X-Y\partial_Y$ and let $\Pi$ retain only
equal powers of $X$ and $Y$. On the other terms $\mathcal D^{-1}$
divides by a nonzero integer and has norm at most one. Seek $G=I+V_0$
with $\Pi V_0=0$ and $\|V_0\|\le1/8$. Set
$$
 J_*(w)=\Pi(JG),\quad
 V_0=\mathcal D^{-1}(1-\Pi)(JG-V_0J_*).
$$
The right side of the second equation has norm at most
$.07(9/8)^2<1/8$ and Lipschitz constant at most
$.07(1+9/8+1/8)<1$. Thus the contraction theorem gives $G$, with
$\|G^{-1}\|\le8/7$ by the geometric series. Since $\Pi(V_0 J_*)=0$,
$\mathcal D G=JG-GJ_*$. These identities along the open inner
segment follow by power-series differentiation, and the frames
extend continuously to the endpoints by absolute convergence.
Also $J_*(0)=0$ and $\|J_*(w)/w\|\le .07(9/8)$ on the unit disk.

In that frame the generator is constant along the segment.
The inner transfer for $Z$ therefore equals
$$
 G(w,1)\exp\big(-r J_*(w)/w\big)G(1,w)^{-1},
 \qquad r=w\log(1/w).
$$
The displayed expression is analytic for independent $w,r$ in the
claimed bidisk. Substitution of a 1 in one slot of $G$ is justified
by absolute summability in the other. At the start the change to $Z$
has norm below one. At the end, to reconstruct the scaled variables,
apply
$$
 (Z_1,Z_2)\longmapsto\sqrt{1-\alpha}
       (Z_1+wZ_2,\ k_0(Z_1-wZ_2)).
$$
This analytic map has norm less than two there.

For completeness the outer transfer up to $m_*(1-w)$ is analytic and
has norm below $3^{14}$ for $|w|\le1/16$. First integrate down to
$m_*$ on the fixed real arc. Here $|t|<.002$ and
$|t+m_0^2+m_0^4|^{1/2}>m_0/1.2$, using $m_*^2=1/128$.
The norm integral is at most
$$
 1.2\left(1.002\log(2/m_*)+2+6\right)<13.5
$$
by the secant integral and $\log(2/m_*)<3.2$ (the exponential
series through degree 6 at 3.2 already exceeds $2/m_*$).
Then take the complex line segment to $m_*(1-w)$, of length below
$.006$. On it $.082<|m_0|<.1$ and $|\Im m_0|<.006$.
The radicands $1-m_0^2$, $t+m_0^2+m_0^4$ have positive real parts
and the product of the square root moduli exceeds $.06$, by
$|m_0|^2-|t|-|m_0|^4>.0046$. The numerator norm is below 1.03.
Thus the added norm integral is below $.11$. The integrands in
both pieces are analytic in $w$ after affine parametrization of the
second, giving analytic dependence by iterated integrals. Multiplying
the bounds gives
$3^{14}(9/8)\cdot3\cdot(8/7)\cdot2<10^8$,
as asserted.

### Certified coefficients and derivatives

Here are the details used by [tail.py](tail.py). Write
$\ell=\log(1/w)$, $\tau=w\ell$, $w_0=2^{-20}$. By the bidisk bound
each entry is
$$
 \sum_{k\ge0}\sum_{j=0}^k C_{kj}w^k\ell^j,\qquad
 |C_{kj}|\le 10^8 16^{k-j}.
$$
This is Cauchy's estimate in both variables.
At $w=2^{-n}$, $45\le n\le54$, truncate after total degree three.
The tail is bounded by $10^8\rho^4/(1-\rho)$ for
$\rho=w(16+.7n)$ by the binomial theorem. Use the ten independently
integrated samples in the same chart, widened by this error. The
matrix with columns $w^k n^j$ for $0\le j\le k\le3$ is inverted by
rational elimination with nonzero pivots checked. Multiplication by
this inverse and division by $(\log2)^j$ give interval coefficients
even if the residuals at different points have unrelated signs.
The bounds for $\log2$ sum
$2\sum_{j=0}^{109}3^{-(2j+1)}/(2j+1)$ with omitted tail below
$3\cdot 3^{-221}$ by the geometric series.

Let a dot be $w\,d/dw$. For $d=0,1,2$ enclose
$(w\,d/dw)^d(\widehat F-C_{00})/\tau$ entrywise, taking the dots
**before** dividing. For degree one this yields
$C_{11}+(C_{10}-d C_{11})/\ell$, evaluated on 32 equal cells for
$1/\ell\in[0,1/13]$. For each degree $k\ge2$ monomial the absolute
multiplier on its coefficient is at most
$$
 (2k)^d w_0^{k-1}14^j/13 .
$$
Indeed on polynomials in $\ell$ the derivative acts as
$k-\partial_\ell$ after removing $w^k$. For $\ell\ge13$ taking
absolute values costs at most $(2k)^d$ times $\ell^j$.
The function $w^{k-1}\ell^j$ is increasing since $j\le k$,
and $13<20\log2<14$. For degrees at least four the total is bounded by
$2\cdot 10^8\,8^d 30^4 w_0^3/13$, since the ratio of successive
degree majorants is at most $(5/4)^2 30w_0<1/2$.
These convergent bounds justify termwise differentiation.

Multiplying the zeroth enclosure by $\tau\in[0,14w_0]$ and adding
$C_{00}$ gives values. Ordinary product rules give the scaled
blocks and their two dot derivatives, keeping each derivative divided
by $\tau$. For the tail only, use dot as the derivative in the
factor identities and **divide** $L,T$ by $f=t$, a common positive
rescaling. This changes neither signs nor zeros, since
$[gX,gY]=g^2[X,Y]$. Thus
$$
 \eta=\dot f/f=1-\alpha/(1-\alpha),\qquad
 L=\dot c-2\eta c,\quad T=2(\dot b-\eta b).
$$
The cancellations in $W$ are evaluated using
$$
 W/2=(L-bT)(b\dot c-2c\dot b)+LT f^2.
$$
This directly gives $W/\tau$ and, differentiating first,
$\dot W/\tau$, since $f/\tau=(1-\alpha)/(32\ell)$.
Use $DH=[R,W]$, which follows from the product identity above.
The code verifies $D<0$ before using the quotient (the inverse
requires a strict sign), and bounds $H/\tau$ from the bracket divided
by $\tau$. In the order $c,P(1),P(-1),m,n,j_+,j_-,k,D,R,W,H$
the signs are `+++--+-+----`, where $j_\pm$ denotes the factor after
removing $m$ from each slope test. Here $H$ uses the decreasing
coordinate with respect to height. The last finite slab ends at
$t=2^{-26}<\gamma w_0(1-\gamma w_0)$, so these bounds overlap it.

### An independent check on the shape of the tail

The leading terms can also be computed exactly. We include this
calculation to explain why the eventual indices are both large and
positive. The sign certificate uses the error estimates above.

At $w=0$ the outer equation up to any $m_0>0$ has $t=0$. Introduce
$s$ by $\cos s=m_0^2$, $0\le s<\pi/2$, and set $q=m_0B$. Then
$ds/d\phi=2m_0/\sqrt{1+m_0^2}$. Writing $\nabla=d/ds+L_0$ gives
$$
 \nabla B=C/(2m_0^2),\qquad
 \nabla C=(I+m_0^4D_0)B/(2m_0^2),\qquad
 \nabla^2 q=(D_0-I)q/4.
$$
For the last equality use $d^2m_0/ds^2=-(1+m_0^4)/(4m_0^3)$.
Thus $q''+2L_0q'=\operatorname{diag}(3,0)q$ with $q(0)=B(0)$,
$q'(0)=C(0)/2-L_0B(0)$. For position and velocity data $x,y,p,r$
the solution is
$$
 \begin{pmatrix}(4-3\cos s)x+p\sin s+2r(1-\cos s)\\
 y+6(\sin s-s)x-2p(1-\cos s)+r(4\sin s-3s)\end{pmatrix}
$$
by direct substitution.

Every term of $J$ has positive $X$ degree, so the same holds for
$G-I$ by iteration from zero. At $w=0$ the solution for $Z$ along
$(X,0)$ has a finite limit at $X=0$ given by the frame formula with
$J_*(0)=0$ and $G(0,0)=I$. Its upper component tends to $2q(\pi/2)$
since $\sqrt v=2m_0$ there and $\sqrt v Q_0=XZ_2$. This is also the
upper component in the bidisk formula at $(w,r)=(0,0)$, as
$G(0,1)=I$. Hence $C_{00}$ has two identical row pairs
$$
 \begin{pmatrix}4&2&1&2\\4-3\pi&-2&-2&4-3\pi/2\end{pmatrix}.
$$
The coefficient of $w$ in $J_*$ is the $XY$ coefficient of $J$,
since $J(G-I)$ has $X$ degree at least two. In the top row of
blocks this is $(-\gamma L_0/2,0)$, since $k_0$ and $A$ have the
same $XY$ term. Differentiating the frame exponential at the origin
therefore gives
$C_{11}=(\gamma/2)\operatorname{diag}(L_0,L_0)C_{00}$.
Since $\gamma w\log(1/w)=t\log(1/t)+O(t)$, substitution into
the C block of the scaled product gives
$$
 \begin{pmatrix}0&-8\\8&6\pi\end{pmatrix}
 +\tfrac12 t\log(1/t)\begin{pmatrix}-16&-6\pi\\6\pi&-16\end{pmatrix}
 +O(t).
$$
Its determinant is $64+O(t)$ and its half trace is
$3\pi-8t\log(1/t)+O(t)$. With $d_*=\sqrt{9\pi^2-64}$,
$$
 \lambda_\pm=\frac{3\pi\pm d_*}{t}
  -8\left(1\pm\frac{3\pi}{d_*}\right)\log(1/t)+O(1).
$$

## Isolation and interpretation

[isolate.py](isolate.py) applies interval Horner evaluation to each
factor, after removing the indicated powers on slab zero. A cell
whose range excludes zero is finished. If the derivative excludes
zero and both endpoint signs are strict, there is exactly one
simple root for opposite signs and none for equal signs. Otherwise
bisect and repeat. The program would fail at its depth guard on
an unresolved cell. Each root bracket is narrowed only by replacing
an endpoint by another with the same strict sign. For every bracket
[verify.py](verify.py) checks with exact rational cubes that the
height lies strictly between $n/10^8$ and $(n+1)/10^8$ for the
integer $n$ printed, since $h^3=2\epsilon^2$ or $2/t$. The resulting
intervals are pairwise disjoint. The program checks strict endpoint
signs on each slab and agreement between consecutive slabs, reversing
the sign of $H$ in the decreasing chart. All root orders are one
for the individual factors. The identities at the beginning give
every coincidence and show that each original vanishing test also
has order one. The [output](verification.log) is transcribed in
[the theorem table](README.md).

Where $c>0$ the indices are ordered $\sigma=\lambda_-$ and
$\tau=\lambda_+$ (here $\tau$ again denotes the upper index).
Their types follow by comparing $(b\pm\sqrt c)/f$ to $\pm1$.
At a parabolic event, knowing that a root equals the specified
boundary and that the other strictly avoids it identifies the label.
For $D=0$ the same reasoning uses $L\pm T\sqrt c$ to identify a
stationary index. The sign of the derivative in the local coordinate
is the sign of $\pm(L\pm T\sqrt c)$. In the slope rows, the sign
of $g+mr$ or $u-b$ at C selects the index in the plus block. The
other block gives the other index since the evaluated arguments sum
to $2b$. The check uses interval bounds on the narrowed brackets.
Between events all types and derivative signs persist by continuity.
At each simple discriminant zero the square root opens on just one
side. The common index is in $(-1/5,0)$ at the first and $(87,88)$
at the second. Thus after the nonreal interval the two indices are
both above one forever.

### Rotation geometry without a speed quotient

Where both indices are simple elliptic write $u=\arccos\sigma/(2\pi)$
and $w=\arccos\tau/(2\pi)$. Use $x=\epsilon$, $f=1$, and
$V_*=(1-\sigma^2)(1-\tau^2)>0$. Then
$$
 A_+=16\pi^2 z^2 V_* (w')^2,\quad
 A_-=16\pi^2 z^2 V_* (u')^2,\quad
 D=-16\pi^2 z^2\sqrt{V_*}\,u'w',\qquad z=\sqrt c.
$$
Substituting into $DH=z(A_+'A_--A_+A_-')$ and canceling on the
open set of nonstationary points gives
$$
 H=-32\pi^2 z^3 V_*^{3/2}(u'w''-w'u'').
$$
This extends across the isolated folds by continuity. It gives the
same curvature sign test in height since the determinant scales by
the cube of a positive derivative. In particular the only fold on
any simple elliptic arc is the nondegenerate maximum of $w$ at event
1. At that event $u'>0$ and the determinant is nonzero. The sole
inflection of the two-rotation curve is event 3. It is simple
because $H$ has a simple zero there and $u'>0$. The graph of $w$
against $u$ has negative second derivative before event 3 and
positive after it up to event 4. On the second two-rotation arc
the determinant is negative and $u'<0$, so the graph has positive
second derivative throughout. These signs use $H$ initially positive,
its two simple zeros at events 3 and 8, and
$d^2w/du^2=(u'w''-w'u'')/(u')^3$. On either pair of elliptic
branches $R>0$ and $W=0$ would mean equal absolute speeds. No
such speed equality occurs there. For every other zero of $K_s$
either one or both rotations are absent, as detailed in the table.
There is no second rotation graph at a single elliptic index.

At the four simple parabolic events the arriving or departing
angle tends to 0 at $+1$ and $1/2$ at $-1$. The distance to the
endpoint angle is a positive constant times the square root of
the height distance to leading order, by simplicity and the cosine
expansion. In that square-root coordinate each incident two-rotation
curve is regular with nonzero curvature there, since the other
angle has nonzero height derivative and hence nonzero quadratic
term and zero linear term. At event 19 use $s=\sqrt{\epsilon_{19}-\epsilon}$.
Here $z$ is a positive constant times $s$ times a nonvanishing
analytic function of $s^2$ with value one at zero. The two rotations
have opposite nonzero linear terms in $s$, giving limiting graph
slope $-1$. The determinant in $s$ is $(-2s)^3$ times that in
$\epsilon$ and has nonzero limit by the displayed identity and
$H\ne0$. Thus there is no further inflection at the collision.
The zero-height limit, outside the requested open axis, has the
regular small-angle description in the base expansion.

In the P slope row on an elliptic arc (event 2), the plus block
belongs to $\sigma$. The $+2\epsilon$ equality cancels the
first-order P1 crossing velocity in [base §8](base/proof.md).
It does not decide higher-order velocity terms. The P3 velocity
would need the negative slope, which does not vanish as a test
there. The other slope events have no elliptic index.

### Consequence for all denominators

All simple elliptic pairs lie in $(0,h_{19}]$, so the finite upper
bound hypothesis of [base §9](base/proof.md) now suffices on the
entire axis. Take $J=(0,h_{19}]$. On deleting $E$ the two arcs for
$\sigma$ give $4+1$ pieces, those for $\tau$ give $6+3$. Put
$u_*=w_*$ for the common one-sided limit at $h_{19}$. The four
variations in that order are
$$
 \tfrac12,\qquad \tfrac12-u_*,\qquad 2w(h_1),\qquad w_*.
$$
This uses $u,w\to0$ at zero, the four parabolic endpoints, and
the single fold. Deleting individual interior points preserves
the sum by continuity. Thus in base (17) use $m_J=14$ and
$A_J=1+2w(h_1)$. The exclusion concerning the companion is
precisely the one in the base count.

### Scope of the verification

The analytic arguments and the integer interval computations together
prove the result. [Factors.lean](Factors.lean) checks the shared slope
identity, the even and odd parts of $A_\pm$, the bracket factorization,
the expression for the numerator, common scaling, tail cancellation
and speed determinant identity by polynomial arithmetic. Its seven
lemmas use only standard Lean axioms as listed in [lean.log](lean.log).
The flow, analytic estimates, interval implementation and complete
theorem are outside this Lean supplement.

[crosscheck.py](crosscheck.py) supplies additional consistency checks
which the isolation proof does not assume. At every sample, the
symplectic form pulls back to itself times $f$. Adjacent parameter
intervals give overlapping entries and, in each common chart,
overlapping derivatives through order three at their join. At the
eight earlier [band nodes](base/base/base/samples.txt) it checks all
entries and height derivatives after undoing the factor
$\kappa=\sqrt{h/2}$ in the lower pair. Here the normalized abscissa is
$16\epsilon-3$ with height derivative $24\kappa$.
Finally the exact leading coefficients above overlap the ten-sample
bounds, using the Machin formula and alternating series as in the
[earlier checker](base/base/base/enclose.py).
