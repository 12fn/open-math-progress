# Exhaustion of the four-reaction bistable bimolecular networks

## Statement

Use the conventions of Murad Banaji, Balázs Boros and Josef Hofbauer
(BBH), [arXiv:2406.13451v1](https://arxiv.org/pdf/2406.13451), §§2.1–2.2.
There are two species $X,Y$. An arrow $s\to t$ joins distinct members of
$\{0,X,Y,2X,X+Y,2Y\}$. We identify complexes with their two counts.
A network is a set of four such arrows whose differences $t-s$ span the
plane. For each arrow independently choose $k_{st}>0$. The field is

\[
 F(x,y)=\sum_{s\to t} k_{st}\,x^{s_1}y^{s_2}(t-s).
\]

Stability and attraction are relative to the closed nonnegative quadrant.
This quadrant is forward invariant while solutions exist, since at a zero
coordinate every surviving term in its derivative is nonnegative.
Dynamic equivalence means equality of the families of fields up to
renaming species. Multiplying a reaction vector by a positive scalar
with the same source can be absorbed in its rate.

**Theorem.** A network as above admits two distinct asymptotically stable
equilibria for the same rates if and only if, up to interchanging species
and replacing arrows by positive multiples at the same source, it is
one of the following. Each row chooses one arrow from the last column.
Every asymptotically stable pair consists of the origin and an interior point.

|BBH Table 1|First|Second|Third|Last, alternatives|
|---|---|---|---|---|
|Group 2|$X\to0$|$Y\to2X$|$X+Y\to2Y$|$2Y\to0,\ 2Y\to X$|
|Group 2|$2X\to0$|$Y\to2X$|$X+Y\to2Y$|$2Y\to0,\ 2Y\to X,\ 2Y\to2X$|
|Group 3|$X\to0$|$Y\to2X$|$2X\to2Y$|$2Y\to0,\ 2Y\to X,\ X+Y\to0,\ X+Y\to X,\ X+Y\to Y$|

These are the orange bullets of BBH, p. 12. BBH already give the examples,
the split according to stability of the linearization at zero, and the
positive-pair exclusion (Remark 26(d) and the discussion before Lemma 27).
The last Group 3 entry includes [Wilhelm's example](https://doi.org/10.1186/1752-0509-3-90)
via $2X\to X+Y$. The result here is **exhaustion**, including boundary
and degenerate cases. We give a direct proof of the positive-pair exclusion
too, so no bifurcation enumeration or genericity hypothesis is needed.

Two elementary obstructions will be used throughout. An asymptotically
stable equilibrium is isolated in the quadrant. An interior equilibrium
with negative Jacobian determinant is a hyperbolic saddle and cannot be
asymptotically stable. We use the standard linearization theorem for a
hyperbolic equilibrium, including the sink criterion of negative trace
and positive determinant. In particular, the necessary determinant
inequality at an interior attractor is **weak**.

## 1. Two interior attractors are impossible

First combine contributions at the same monomial. With at most three
distinct sources, if the coefficient vectors have span smaller than two
there is a nonzero conserved linear functional, precluding attraction.
Otherwise their matrix has kernel of dimension at most one. At a positive
equilibrium the monomial values form a strictly positive vector in this
kernel, so their ratios are fixed. Taking logarithms gives affine equations
in $(\log x,\log y)$, with either at most one solution or no isolated
solution.

Suppose there are four sources. Introduce a third coordinate $Z$ and
pad **each** complex to total two with $Z$. Use three-component reaction
differences, of sum zero. On setting $z=1$, the first two components of
this homogeneous field are the original field. We can permute the three
species and normalize the new third coordinate to one. Indeed, this is a
smooth invertible change of the positive input coordinates (ratios of
coordinates, with inverse from the inverse permutation). On outputs,
taking the new first two components on the sum-zero plane is an invertible
linear map, and homogeneity contributes a positive factor. Thus zeros
and isolation correspond, and at zeros the signs of the Jacobian
determinants are preserved up to one common sign, since the input
diffeomorphism has constant orientation. This use of a third coordinate
only compares determinants and zeros.

We repeatedly use an eliminant. In positive coordinates $(r,s)$ suppose,
after a positive rescaling, the field is
$U(r)+sV(r)$. Put $P(r)=\det(U(r),V(r))$. At a zero with $V=0$ there
is a whole line of zeros. Otherwise $s$ is unique given $r$, and if
$P$ vanishes identically the zero lies on a local curve of positive
zeros, by solving one nonzero component for $s$. At a zero,

\[
 \det(U'+sV',V)=P'(r).
\]

Consequently two isolated interior attractors would give distinct positive
roots whose derivatives do not have strictly opposite signs. For a
nonzero polynomial of degree at most two this is impossible.

There are three shapes. Call $X^2,Y^2,Z^2$ squares and $XY,XZ,YZ$ mixed
monomials.

* If two squares and their mixed monomial occur, name them $X^2,XY,Y^2$.
  Divide by $x^2$, take $r=y/x$ and $s=1/x$ for a fourth term $XZ$ or
  $YZ$, or $s=1/x^2$ for $Z^2$. Then $U$ is quadratic and $V$ is a
  constant vector times $1$ or $r$. After removing that positive factor
  from $P$ we have degree at most two, with derivative signs unchanged
  at roots.
* With just one square we have, after renaming, $Z^2,XZ,YZ,XY$.
  Use $r=x,s=y$. Both $U,V$ are affine.
* Otherwise there must be two squares and the two mixed terms joining
  them to the remaining species. Write these as $X^2,Y^2,XZ,YZ$.
  Divide by $x$ and use $r=y/x,s=x$. The two columns are
  \[
  U=(a,c)+r(b,d),\qquad V=(-p,g)+r^2(f,-q).
  \]
  Here $p,q>0,\ 0\le g\le p,\ 0\le f\le q,\ b,c\ge0$ by bimolecularity.
  The eliminant is $A-Br+Cr^2-Dr^3$, with
  \[
  A=ag+cp,\quad B=-bg-dp,\quad C=-aq-cf,\quad D=bq+df .
  \]

In the last case, if a cubic has two distinct positive roots whose
derivatives do not have strictly opposite signs, its third root is
positive, counting multiplicities. Indeed, for two simple roots the third
must lie between them, and a repeated root already accounts for the third.
Factoring with roots $u,v,w>0$ gives $A,B,C,D$ all strictly of one sign
and $BC>AD$, since
$(uv+uw+vw)(u+v+w)>uvw$.

These conditions contradict the arrows. If $A,C$ are both nonzero of the
same sign, $a<0$ (otherwise $A\ge0,C\le0$), and $c>0$ (otherwise
$A\le0,C>0$). Since there is only one arrow from $XZ$, the loss of one
$X$ with positive production of $Y$ gives $c\ge -a$. Thus $A\ge0$.
Likewise $B,D$ of the same strict sign imply $d<0$ and $b\ge-d>0$.
Writing $\alpha=-a,\ \delta=-d$ yields
\[
 A\ge\alpha(p-g),\qquad B\le\delta(p-g),\qquad
 C\le\alpha(q-f),\qquad D\ge\delta(q-f).
\]
All four coefficients must be positive, so $BC\le AD$. This finishes the
interior proof, including singular equilibria.

## 2. A nonzero axis point cannot belong to a stable pair

Let $(u,0)$, $u>0$, be an asymptotically stable equilibrium. Every
production term for $Y$ from a source lacking $Y$ must be absent, since
at this point all such terms are nonnegative and would be strictly
positive if present. Hence the axis is invariant. Write
\[
 \dot x|_{y=0}=h(x)=h_0+h_1x-h_2x^2,\qquad h_0,h_2\ge0,\qquad
 \dot y=y(\alpha+\beta x-\gamma y),\quad\gamma\ge0.
\]
Isolation along the axis excludes $h\equiv0$. From $h(u)=0$,
$h(x)=(u-x)(h_0/u+h_2 x)$, so $h$ has strictly the sign of $u-x$
for $x>0$. This excludes another positive root there and excludes a
stable origin even if $h_0=0$. At least two arrows are active on the
axis, one with positive and one with negative change in $X$.

If both axes have such a point, both are invariant, so there is no arrow
from zero. The two pairs of active arrows exhaust all four. The equations
then decouple and each axis has positive growth of its coordinate just
above zero. Neither nonzero axis point attracts from the interior.

For coexistence with an interior attractor $(p,q)$ we need
$\alpha+\beta u\le0$, since otherwise $y$ increases near the axis
equilibrium for $y>0$. Also $\alpha+\beta p=\gamma q\ge0$. If
$\beta=0$ then $\alpha=\gamma=0$ and $y$ is conserved. If $\alpha=0$
and $\beta\ne0$ the two inequalities contradict one another. Thus we
need an arrow each from $Y$ and $X+Y$, in addition to the two active
axis arrows. This forces $\gamma=0$, and $\dot x=h(x)+y\,\ell(x)$
with $\ell$ affine. We have $\beta(p-u)\ge0$. Equality implies
$p=u$, $\ell(p)=0$ and a line of equilibria. Otherwise $\ell(p)=-h(p)/q$
has the sign of $p-u$, hence that of $\beta$. The determinant at $(p,q)$
is $-\beta q\,\ell(p)<0$. This includes either sign of $\beta$ and
makes no strict assumption on invasion at the axis.

## 3. Origin and interior. Reduction to a slope

There is no arrow from zero. Write the field as $L(x,y)^t+Q(x,y)$,
where $Q$ is homogeneous quadratic and
\[
 L=\begin{pmatrix}-a&b\\ c&-d\end{pmatrix},\qquad b,c\ge0 .
\]
Origin attraction requires $a,d\ge0$ and $ad\ge bc$. For instance,
if $a<0$, the first derivative is bounded below by
$x(-a-K(x+y))$ for some $K\ge0$ because the pure $y^2$ term is
nonnegative. This prevents convergence of nearby interior trajectories.
The same reasoning applies to $d$. If $ad<bc$, choose $k>0$ with
$kc>a$ and $kd<b$. The derivative of $x+ky$ is then strictly positive
in a sufficiently small punctured quadrant. In these arguments interior
trajectories stay positive at finite times by the same coordinate
lower bounds on compact sets.

At an isolated positive equilibrium $z_*=(x_*,y_*)$, $Lz_*\ne0$,
since otherwise the entire ray is equilibria. The components of $Q$
sum to a nonpositive number everywhere in the quadrant, because a
quadratic source has total two. Hence the components of $Lz_*$ sum
to a nonnegative number. After relabelling, its first component is
strictly positive. Thus $b>0$ and
\[
 r_* = y_*/x_* > r_0=a/b .
\]

### 3.1. Singular linearization, $ad=bc$

Set $m=d/b\ge0$, so $c=ma$. In $x>0$ let $r=y/x$ and put
\[
 H(r)=m Q_1(1,r)+Q_2(1,r)=A+Br+Cr^2,\qquad W=mx+y.
\]
The equations imply
\[
 \dot x=x b(r-r_0)+x^2 Q_1(1,r),\quad
 \dot W=x^2 H(r),\quad
 \dot r=-b(m+r)(r-r_0)+x[Q_2(1,r)-rQ_1(1,r)] .
\]
In particular $H(r_*)=0$. At the equilibrium the determinant of the
derivatives of $(\dot x,\dot W)$ with respect to $(x,r)$ is
$-b(r_*-r_0)x_*^2 H'(r_*)$. Both changes preserve orientation, so
$H'(r_*)\le0$. Equality would make $H$ of one weak sign everywhere,
including the identically zero possibility. Then $W$ is monotone in
one fixed direction, impossible for attraction from both sides of
$W=W(z_*)$ in the interior. Hence $H'(r_*)<0$.

**Wedge test.** Take $r_0<R<r_*$. At $r=R$ the first term in
$\dot r$ is strictly negative, even for $m=r_0=0$. Hence $\dot r<0$
on this ray for $0<x<\epsilon$ with $\epsilon$ sufficiently small.
By Lyapunov stability and attraction, we can start an interior trajectory
so close to zero, with $0<r(0)<R$, that it stays in $x<\epsilon$ and
converges to zero. Positivity and the strict derivative sign at a would-be
first hit of $R$ ensure $0<r(t)<R$ throughout. Since $W$ starts positive
and tends to zero, $\dot W$ must be negative somewhere. Thus there is
a slope $t$ with $0<t<r_*$ and $H(t)<0$. This includes nilpotent $L$.

Now $H$ is positive just to the left of $r_*$. It has a second root in
$(t,r_*)$. Factoring at the two positive roots, with negative derivative
at the larger one, gives
\[
                         A<0,\qquad B>0,\qquad C<0 .
\]
Thus $2X,X+Y,2Y$ must all be sources, and $Y$ is the fourth because
$b>0$. There is one arrow per source. Since $Q_2(1,0)\ge0$, $A<0$
requires $m>0$. The $Y$ arrow therefore gives either $Y\to X$
or $Y\to2X$. The first gives $m=1$, impossible since $B>0$ would
increase the total. With $m=1/2$, the signs mean a loss, gain and loss,
respectively, in the weight $x+2y$. Only $X+Y\to2Y$ gives the gain.
From $2X$ the loss goes to $0$ or $X$ (same ray), and from $2Y$ it
goes to $0,Y,X,2X$ or $X+Y$ (three rays). These are exactly the
second row of our table.

### 3.2. Invertible linearization, $ad>bc$

Here $a,d>0$, so we need both $X$ and $Y$ as sources. We also need
two distinct quadratic sources. Indeed, with none there is no positive
equilibrium. With just one, $Q=vM$ for a constant vector and a quadratic
monomial. At a positive equilibrium $v=-Lz_*/M(z_*)$, and the Jacobian is
\[
 L\left(I-z_*\nabla M(z_*)^t/M(z_*)\right).
\]
The parenthesis has eigenvalue $-1$ on $z_*$ by homogeneity, and $1$
on the kernel of the differential of $M$. The determinant is negative.

Thus each source has just one arrow. From $Y$ we must go to $X$ or
$2X$ because $b,d>0$. From $X$ we must go to $0,Y$ or $2Y$ since
$a>0$. In the latter two cases $c\ge a$ and $b\ge d$, impossible.
Hence $X\to0$. Also $Y\to X$ would make the total strictly decrease
everywhere inside. We have $Y\to2X$. Denote the rates of $X\to0$
and $Y\to2X$ by $a$ and $\lambda$.

Use the two weights $x+2y$ and $x+y$. In the same variables $x,r=y/x$,
divide their derivatives by $x$ to obtain
\[
 G=-a+xT(r),\qquad K=-a+\lambda r-xS(r).
\]
Here $T=Q_1(1,r)+2Q_2(1,r)$ and $S=-Q_1(1,r)-Q_2(1,r)\ge0$.
At a common zero $T=a/x>0$ and $\lambda r-a=xS$. The determinant
of $(G,K)$ with respect to $(x,r)$ at the zero is
\[
 T\lambda-xTS'+xT'S
     =\lambda T+(\lambda r-a)T'-aS' .                 \tag{1}
\]
It must be **nonpositive** since the weight transformation has determinant
$-1$ and all other transformations preserve determinant sign.

Order the two quadratic arrows by their $Y$ exponents $i<j$. At the
equilibrium call their contributions to $T$ respectively $u,v$, and
their contributions to $S$ respectively $s,t\ge0$. Since
$rT'=iu+jv$ and $rS'=is+jt$, we get
\[
 (j-i)(vs-ut)=r(T'S-TS')<0 ,
\]
where strictness follows from (1) and $\lambda T>0$. Thus $u>0$,
as $u\le0$ would imply $v>0$ and $vs-ut\ge0$. A quadratic-source arrow increasing
$x+2y$ can only be $2X\to 2Y$ (including the ray variant
$2X\to X+Y$) or $X+Y\to2Y$. Both preserve the total, so $s=0$
and consequently $t>0$. The possibilities are

* an increase from $2X$ and a loss from $X+Y$ or $2Y$,
* an increase from $X+Y$ and a loss from $2Y$.

From either loss source the product can be $0,X$ or $Y$, with $2Y\to Y$
on the same ray as $2Y\to0$. This gives exactly the first and third
rows of the table.

## 4. Attainment and equivalence

For completeness we verify all ten directly. At any positive equilibrium
of these examples the trace is negative. In general, writing
$F_1=-a x+b y-px^2+e xy+f y^2$ with $p,f\ge0$, the first diagonal
derivative there is $-p x-(b y+f y^2)/x<0$ because $b>0$. The
second diagonal derivative is nonpositive by the corresponding formula.

Take the last arrow in each row at unit rate. Let $s$ be its loss in
$x+y$ and $h$ its loss in $x+2y$ (per firing).

**Invertible rows.** Take $a=1/2,\ \lambda=a+s$. Set the rate of
the increasing arrow so that its gain in $x+2y$ times its rate is
$a+h$. The gain per firing is two for $2X\to2Y$ and one for
$X+Y\to2Y$. If $i,j$ are the respective $Y$ counts of the increasing
and loss sources, then $(i,j)$ is $(0,1),(0,2)$ or $(1,2)$. We have
\[
 T=(a+h)r^i-hr^j,\qquad S=sr^j .
\]
This gives a zero at $(x,y)=(1,1)$. Expression (1) there is
$a^2+(1+i-j)as-(j-i)sh<0$ since $s,h\ge1$. Thus the interior
equilibrium is a sink. The origin has eigenvalues $-a,-\lambda$.

**Singular row.** Take rate $1/2$ on $2X\to0$, $1+s$ on $Y\to2X$
and $1+h$ on $X+Y\to2Y$. The derivatives of $x+2y$ and $x+y$ are
\[
 -x^2+(1+h)xy-hy^2,\qquad -x^2+(1+s)y-sy^2 .
\]
They vanish at $(1,1)$. Here $2H'(1)=1-h<0$ since $h\ge2$, giving
positive determinant by §3.1. At the origin $V=x+3y$ has derivative
\[
 -(1+s)y-x^2+2(1+h)xy+\eta y^2
\]
where $\eta\le0$ since the last arrow consumes $2Y$. For small $x$
this is at most $-(1+s)y/2-x^2$. Small sublevels of $V$ in the
quadrant are compact and positively invariant. On each such sublevel
outside any smaller positive sublevel the derivative is bounded away
from zero in the negative direction. This proves stability and convergence
to zero. The file `rates.txt` scales all these rates by four.

All the displayed representatives have rank two, already witnessed by
the first two arrows. With one arrow per source, the attainable
coefficient at that monomial is exactly its open ray. These rays and the
set of sources are determined by the family of fields, by uniqueness of
polynomial coefficients. The only linear source in the singular row is
$Y$. In the other rows $Y$ is the unique linear source producing the
other species. This fixes the orientation in all representatives, and
the different rows and alternatives have distinct source or ray data.
They are therefore ten different dynamic equivalence classes. No
assumption about the equivalence test for repeated sources was used.

Together §§1–4 prove the theorem for all positive rates in the necessity
direction and give one rate choice per class for sufficiency. The finite
certificates provide a separate check of case coverage and arithmetic.

## 5. Labelled counts

For a check on the size of the universe, there are
$\binom{30}{4}=27{,}405$ sets before the rank test. A horizontal line
of three complexes and one of two give eight directed horizontal arrows.
The same holds vertically and parallel to $2X$ to $2Y$. The three
remaining undirected segments, from $0$ to $X+Y$, $X$ to $2Y$, and
$Y$ to $2X$, have pairwise distinct directions. Thus exactly
$3\binom{8}{4}=210$ sets have rank one.

In the orientation of the theorem, the first row has three realizations
(two choices for the last arrow on the $2Y\to0$ ray and one on the
$2Y\to X$ ray). The second row has $2\cdot5=10$, and the third row
has $2\cdot6=12$. Each choice of a parallel arrow is compensated by
a positive rescaling of its rate. The uniquely identifiable $Y$ source
in §4 makes species exchange disjoint from this orientation. Thus
$2(3+10+12)=50$ of the $27{,}195$ rank-two sets admit the stable pair.
