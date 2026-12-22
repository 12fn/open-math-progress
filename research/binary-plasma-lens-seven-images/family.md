# How two contours can disappear while seven images remain possible

This is an additional paper theorem using the sharp upper bound in [proof.md](proof.md). It gives a family of counterexamples and explains why moving the source off the symmetry axis helps.

Use unit core, $h=1$, centres $(\pm a,0)$ and equal squared angular scales $w$. Here $a>0$, $j=a^2$, $A=j+1$ (local notation). Suppose $A\ge6$ for the first item and $A\ge7$ for the other two.

* For $`3A\le w<4A`$ there are three smooth critical curves. For $w>4A$ there are five.
* For every $w>4A$, seven regular images are possible on the vertical **source** axis.
* For each fixed $A$ there is an $\epsilon>0$ and a fixed off-axis source with seven regular images for every $`|w-4A|<\epsilon`$. In particular the suggested bound fails throughout a left neighborhood of $4A$. We make no assertion here about a uniform width in $A$.

## Critical curves

Set $u=x^2+y^2+A$, $D=u^2-4jx^2$ and $L=u^2-4j(u-A)$. The quadrant domain is again $u\ge A$, $`0<L\le D\le u^2`$, where $L=(u-2j)^2+4j$. The source map is
```math
F=\left(x\left(1+\frac{2w(u-2j)}D\right),y\left(1+\frac{2wu}D\right)\right).
```
As before, $\det DF=K(u,D)/D^3$, now with
```math
K=D^3+4w(w-1)D^2+[8wu^2-4w^2(u^2+2u+L)]D+16w^2u^3 .
```
Indeed $DF$ is $(1+2wu/D)I$ minus the sum of the two rank-one matrices $2w v_i v_i^T/d_i^2$, $v_i=(x\mp a,y)$, $d_i=1+|v_i|^2$. The trace of the sum is $2w(2u/D-(4u^2-2D)/D^2)$ and its determinant is $16jw^2 y^2/D^2$, giving the formula.

For $w\ge3A$, $`K(u,Au)<0`$. To see this, divide by $uw^2$ and view the result as a quadratic in $1/w$ with positive leading coefficient. Its maximum on $[0,1/(3A)]$ is at an endpoint. As quadratics in $u$, the endpoint values have the following leading coefficients and discriminants respectively:

| $1/w$ | leading coefficient | discriminant |
|---|---|---|
| $0$ | $16-8A$ | $-16A^2(7A^2-36A+28)$ |
| $1/(3A)$ | $(168-71A)/9$ | $-16A^2(59A^2-386A+311)/9$ |

Both rows have both entries negative for $A\ge6$ (expand in $A-6$). Thus the same two simple positive roots in $D$ occur as in the example, separated by $Au$.

On $x=0$ we have
```math
K(u,u^2)=u^2\,g(u)h(u),\quad g=u^2+2w(u-2j),\quad h=u^2-2wu+4Aw.
```
The unique positive zero $e$ of $g$ lies in $(A,2j)$ since $`g(A)=A^2-2w(A-2)<0`$. For $`w<4A`$, $h$ is strictly positive. For $w>4A$ its zeros $`p<q`$ satisfy $`2A<p<4A<q`$ by the signs at $2A,4A$ and infinity.

On $y=0$ we have
```math
K(u,L)=(L+2wu)Q(u),\quad
Q=L^2+2w[(3u-2A-2j)L-4(u-A)(u-2j)^2].
```
The monic quartic $Q$ has signs $+,-,+,-,+$ at $-\infty,A,A+j,4j,+\infty$. At $A$ this follows from the separator, and likewise at $4j$ since $L-Au=(u-A)(u-4j)$. At $A+j$ we are at a lens centre where $DF$ is positive definite. The centred term contributes $wI$ and the other contributes a matrix with least eigenvalue $w(1-4j)/(1+4j)^2>-w$. Thus there are precisely three simple zeros $`a_1<a_2<a_3`$ above $A$, with $`a_2<4j<a_3`$.

Consequently the lower root is in the domain just for $[a_1,a_2]$, by $`L<Au`$ and $K(u,L)\ge0$. Its two reflected circles are as in [proof.md](proof.md). The upper root is at least $L$ precisely up to $a_3$ on $u\ge A$, by the separator and then the sign at $L$. It is at most $u^2$ precisely when $gh\ge0$. If $w>4A$ then $`q<a_3`$: at $q$ we have $D=q^2$ as the upper root, strictly above $L(q)$, so $q$ is before the last horizontal endpoint. Thus for $`w<4A`$ the upper arc runs over $[e,a_3]$ and produces one circle. For $w>4A$ it runs over $[e,p]$ and $[q,a_3]$. The first arc has both endpoints on the vertical axis, producing two circles, one above and one below. The second joins the two axes, producing one circle. Simplicity and smoothness follow exactly as in the example from simple radial roots at the axes and simple cubic roots in the quadrant interiors.

## Four images off the vertical axis

For $w\ge4A$ let $p$ be as above, using $p=4A$ at equality. At $x=0$ the vertical source coordinate is
```math
f_w(y)=y(1+2w/(A+y^2)),\qquad f_w'(y)=h(A+y^2)/(A+y^2)^2.
```
Put $`b_*=f_w(\sqrt{p-A})`$, $b_e=f_w(\sqrt{e-A})$. Then $`0<b_e<b_*`$ by strict increase up to $\sqrt{p-A}$. We claim that for source $(0,b)$, $`b=b_*`$ or sufficiently close to it, there are four regular images with $x\ne0$.

Indeed set $k=(2j-u)/(2j)$. For such an image the horizontal equation forces $D=4jwk$, hence $k>0$. The vertical equation becomes $y=bk$, so
```math
(j+b^2)k^2-wk+1=0,\qquad x^2=j(1-k)^2-wk.
```
These follow from $D=(u-2j)^2+4j(1+y^2)$ and $u=x^2+y^2+A$ and are reversible when the displayed $x^2$ is positive. From here on suppose $A\ge7$. The quadratic has two distinct positive roots when $`j+b^2<w^2/4`$. Since $w=p^2/(2(p-2A))$ with $`2A<p\le4A`$, at $`b_*`$ we have exactly
```math
\frac{b_*^2}{w^2}=\frac{16(p-A)^3}{p^4},\qquad \frac{j}{w^2}=\frac{4(A-1)(p-2A)^2}{p^4}.
```
Both increase with $p$ on this range, so their sum is at most its value $(28A-1)/(16A^2)$ at $p=4A$. This is below $1/4$ precisely when $4A^2-28A+1>0$, which holds for $A\ge7$. The restriction matters: for $A=6$, $w=25$, three axis images need $b>13.06$ while four off-axis images need $`b\le\sqrt{w^2/4-j}<12.30`$, so no source on the vertical axis has seven.

Let $\alpha=(2j-e)/(2j)$, so $`0<\alpha<1`$, $w\alpha=j(1-\alpha)^2$ by $g(e)=0$. Hence $`\alpha\le j/w<1/4`$ and $w\alpha>2$. At $\alpha$ the quadratic vanishes for $b=b_e$ (the axis point $u=e$ satisfies $D=4jwk$). It is strictly positive there for $b$ near $`b_*`$. Its value at $2/w$ is negative. Thus both roots are below $\alpha$, giving $x^2>0$ because $j(1-k)^2-wk$ decreases up to $\alpha$.

All four solutions are regular. Locally $(k,y)$ are coordinates since $x\ne0$, and the first equation $F_1=0$ is equivalent up to a nonzero smooth multiplier to $jk^2+1+y^2-wk=0$. The second equation $F_2-b=0$ reduces to $y-bk=0$ after multiplication by $k$ and adding a smooth multiple of the first equation, since $kF_2-y=y(k-1)(D-4jwk)/D$. Substitution now gives the simple quadratic roots above, so the differentials are independent.

If $w>4A$, take $b$ just below $`b_*`$. The derivative signs of $f_w$ give three further distinct positive axis solutions, since $`f_w(\sqrt{q-A})<b<b_*`$. These are regular since $h\ne0$ there, $g$ vanishes on the axis only at the excluded level $b_e$ for positive $y$, and $b>b_e$. The sharp bound proves exactness.

## A transverse perturbation at the threshold

Fix $w=4A$, $y_0=\sqrt{3A}$ and $`b_*=f_w(y_0)`$. The four regular off-axis images persist as the source varies near $`(0,b_*)`$. Near $(0,y_0)$, $\partial_x F_1>0$ by the sign of $g(4A)$. Thus for horizontal source coordinate $B$ close to zero solve $F_1=B$ locally for $x=X(B,y)$, and put $G_B(y)=F_2(X(B,y),y)$. Then $G_0=f_w$ locally and
```math
G_B'(y)=\frac{\det DF}{\partial_x F_1}(X(B,y),y).
```
At $y=y_0$, write $x=X(B,y_0)$, so $u=4A+x^2$. Since $h=(u-4A)^2$, $K(u,u^2)=O(x^4)$. At $u=4A$ the upper root $D=u^2$ is simple with $K_D>0$. Therefore
```math
K(u,u^2-4jx^2)=-4j K_D(4A,(4A)^2)x^2+O(x^4)<0
```
for sufficiently small nonzero $x$. This applies for small $B\ne0$ and gives $`G_B'(y_0)<0`$.

Choose fixed nearby $`y_-<y_0<y_+`$ inside the implicit function neighborhood. Strict increase of $G_0$ gives $`G_B(y_-)<G_B(y_0)<G_B(y_+)`$ for small $B$. But at two points just left and right of $y_0$ the values are respectively above and below $G_B(y_0)$ by the negative derivative. Thus for all levels in an open interval about $G_B(y_0)$ there are at least three solutions inside $(y_-,y_+)$ by the intermediate value theorem. Choose a regular level there, possible since $G_B$ is real analytic and nonconstant on a neighborhood of this compact interval, hence has only finitely many stationary points there. Shrinking neighborhoods first keeps these solutions disjoint from the four continuing images. The derivative formula makes all three new solutions regular. This gives seven, necessarily all images by the sharp bound. Holding this source fixed and varying $w$ slightly preserves the seven by the implicit function theorem, completing the proof.

## An explicit uniform range

In fact, for **every** $a\ge3$ and $`3.9A\le w<4A`$ the lens has three critical curves and seven regular images for the following explicit source. All terminating decimals below denote exact rationals.

Put $X=10/A\in(0,1]$, $Z=10w/A-39\in[0,1)$ and take the source to be $\sqrt A(B,C)$, with
```math
B=0.46-0.05Z,\qquad C=5.1105-0.00525X+0.087 Z .
```
The image calculation also holds at $Z=1$. Rescale all angular coordinates by dividing by $\sqrt A$. In this paragraph only, write $x,y$ for the rescaled coordinates, $J=1-X/10$ for the rescaled squared offset, $W=(39+Z)/10$ for the rescaled strength, and put
$u=x^2+y^2+1$, $D=u^2-4Jx^2$, $v=D/u$, $r=v+2W$. As in the explicit example,
```math
x(ru-4JW)=Bvu,\quad yr=Cv,\quad 4Jx^2=u(u-v).
```
Define
```math
\begin{aligned}
Y&=r^2+C^2v^2,\\
Q&=r^2[u^2-(4J+v)u]+4JY,\\
T&=(u-v)(ru-4JW)^2-4JB^2v^2u,\\
E&=(v-1)r^2+4J(v+W)^2-(B^2+C^2)v^2,\\
M&=4Jv(Y+W^2r),\\
P&=M^2-(4J+v)MEr+4JYE^2.
\end{aligned}
```
These equations require $Q=T=0$. Since $rT=(ru+4Jv)Q+4J(Eru-M)$, they require $Eru=M$ and $P=0$. Conversely for $v>0$ with $P=0$ one has $M>0$, $E\ne0$ and $u=M/(Er)$ gives $E^2Q=P$, so $Q=T=0$. Now $Q=0$ forces $u>0$ and $T=0$ excludes $ru=4JW$. Recover $x=Bvu/(ru-4JW)$ and $y=Cv/r$. They give $4Jx^2=u(u-v)$ by $T$, $u=x^2+y^2+1$ by $Q$ and hence the required $D$ and both unsquared equations. The elimination works also with arbitrary nearby $B,C>0$.

The degree of $P$ in $v$ is at most seven since the two degree-eight terms cancel. At the following cuts it has signs $+,-,+,-,+,-,+,-$:
```math
0,\quad \frac{X(5-X)}{25-10X},\quad
1/2,\quad 6/5,\quad 23/10,\quad 7/2,\quad 83/20,\quad 6.
```
Here is the full finite sign procedure implemented by `verify_strip` in `check.py`. At cut $N/H$, form $H^8P(N/H)$ and multiply by the indicated sign. For each resulting polynomial $p(X,Z)=\sum p_{ij}X^i Z^j$ of bidegree $(d,e)$ compute
```math
c_{ab}=\sum_{i\le a,j\le b}p_{ij}\binom{d-i}{a-i}\binom{e-j}{b-j}
\qquad (0\le a\le d,\ 0\le b\le e).
```
All are nonnegative and both $c_{d0}$ and $c_{de}$ are strictly positive. The bidegrees are $(3,6),(21,6)$ and then $(7,6)$ six times. The same sign procedure checks positive denominators and strict cut order by cross multiplication. This proves strict positivity throughout the specified rectangle because the binomial theorem gives
```math
p=\sum c_{ab}X^a(1-X)^{d-a}Z^b(1-Z)^{e-b}
```
and $X>0$. Thus seven distinct positive roots exist, all simple. For each root, varying $B,C$ freely in a small neighborhood gives a smooth local root by the implicit function theorem, then a smooth local right inverse of the source map by the rational reconstruction. Differentiation proves regularity. The contour theorem above now gives the asserted violations over the entire half-open strip.

### The two small roots

An apparent collision of the first two roots in numerical searches has a simple explanation. Fix $W$ in the strip and put $s_0=1/A$. In rescaled coordinates the centres are $z_\pm=(\pm\sqrt{1-s_0},0)$ and the squared core is $s_0$. Write an image near either centre as $z=z_\pm+s_0\xi$. The corresponding component of the deflection term in the source map becomes $W\xi/(1+s_0|\xi|^2)$. The other lens term and the identity term extend smoothly to $s_0=0$, where they are independent of $\xi$. The prescribed source extends smoothly too. At zero there is therefore a unique limiting $\xi$ with derivative matrix $WI$ for this equation. The implicit function theorem gives an image near each centre for all small positive $s_0$. For each, the squared softened distances are $s_0+O(s_0^2)$ and $4+O(s_0)$, and $u=2+O(s_0)$. Thus both give $v=2s_0+O(s_0^2)$. The two images are distinct and account for the first two intervals, since every later one has $v>1/2$.
