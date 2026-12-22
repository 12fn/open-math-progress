# The asymptotic number of three-row grid polygonalizations

## 1. Statement and provenance

Put $s=\sqrt5$, $\varphi=(1+s)/2$, and let $a_n$ count simple straight-line polygons with vertex set
$\{0,\ldots,n-1\}\times\{-1,0,1\}$. Flat angles are allowed. Cyclic shift and traversal reversal do not change the polygon. Grid symmetries are not factored out. The question comes from David Eppstein's [A331235, comment](https://oeis.org/A331235/internal).

> Empirically this sequence appears to be asymptotic to phi^(5n)/(66n), where phi is the golden ratio.

**Theorem.** With
$$
 D=\pi\sqrt{\frac{445+199\sqrt5}{2}},\qquad
 \gamma=\frac{26-11\sqrt5}{10},
$$
one has
$$
 a_n=\frac{\varphi^{5n}}{D n}\left(1+\frac{\gamma}{n}+O(n^{-2})\right).
$$
In particular $66.27113294<D<66.27113295$ (verification in §5). The fit gives the correct exponential and power, but the ratio to the fitted expression tends to $66/D\ne1$.

Eppstein's [Counting grid polygonalizations](https://11011110.github.io/blog/2020/01/12/counting-grid-polygonalizations.html) gives the gap-word description, counting algorithm, exponential estimate and fit. The side placement used below is explicit in the splitting procedure and OEIS code. It needs to be imposed in addition to the post's list of word conditions. Zixuan He's [Half-turn grid polygons and an exact three-row count, proof of Theorem 3](https://github.com/eli3360593302-hue/published-preprints/blob/main/papers/n1208p2-b06-halfturn-grid-polygons/v1.0/Half-turn%20grid%20polygons%20and%20an%20exact%20three-row%20count.pdf) already explains the geometric bijection including this point. Zixuan He's enumeration and Theorem 4 concern half-turn invariance. We give a self-contained argument for the unrestricted model. The square-binomial coefficient formula and saddle candidate came from our own earlier exploratory notes. We derive and verify both below.

## 2. From polygons to words and back

For $n=1$ all points are collinear and $a_1=0$. Take $n\ge2$. Call every marked point on the bounding rectangle a boundary point, including points in the relative interiors of sides. A gap is a perimeter interval between successive boundary points. The top and bottom each have $m=n-1$ gaps numbered independently left to right. The other gaps are the upper and lower halves of the left and right sides.

**Boundary order.** Consider the section of a polygon between two successive boundary visits. If it lies in a side it has to be a unit edge, since a simple polygon cannot run through another of its vertices in an edge interior. Otherwise its open part lies in the open rectangle by convexity (the intermediate vertices, if any, are interior). This simple arc separates the two open perimeter arcs between its endpoints. Indeed close it with one of those perimeter arcs to form a Jordan polygon. At any non-endpoint of the closing arc the nearby open rectangle is on the bounded side, including at a corner, since the outside of the rectangle is on the unbounded side. On the other open perimeter arc a neighborhood is on the unbounded side. Thus the rectangle minus the original closed crosscut splits into relatively open disjoint pieces, the bounded side together with the open closing arc, and the unbounded side restricted to the rectangle. The complementary open polygon path is connected and misses the crosscut, so cannot visit both perimeter arcs. Hence one arc contains no marked point. This proves that successive visits use perimeter neighbors. A cycle through all boundary points using those adjacencies follows perimeter order up to reversal.

**Blocks.** Label each of the $n-2$ interior middle-row points by the gap whose polygon section contains it. Read left to right. Intermediate vertices on a given section lie on one line and consecutive ones must be unit neighbors. A simple path along these neighbors cannot reverse, so its vertices constitute one block. This applies also to the middle-row endpoint of a side gap. Thus a used left side gap has the first block and at most one left gap can be used. A used right side gap has the last block and at most one right gap can be used. Here “used” means having at least one interior point. Each such side block has exactly two choices of gap. Traversing from a side midpoint towards the corner forces the order from the nearest interior point to the farthest.

**Bridges.** A segment joining the middle row to a point of the top or bottom row will be called a bridge. In one strip the horizontal difference of two bridges at relative height $\lambda$ is the linear interpolation of their endpoint differences. Strictly reversed orders at the two levels force an interior intersection. For a horizontal gap with a nonempty block this forces the left endpoint of the gap to connect to the left end of its block and the right endpoint to the right end, with both connections going to the same point for a singleton. Also the used top gaps occur in increasing order among the top blocks. Indeed if an earlier gap's block lay farther right than a later one's, the bridges from the two left gap endpoints would cross. The same argument applies below.

Consequently the exact word rule is an optional left side block, followed by a shuffle of distinct increasing top and distinct increasing bottom labels each expanded into a positive run, followed by an optional right side block. All lengths sum to $n-2$. In particular, order within each alphabet alone would allow a bottom horizontal label before an upper left label, which is impossible.

**Sufficiency.** Replace each used gap by the forced path just specified, leaving every other gap as a unit edge. This gives a single abstract cycle by subdivision, with all vertices covered once. In each strip list the bridges from left to right by outer endpoint, ordering ties by middle endpoint. Their middle endpoints are nondecreasing. For horizontal gaps this follows from the block and attachment orders, and a side bridge has an extreme outer endpoint and an extreme block on the appropriate end. No two bridges have both endpoints equal. Interpolation now excludes all contacts in the open strip, allowing shared endpoints on the bounding lines. The two open strips are disjoint. On the middle row the only edges are unit steps within the disjoint blocks and unit steps from the side midpoints to their side blocks. On the outer rows all remaining edges are unit steps as well. Unused side edges lie on the rectangle boundary, and every bridge of a used gap is in the open rectangle except at its endpoints. Thus all contacts are the prescribed incidences, even for adjacent blocks, shared corners, or no horizontal blocks. The construction is unique and inverts the labeling. For $n=2$ the empty word gives the rectangle with the two side midpoints included.

## 3. Exact extraction

Let $x$ mark interior points and put $t=x/(1-x)$. A nonempty run has series $t$. Choosing $i,j$ horizontal gaps in the two rows leaves $\binom{i+j}i$ shuffles. Including the two ends independently gives
$$
 a_n=[x^{n-2}](1+2t)^2
 \sum_{i,j=0}^m \binom mi\binom mj\binom{i+j}i t^{i+j}.
$$
Use $\binom{i+j}i=\sum_k\binom ik\binom jk$ by selecting $i$ objects from groups of sizes $i,j$, with $k$ from the second. Each row contributes
$\sum_i\binom mi\binom ik t^i=\binom mk t^k(1+t)^{m-k}$ by choosing the marked $k$ first. Substitution yields
$$
 a_n=[x^{n-2}]\frac{(1+x)^2}{(1-x)^{2n}}
 \sum_{k=0}^{n-1}\binom{n-1}k^2 x^{2k}.\qquad\text{(1)}
$$
The sum is the constant Laurent coefficient in $z$ of $P^{n-1}$ with
$P=(1+xz)(1+x/z)$. Set
$$
 F=\frac{P}{x(1-x)^2},\qquad H=\frac{x^2(1+x)^2}{P}.
$$
Then $a_n=[x^0z^0]H F^n$. The powers $x^2$ and $P^{-1}$ in $H$ account respectively for the length and the power shifts.

## 4. Analysis on the two circles

Integrate with $x=r e^{i\theta}$ and $z=e^{i\psi}$ on $[-\pi,\pi]^2$, with normalized measure $d\theta\,d\psi/(2\pi)^2$. For $0<r<1$ the average of $HF^n$ equals the required coefficient by absolutely convergent series. At $(r,1)$ the logarithmic $z$ derivative of $F$ vanishes by symmetry. For $x$ the equation is
$$
 \frac{2r}{1+r}+\frac{2r}{1-r}=1,
 \qquad r=s-2.
$$
Thus $F(r,1)=(1+r)^2/(r(1-r)^2)=\varphi^5=:q$, and $H(r,1)=r^2$. The modulus of $F$ is at most $q$ since each numerator factor has modulus at most $1+r$ and $|1-x|\ge1-r$. Equality requires first $\theta=0$ and then $\psi=0$. Outside any fixed neighborhood of zero compactness gives a bound $q(1-\eta)$ for some $\eta>0$, and $H$ is bounded on the whole torus. This rules out a period multiplier.

Write $L=\log(F/q)$ and $J=\log(H/r^2)$ using local analytic branches zero at the origin in the angles. Define
$$
 a=\frac{r}{(1+r)^2}=\frac{s-1}8,\quad d=\frac{r}{(1-r)^2}=\frac{s+1}8,\quad
 b=a\frac{1-r}{1+r}=\frac{3-s}8,\quad e=d\frac{1+r}{1-r}=\frac{3+s}8,
 \quad c=a-6a^2,\quad f=d+6d^2.
$$
These are the second, third and fourth derivatives, in the respective pairs $(a,d),(b,e),(c,f)$, of $\log(1+r e^w)$ and $-\log(1-r e^w)$ at $w=0$, obtained successively by $r\,d/dr$. The numerator uses $w=i(\theta\pm\psi)$, the denominator twice $w=i\theta$, and $x^{-1}$ contributes only to first order. Therefore for $W=(u,v)$ and scale $h$,
$$
\begin{aligned}
 L(hW)&=-h^2 Q/2-i h^3 K_3/6+h^4 K_4/24+O_W(h^5),\\
 Q&=Uu^2+Vv^2,\qquad U=2(a+d)=s/2,\quad V=2a=(s-1)/4,\\
 K_3&=A u^3+Buv^2,\qquad A=2(b+e),\quad B=6b,\\
 K_4&=2(c+f)u^4+12cu^2v^2+2cv^4,\\
 J(hW)&=2ihu+h^2 av^2+O_W(h^3).
\end{aligned}\qquad\text{(2)}
$$
For the last line the two copies of $\log(1+x)$ cancel the pure $\theta$ terms of $\log P$.

**Justifying integration.** Put $h=n^{-1/2}$ and use $(\theta,\psi)=hW$. On a sufficiently small fixed real disk $\Re L(\theta,\psi)\le-\delta(\theta^2+\psi^2)$ for some $\delta>0$ by (2). Thus after scaling, the part of this disk with $|W|>n^{1/12}$ is smaller than every inverse power of $n$ after dividing by $q^n/n$, by the radial Gaussian tail. The rest of the torus is negligible by the strict modulus bound.

For clarity we give a uniform remainder for any fixed expansion order. For real $W$ let
$$
 T_W(\zeta)=\exp\big(J(\zeta W)+L(\zeta W)/\zeta^2+Q/2\big),
$$
with the removable value at zero. On $|\zeta|\le\rho=\epsilon(1+|W|)^{-3}$ with fixed sufficiently small $\epsilon$, this is analytic and uniformly bounded. Indeed the exponent is bounded by a constant times
$|\zeta||W|+|\zeta||W|^3$ by the analytic Taylor remainders at the origin. On the retained region $h/\rho\to0$ uniformly. By Cauchy's coefficient bound and a geometric sum, truncation at degree $l$ costs at most $C_l h^{l+1}(1+|W|)^{3(l+1)}$. Multiplication by $e^{-Q/2}$ gives an integrable bound times $h^{l+1}$, and each fixed coefficient is a polynomial whose Gaussian integral can be extended to the plane with superpolynomially small error. Odd coefficients integrate to zero since $T_{-W}(\zeta)=T_W(-\zeta)$. Taking $l=2p+1$ gives a relative expansion through $n^{-p}$ with error $O(n^{-p-1})$ for every fixed $p\ge0$.

**Evaluation.** The Jacobian is $1/n$ and the Gaussian integral is $2\pi/\sqrt{UV}$ by the usual one-dimensional Gaussian integral (square it and use polar coordinates). The leading term is therefore
$$
 \frac{q^n}{n}\frac{r^2}{2\pi\sqrt{UV}},\qquad
 \frac{4UV}{r^4}=\frac{445+199s}{2}.
$$
The coefficient of $h^2$ in $T_W$ is
$$
 av^2-2u^2+uK_3/3+K_4/24-K_3^2/72.
$$
Under the normalized Gaussian the coordinates are independent with variances $X=1/U=2s/5$, $Y=1/V=s+1$. Even moments of orders $2,4,6$ are the corresponding powers of variance times $1,3,15$, by integration by parts. The expectation becomes
$$
 aY-2X+\frac{3AX^2+BXY}{3}
 +\frac{6(c+f)X^2+12cXY+6cY^2}{24}
 -\frac{15A^2X^3+6ABX^2Y+3B^2XY^2}{72}
 =\frac{26-11s}{10},
$$
by $s^2=5$. This proves the theorem. In particular $R_n=q^n/(n a_n)$ tends to $D$ from below eventually. Taking $p=2$ above and inverting gives $R_n=D(1-\gamma/n+C/n^2+O(n^{-3}))$ for some fixed $C$. Thus $R_{n+1}-R_n=D\gamma/n^2+O(n^{-3})>0$ eventually, since $26^2>11^2\cdot5$.

## 5. Independent verification formulas

**Counts.** Use $P=(1-x)^2+x(2+z+z^{-1})$. Since $2+z+z^{-1}=(1+z)(1+z^{-1})$, its $k$th power has constant coefficient $\binom{2k}k$. Substituting in (1) and using $(1+x)^2=(1-x)^2+4x$ gives
$$
 a_n=\sum_{k=0}^{n-2}\binom{n-1}k\binom{2k}k
 [x^{n-2-k}]\left((1-x)^{-2k}+4x(1-x)^{-2k-2}\right).
$$
For $n\ge3$ the $k=0$ contribution is $4(n-2)$. For $k\ge1$ the two extracted terms in parentheses are
$\binom{n+k-3}{2k-1}$ and $4\binom{n+k-2}{2k+1}$, taking an impossible choice as zero. Multiplying out factorials gives the entire summand as
$$
 H_k\left(2k+\frac{4(n+k-2)(n-2-k)}{2k+1}\right),\quad
 H_k=\frac{(n-1)!(n+k-3)!}{(k!)^3(n-1-k)!(n-2-k)!}.
$$
Here $H_1=(n-1)(n-2)$ and $H_{k+1}/H_k=(n-1-k)(n-2-k)(n+k-2)/(k+1)^3$ for consecutive valid indices. This is the independent rational-arithmetic check. The producer instead convolves the three numerator coefficients in (1) with the negative binomial series, using successive binomial ratios.

For a separate small geometry test, root the traversal at $(0,-1)$ and try all unused vertices, requiring primitive segments and excluding strict crossings against all previous edges, including when closing. Primitivity is equivalent to coordinate differences of gcd one, by dividing out their gcd. This excludes a grid vertex inside an edge, hence also any overlap of distinct collinear edges. All remaining forbidden intersections are strict crossings, equivalent to each segment's endpoints being strictly on opposite sides of the other's line by affine interpolation. Each undirected cycle has exactly two rooted orientations.

**Numerical bounds.** To check $R_n$, iterate $(L,M)\mapsto((L+5M)/2,(L+M)/2)$ from $(2,0)$ for $5n$ steps. This multiplies $(L+M\sqrt5)/2$ by $\varphi$ each time and preserves equal parity since the new difference is $2M$. The checker tests the open rounding interval by isolating the positive radical and squaring.

For the bound on $D$, let $S_d=\sum_{j=0}^{15}(-1)^j/((2j+1)d^{2j+1})$. Then $S_d<\arctan(1/d)<S_d+1/(33d^{33})$ for $d=5,239$ by integrating the finite geometric series for $1/(1+x^2)$. With $\alpha=\arctan(1/5)$ the double-angle formula gives $\tan(2\alpha)=5/12$ and $\tan(4\alpha)=120/119$, with $0<4\alpha<\pi/2$ since $2\alpha<\pi/4$. Hence $\tan(4\alpha-\pi/4)=1/239$, giving $\pi=16\alpha-4\arctan(1/239)$. Using these rational bounds and $\lfloor10^{30}\sqrt5\rfloor$ by integer square root, the checker compares squares to certify the stated endpoints. A separate Lean proof uses Mathlib's bounds on $\pi$.

