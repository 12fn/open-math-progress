# Two squares of maximum total side length in a regular pentagon

**Theorem.** Let $P$ be a closed regular pentagon of side 1. Among pairs of closed squares of positive side lengths contained in $P$ with disjoint interiors, the maximum sum of the two lengths is
$$
 \boxed{M=\frac{5+r^2}{2r(2+r)}},\qquad r=\sqrt{5-2\sqrt5}.
$$
The squares may be translated, rotated and sized independently. Up to symmetries of $P$ and exchange of labels the maximizer is unique. One square has side 1 with its bottom edge on the base. The other, of side $M-1$, is centered above it with its top two corners on the two roof edges.

The value theorem, including attainment, is formalized in `lean/`. The uniqueness assertion is proved here on paper. The proof below requires no computation beyond elementary arithmetic. The last section describes a separate, optional computation.

## 1. Coordinates and attainment

Write
$$
 r=\tan 36^\circ,\quad p=\tan 18^\circ,\quad
 R=\frac1{2r},\quad G=\sec 36^\circ,\quad H=(1+G)R,\quad K=2+r.
$$
Indeed $c=\cos 36^\circ$ satisfies $4c^3-3c=1-2c^2$ by the triple-angle identity. Factoring gives $(c+1)(4c^2-2c-1)=0$, hence $c=(1+\sqrt5)/4$. Thus
$$
 G=\sqrt5-1=(3-r^2)/2,\qquad r^2=5-2\sqrt5,\qquad
 p=\cot72^\circ=(1-r^2)/(2r).
$$
Use the midpoint of a horizontal base as origin and the inward normal as positive vertical. The center is $(0,R)$ since half an edge has length $R\tan36^\circ$. The five half-planes of $P$ are
$$
 -y\le0,\qquad \pm x-py\le\tfrac12,\qquad \pm r x+y\le H.\qquad\text{(1)}
$$
The lower side lines meet the base at its endpoints and have outward normals at $108^\circ$ from the upward vertical. The roof normals are at $36^\circ$ from that vertical and their length in (1) is $G$, giving offset $GR$ from the center.

We will use
$$
 M=\frac{2H+r}{K},\qquad .72<r<.73,\quad 0<p<1/3,\quad
 1.39525645615498<M<1.39525645615499.\qquad\text{(2)}
$$
The first equality follows from $2r(2H+r)=5+r^2$. Here and below finite decimals denote rationals. To check the bounds, squaring gives
$2.23606797749978969<\sqrt5<2.23606797749978970$.
Squaring the endpoints in turn gives
$.7265425280053608<r<.7265425280053610$.
Insert these in the expression for $p$. For the two bounds on $M$, evaluate $5+(1-2m)r^2-4mr$, decreasing in $r>0$ for either test value $m$. It is positive at the upper endpoint of the $r$-interval for the lower test value and negative at the lower endpoint for the upper test value. See `lean/Constants.lean` and the independent `checks/check.py`.

Place the first square on $[-1/2,1/2]\times[0,1]$. It fits by (1), since $H>1+r/2$ from (2) and $H=(KM-r)/2$. Put the second on $[-s/2,s/2]\times[1,1+s]$, with
$$
 s=\frac{H-1}{1+r/2}=M-1.
$$
Here $0<s<1$. The lower side constraints hold since its width is at most 1. Its roof constraints hold since $1+s+rs/2=H$. The interiors are disjoint.

## 2. A weighted projection bound

Two disjoint open convex interiors admit a weak separating line by the hyperplane separation theorem. Each square is the closure of its interior, so the inequalities hold on both closed squares. The normal line is unoriented because we can exchange labels. Pentagon rotations through multiples of $72^\circ$ generate steps of $36^\circ$ modulo $180^\circ$, and reflection permits a nonnegative tilt. Thus we can take the separating normal to be
$$
 n=(t,1),\qquad 0\le t\le p,
$$
with square $A$ below and $B$ above in this projection. No assumption that a square side is parallel to the separator is needed.

For a square of side $L$, choose the axis closest to horizontal and choose its sign so it points right. The orthonormal axes can then be written
$$
 (1,-z)/h,\quad(z,1)/h,\qquad -1\le z\le1,\quad h=\sqrt{1+z^2}.
$$
For $w=(u,v)$ let
$$
 W_z(w)=|u-vz|+|uz+v|.
$$
The maximum of $w\cdot q$ over points $q$ of the square with center $C$ is $w\cdot C+L W_z(w)/(2h)$, by independently choosing the signs of the two half-edges. Write $F_A,F_B$ for these maxima. Separation means
$F_A(n)+F_B(-n)\le0$.

Add that inequality to the following multiples of the support inequalities from (1).

| Square | Wall normal | Multiplier |
|---|---|---|
| $A$ | $(0,-1)$ | $1-p(r-t)$ |
| $A$ | $(-1,-p)$ | $r/2$ |
| $A$ | $(1,-p)$ | $r/2-t$ |
| $B$ | $(r,1)$ | $(1+t/r)/2$ |
| $B$ | $(-r,1)$ | $(1-t/r)/2$ |

These are positive by (2). The three normals weighted for $A$ sum to $(-t,-1)$ and the two for $B$ sum to $(t,1)$. Both centers therefore cancel. Let $A(t,z)$ be $W_z(n)$ plus the weighted $W_z$'s of the first three rows and $B(t,z)$ the corresponding expression for the last two. We used $W_z(-n)=W_z(n)$. With separate orientation variables for the squares, the inequality becomes
$$
 \frac{L_A}{2h_A}A(t,z_A)+\frac{L_B}{2h_B}B(t,z_B)
 \ \le\ H+\frac{r-t}{2}.\qquad\text{(3)}
$$

We prove the following uniform estimates in §3, writing $b=7/10$.
$$
 A(t,z),\ B(t,z)\ \ge\ (K-bt)\sqrt{1+z^2}
 \qquad (0\le t\le1/3,\ |z|\le1).\qquad\text{(4)}
$$
At $t=0$, each inequality is strict if $z\ne0$. Substitution into (3) yields
$$
 (K-bt)(L_A+L_B)\le 2H+r-t=KM-t\le (K-bt)M.
$$
Indeed $bM<1$ by (2), so the last inequality is strict for $t>0$. The factor on the left is positive. This proves the upper bound once (4) is established.

**Equality.** Necessarily $t=0$, then $z_A=z_B=0$ by strictness and the positivity of both lengths. All five wall inequalities used in (3) and separation must be equalities, since every multiplier is positive. The bottom of $A$ lies on $y=0$, and its two bottom corners meet the two lower side lines, forcing the unit square of §1. The bottom of $B$ lies on $y=1$, and its top corners meet the roof lines. Subtracting those two equations centers $B$ on $x=0$, and either equation gives $L_B=s$. This proves uniqueness up to the indicated symmetries.

## 3. The two scalar estimates

Set $k=|z|$. Since $h-1=k^2/(h+1)$, we have
$$
 K(h-1)\le 1.365 k^2,\qquad K(h-1)\le1.15k.\qquad\text{(5)}
$$
For the second bound, $h\le1+.42k$ follows on squaring for $0\le k\le1$, and $2.73\cdot.42<1.15$. We will also use
$$
 K(h-1)\le k \quad (k\le .73),\qquad
 K(h-1)<2k-r\quad (.73\le k\le1).\qquad\text{(6)}
$$
The first follows from (5), strictly for $k>0$. For the second, the convex function $2.73(\sqrt{1+k^2}-1)-2k+.73$ is negative at both endpoints by (5) with coefficient $2.73$ in place of $K$. Convexity follows from the triangle inequality for the norm of $(1,k)$.

In checking (4) it suffices to reach $K-bt+K(h-1)$, since $bth\ge bt$.

### Lower square

Use $W_z(n)\ge1+tz+|t-z|$. The base contributes $1+k$ before weighting. For the two remaining normals, respectively, dropping absolute values with signs chosen at $z=0$ gives the lower bounds $1+p+(1-p)z$ and $1+p-(1-p)z$. Since $1-p(r-t)\ge.75$,
$$
 A(t,z)\ge K-t+.75k+(2-p)tz+|t-z|.
$$
It remains to show
$$
 .75k+(2-p)tz+|t-z|-.3t\ \ge\ K(h-1).\qquad\text{(7)}
$$
* If $z\le0$, the left side is at least $1.75k+.7t-2tk$. Using $k\le1,\ t\le1/3$, this is at least $1.75k-1.3tk\ge(1.75-1.3/3)k$, enough by (5).
* If $0\le z\le1/2$, write $d=|t-z|$. We have $t\le k+d$ and $k^2\le tk+kd$. The left side is at least $.45k+1.5tk+.7d$, which dominates $1.365k^2$ since $1.365k\le .6825$.
* If $1/2\le z\le1$, use $|t-z|\ge k-t$. After subtracting $1.15k$, the left side is at least $.6k+(1.5k-1.3)t\ge .3-.55/3>0$.

These bounds are strict for $t=0,\ k>0$.

### Upper square

Put $m=t/r$, so $t\le m\le1.4t$. The two roof supports before weighting equal
$$
 1+r+(r-1)z+2(z-r)_+,\qquad
 1+r-(r-1)z+2(-z-r)_+,
$$
where $x_+=\max(x,0)$. This follows by expanding $W_z$ and using $1\pm rz>0$. Thus it suffices to show
$$
 bt+(2t-m)z+|t-z|+(1+m)(z-r)_++(1-m)(-z-r)_+
 \ \ge\ K(h-1).\qquad\text{(8)}
$$
* If $z\ge0$ and $k\le1/2$, then $2t-m\ge.6t$, and $bt+|t-z|\ge bk$. Use $1.365k^2\le .6825k$.
* If $z\ge0$ and $k\ge1/2$, the first three terms are at least $k+(.6k-.3)t\ge k$. Adding the fourth gives at least $k+(k-r)_+$. Apply (6).
* If $z\le0$, the first three terms are at least $k+1.7t-tk\ge k+.7t$. Also $m(k-r)_+\le1.4t(1-.72)<.7t$ for $t>0$, with equality of the two sides of the weak bound at $t=0$. Thus we again reach $k+(k-r)_+$.

Strictness at $t=0,\ k>0$ follows from (5) in the small positive case and the strict bounds in (6) otherwise. This completes the proof.

## 4. Independent check of (4)

There is a different way to reduce the inequalities, used by `checks/check.py`. Subtract $(K-bt)h$ from each weighted cost to define its gap.

1. **Fix $z$.** The only term that is not affine in $t$ is $|t-z|$, because $1+tz>0$. Hence each minimum on $[0,1/3]$ occurs at $0,1/3$, or $t=z$ if available.
2. **Fix $t=0$ or $1/3$.** Between consecutive breakpoints in $z$, the weighted cost is affine, and the subtracted term is convex before subtraction. The gap is concave, so a minimum is attained at an endpoint. For $A$ it suffices to use $-1,-p,0,p,1,t$, and for $B$ use $-1,-r,0,r,1,t$. This lists the possible zeros of the arguments of the absolute values in $[-1,1]$ as well as the interval ends. Including $1/3$ also at $t=0$ is harmless. At $t=z=0$ both costs are exactly $K$, since the lower wall contribution is $1-pr+r(1+p)$ and the upper is $1+r$.
3. **Take $z=t>0$.** Use the signed lower bounds of §3 for the non-base walls, keeping the full multiplier $1-p(r-t)$ on the base. Then
$$
 A(t,t)\ge K-prt+2t^2,\qquad
 B(t,t)\ge K+(2-1/r)t^2 .
$$
With $\sqrt{1+t^2}\le1+t^2/2$, the two gaps divided by $t$ are bounded below by
$$
 b-pr+(2-K/2)t+bt^2/2,\qquad
 b+(2-1/r-K/2)t+bt^2/2.
$$
Both are positive by (2) for $0\le t\le1/3$. This argument includes $p<t\le1/3$ because the wall expressions for $A$ are lower bounds regardless of the sign of $p-t$.

The certificate supplies integer floors of $10^9$ times the remaining endpoint gaps, $10^{18}r$, and $10^{14}M$. Its labels `left` and `right` mean $-1,1$, `negative` and `positive` mean the signed wall breakpoint, and `third` means $1/3$. The checker constructs the endpoint lists itself. It verifies strict positivity and strict enclosure between each stated integer and its successor after scaling. It checks the diagonal bounds by interval operations on the entire interval. To enclose the square root of an endpoint $x\ge0$, it uses $j=\lfloor\sqrt{\lfloor 10^{60}x\rfloor}\rfloor$, giving $j/10^{30}\le\sqrt{x}<(j+1)/10^{30}$. This follows directly by squaring. All interval endpoints use rational arithmetic. No unverified floating-point computation enters either proof.
