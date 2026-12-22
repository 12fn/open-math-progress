# Two independently rotatable squares in an equilateral triangle

**Theorem.** Let two closed squares of arbitrary positive side lengths $s,t$ lie in a closed equilateral triangle of side one. Suppose their interiors are disjoint. Put
```math
r=\sqrt3,\qquad q=\frac{r}{2+r}=2r-3.
```
Then
```math
s+t\le q+q^2=18-10\sqrt3.
```
Every maximizing arrangement is obtained as follows, up to exchanging the squares.

1. Put the largest possible square against a chosen side of the triangle, with its opposite corners on the other two walls.
2. In the equilateral triangle cut off by the opposite edge of that square, repeat the operation against **any** of its sides.

The two side lengths are $q,q^2$. The parallel version is [Erich Friedman's displayed construction](https://erich-friedman.github.io/packing/squRtri/2.gif). The upper bound below uses no numerical search.

## 1. Widths and the one-square bound

Place the centroid at the origin. The three outward unit wall normals sum to zero and make pairwise angles of $120^\circ$. The triangle has equations $u\cdot p\le R$ for these normals, with $R=r/6$. For a given square, use orthonormal coordinates parallel to its edges and write
```math
L(v)=|v_1|+|v_2|
```
in this frame. The maximum and minimum of $v\cdot p$ on the square of center $o$ and side $s$ are $v\cdot o\pm sL(v)/2$, by taking the two signs of each corner coordinate independently. We will use different frames for different squares.

For the wall normals in any order $a,b,c$ we claim
```math
L(a)+L(b)+L(c)\ge 2+r.\qquad\text{(1)}
```
Equality holds precisely when some wall is parallel to a square edge.

To see this, choose $a$ with largest absolute first coordinate $X=|a_1|$ and put $Y=|a_2|$. Since $b+c=-a$, the vector $b-c$ is perpendicular to $a$ and has length $r$. Hence
```math
|b_1-c_1|=rY,\qquad |b_2-c_2|=rX.
```
The numbers $b_1,c_1$ have the same weak sign, since otherwise $|b_1+c_1|$ would be strictly smaller than their maximum absolute value. Thus $rY\le X$ and $r/2\le X\le 1$. Summing absolute coordinates gives at least $(2+r)X+Y$. On the stated interval,
```math
Y^2-(2+r)^2(1-X)^2=(8+4r)(X-r/2)(1-X)\ge0,
```
so $Y\ge (2+r)(1-X)$, proving (1). Equality requires $X=1$ or $X=r/2$. In the first case $a_2=0$. In the second $Y=1/2$, and $|b_1-c_1|=|b_1+c_1|$ forces $b_1c_1=0$. Conversely, when one normal is a coordinate direction, the three $L$ values are $1,(1+r)/2,(1+r)/2$.

Sum the three inequalities $u\cdot o+sL(u)/2\le R$. The center terms cancel, giving $s(2+r)\le6R=r$, or $s\le q$. At equality every wall is touched and one of them contains a square edge. Fixing that wall determines the square uniquely. Indeed, the top two corners must span the cross section at height $q$ above the chosen base. At height $h$ the width is $1-2h/r$, which equals $q$ for $h=q$. This also proves existence, since all lower sections are wider and concentric. By similarity these conclusions scale with the side length of the triangle.

## 2. Use any separating line

There is a nonzero vector $d$ such that every point of square $A$ projects at least as far along $d$ as every point of square $B$. For completeness, shrink each about its center by $1-1/n$, $n\ge2$. The shrunken squares are disjoint compact convex sets. For a closest pair $p_n,z_n$ in them, the unit vector from $z_n$ to $p_n$ separates them. In fact, varying either point along a segment in its set cannot decrease squared distance to first order. This gives nonnegative dot product of that unit vector with $p-p_n$ for each shrunken $A$ point $p$, and nonpositive dot product with $z-z_n$ for each shrunken $B$ point $z$. Take a convergent subsequence of the unit vectors. Applying these inequalities to the corresponding shrunken images of any fixed original points and passing to the limit gives the asserted weak separation, including for touching squares.

Express $d$ as a linear combination of the three normals, which span the plane. Reorder them as $a,b,c$ with coefficients in descending order. Subtract the least coefficient from all three, using $a+b+c=0$, then divide by the positive spread. This rescales $d$ by a positive number and gives
```math
d=a+xb,\qquad -d=c+(1-x)b,\qquad 0\le x\le1.
```
If $x>1/2$, exchange the two squares, reverse $d$ and exchange $a,c$. Henceforth $0\le x\le1/2$. Write $s$ for the side of $A$ and $t$ for that of $B$, without assuming their order.

For an ordered pair of distinct wall normals $u,v$, in one square's frame define
```math
F(u,v;y)=L(u)+yL(v)+L(u+yv),\qquad 0\le y\le1.
```
Write $P=F_A(a,b;x)$ and $Q=F_B(c,b;1-x)$. We have
```math
sP+tQ\le r.\qquad\text{(2)}
```
Indeed, add the $a$ and $b$ wall constraints of $A$ with weights $1,x$ and subtract the half-width in direction $d$. The result is
```math
\min_{p\in A}d\cdot p\le (1+x)R-sP/2.
```
For $B$ the corresponding minimum in direction $-d$ is at most $(2-x)R-tQ/2$. The two minima sum to a nonnegative number by separation. This proves (2).

## 3. A rectangle estimate

The point of keeping the separator free is that a single area inequality works in both square frames. In either frame consider the three points
```math
0,\quad u,\quad u+yv
```
and let $X,Y$ be their horizontal and vertical spans. In any one coordinate the sum of the three absolute pairwise differences is twice the span. Consequently
```math
F(u,v;y)=2(X+Y).
```
We have $X^2+Y^2\ge1$ since $0,u$ are a unit apart. Also
```math
XY\ge |\det(u,yv)|=ry/2.
```
Here is a direct proof of the area inequality. Write $u=(i,j)$, $yv=(k,l)$. The ordinates $0,j,j+l$, after reflection about $j/2$, become $j,0,-l$. Let $m$ be the midpoint of their range. Then $|m|,|j-m|,|l+m|\le Y/2$, so
```math
|il-jk|=|i(l+m)-k(j-m)-(i+k)m|
\le (|i|+|k|+|i+k|)Y/2=XY.
```
Thus
```math
F(u,v;y)^2\ge4(1+ry).
```

Use the rational constants $M=7/5$, $D=3$. They satisfy
```math
M+M^2/8<r,\qquad D>2\sqrt2,\qquad M>Dq.
```
For instance $`173/100<r<26/15`$ by squaring, whence $`q<7/15`$. For $y\ge x$ and $0\le x\le1/2$,
```math
(2+Mx)^2=4+4x(M+M^2x/4)\le4(1+ry).
```
This proves **both** $P,Q\ge 2+Mx$. We also need a bound for $Q$ sharp at $x=0$. In the frame of $B$, the triangle inequality and $L(b)\le\sqrt2$ give
```math
Q\ge F_B(c,b;1)-2xL_B(b)\ge 2+r-Dx,\qquad\text{(3)}
```
because $c+b=-a$ and (1) applies.

## 4. The tradeoff and equality

Assume $s+t\ge q+q^2$. From $s\le q$ we get $t\ge q^2$. Reserve exactly $q^2$ of the second length for (3). Apply the common lower bound to the rest. All coefficients multiplying $P,Q$ below are nonnegative. We obtain
```math
\begin{aligned}
r &\ge sP+(t-q^2)Q+q^2Q\\
&\ge (s+t-q^2)(2+Mx)+q^2(2+r-Dx)\\
&\ge 2q+q^2(2+r)+qx(M-Dq)\\
&=r+qx(M-Dq).
\end{aligned}
```
The last identity uses $q(2+r)=r$. Thus $x=0$ and $s+t=q+q^2$, since any excess in the sum would give strict inequality. At $x=0$ we have $r\ge 2s+(2+r)t$, so $t\le q^2$. Necessarily $t=q^2$ and $s=q$.

Now $P=2L_A(a)$ must equal $2$ by (2) and (3). A unit vector has $L=1$ only on a coordinate axis. Thus $A$ rests on the wall with normal $a$ by the one-square equality case. Its minimum projection on $a$ is $R-q$. Separation places $B$ in the part of the triangle with $a\cdot p\le R-q$, an equilateral triangle of side $1-2q/r=q$. Its maximum single-square side is $q^2$, with precisely the placements in §1.

Conversely the construction in the theorem uses these two one-square optima. The cut separates their interiors, and the second square can use any side of the smaller triangle. The sum is $q+q^2=18-10r$, as required. $\square$
