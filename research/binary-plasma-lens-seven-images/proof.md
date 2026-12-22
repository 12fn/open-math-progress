# Seven regular images with three critical curves

## Claim and conventions

In the notation of [Rogers & Er, *Dual-Component Plasma Lens Models*, arXiv:1903.06384v1](https://arxiv.org/pdf/1903.06384#page=9), §3.2, p. 9, the numerically suggested relation is

> We note that the maximum number of images seems to be bounded by $\max(N_{\rm images}) = N_{\rm crit} + 2$.

The mathematical question here is whether the **upper bound** holds universally. The authors do not claim it: they write "nor do we claim that this bound is universal for all dual component SPL lenses". We take images to be distinct real solutions for a point source, and critical curves to be connected contours of vanishing Jacobian determinant in the image plane (see pp. 4, 6). In our example each contour is a smooth embedded circle, and all images have finite, nonzero absolute magnification.

Take $h=1$, both $\theta_0=\sqrt{39}$, common $\theta_c=1$, separation $s=6$, centres $(\pm3,0)$. Write $d_\pm=(x\mp3)^2+y^2+1$. By (19)–(22), (27) with the softened $\Theta_j$ of §3.2, the source map is
```math
F(x,y)=(x,y)+39\frac{(x-3,y)}{d_+}+39\frac{(x+3,y)}{d_-}.
```
The plus signs are important. We use the vector rule of (22) and the off-diagonal derivative (29) to interpret the y-component immediately below (27), where the printed subscript could be misleading. The power of each **squared** softened distance is $(h+1)/2=1$ by (27)–(29). Their Eq. (17) prints the exponent $h+1$ instead, which conflicts with (27)–(29) and (32); we use the consistent one.

**Theorem.** This lens has exactly three critical curves and sends exactly seven points to $(2,323/20)$, all regular. Thus $7>3+2$. The violation persists on an open set of parameters and sources.

## Counting the critical curves

Put
```math
u=x^2+y^2+10,\qquad D=d_+d_-=u^2-36x^2,\qquad L(u)=u^2-36u+360.
```
In one closed quadrant the change to $(u,D)$ is a homeomorphism onto
$u\ge10,\ L(u)\le D\le u^2$, since
$36x^2=u^2-D$, $36y^2=D-L(u)$, with the signs fixed. In particular $L=(u-18)^2+36>0$.
Combining fractions gives
```math
F=\left(\frac{x(D+78u-1404)}{D},\frac{y(D+78u)}{D}\right).
```
Differentiating gives $\det DF=K(u,D)/D^3$, where
```math
K(u,D)=D^3+5928D^2+(-11856u^2+206856u-2190240)D+24336u^3.
```
All polynomial identities and finite sign tests here and in the image calculation are verified by `check.py` using integer coefficient arithmetic and rational evaluation.

For every $u\ge10$, $K(u,0)>0$ and
```math
K(u,10u)=-u(93224u^2-2661360u+21902400)<0
```
by the negative quadratic discriminant. As $D\to+\infty$ the cubic tends to $+\infty$. There are exactly two positive roots, one on each side of $10u$, both simple (each changes sign, so any additional positive multiplicity would force degree at least four, or the remaining simple root would change the final sign). Equivalently the third root is negative by the constant term. The two roots depend smoothly on $u$ by the implicit function theorem. Between them $`K<0`$ and outside them on $D\ge0$ it is positive.

On the two axes
```math
\begin{aligned}
K(u,u^2)&=u^2((u-39)^2+39)(u^2+78u-1404),\\
K(u,L)&=(u+12)(u+30)q(u),\\
q(u)&=u^4-150u^3+4980u^2-48384u+73440.
\end{aligned}
```
Write $e\in(15,16)$ for the positive root of the last quadratic in the first line. The quartic has one simple root in each of $(1,2),(14,15),(26,27),(107,108)$ by sign changes and degree. Call the last three $a,b,c$ respectively.

* The lower root is below $10u\le u^2$. It lies in the quadrant domain precisely when $`L<10u`$ and $K(u,L)\ge0$. Since $L-10u=(u-10)(u-36)$, this means $a\le u\le b$. Its endpoints are both on $y=0$, and its interior meets neither axis.
* The upper root is at most $u^2$ precisely for $u\ge e$. It is above or equal to $L$ automatically for $u\le36$, and thereafter precisely when $K(u,L)\le0$. Thus it occurs for $e\le u\le c$. It starts on $x=0$, ends on $y=0$, and otherwise lies strictly inside the quadrant.

These are simple arcs because $u$ is their parameter. Reflecting the first arc across $y=0$ gives a circle on the right, and reflecting that circle across $x=0$ gives a disjoint one on the left. The four copies of the second arc join cyclically into one circle. The strict separator $D=10u$ precludes intersections between the two types. This exhausts the plane. In the open quadrants the coordinate change is a local diffeomorphism and $K_D\ne0$ at the roots. At an axis endpoint the restriction of $K$ to that axis has a simple zero by the displayed factorizations and the nonzero derivative of $u$ there. Consequently zero is a regular value of the determinant.

## Counting the images

Use $v=D/u>0$, $r=v+78$, $Y=4000r^2+323^2 v^2$. For the stated source we need
```math
y=\frac{323v}{20r},\qquad x(ru-1404)=2vu.
```
Since $36x^2=u(u-v)$, the following equations are necessary:
```math
Q=400r^2[u^2-(36+v)u]+36Y=0,\qquad
T=(u-v)(ru-1404)^2-144v^2u=0.
```
Here $Q$ uses $u=x^2+y^2+10$ and $T$ squares the horizontal equation. Define
```math
A=400v^3-33129v^2+2932800v-2433600,\qquad
M=36v(108329v^2+1232400v+71791200).
```
Polynomial division gives
```math
400rT=(ru+36v)Q+36(Ar u-M).
```
Define the septic $P$ by
```math
-351P=400M^2-400(36+v)MAr+36YA^2.
```
Thus any image requires $Aru=M$ and $P(v)=0$. Conversely at any positive root of $P$, $M>0$ so $A\ne0$. Set $u=M/(Ar)$. Then $A^2Q=-351P=0$, hence $Q=T=0$. The equation $Q=0$ forces $u>0$ since $Y>0$. Now $T=0$ forces $ru-1404\ne0$. Take $x=2vu/(ru-1404)$ and $y$ as above. By $T$, $36x^2=u(u-v)$, and by $Q$, $u=x^2+y^2+10$. Therefore $D=uv$ and both unsquared source equations hold. This is a bijection with the positive roots, with no sign choice left over.

The signs of $P$ at
```math
2,\quad 11/4,\quad 3,\quad 8,\quad 20,\quad 25,\quad 34,\quad 55
```
are $-,+,-,+,-,+,-,+$. The seven open intervals therefore give seven distinct roots, exhausting the degree.

Finally $K(u,uv)/u$ equals
```math
(v^3-11856v+24336)u^2+(5928v^2+206856v)u-2190240v.
```
After substituting $u=M/(Ar)$ and multiplying by $(Ar)^2$, call this polynomial $S$. The integer coefficient lists in `certificate.json` give $\ell P+h_0 S=\texttt{den}>0$ (keys `l`, `h`, `den`, coefficients constant first). Thus the determinant is nonzero at every image. No numerical root finder or tolerance enters the proof.

## Persistence

Allow the two strengths, common positive core, separation, common exponent near 1 and source to vary. On each fixed compact disk the map and its derivatives depend smoothly on the parameters. Uniformly in a small bounded neighborhood, with $h$ bounded away from zero, $F(z)-z=O(|z|^{-h})$ and $DF-I=O(|z|^{-h-1})$ at infinity by differentiating each softened term. So all images of nearby sources and all criticals stay in a fixed disk. The inverse function theorem with parameters gives one nearby image per original image, and compactness of the remainder excludes others. Likewise take disjoint small tubular neighborhoods of the three smooth compact circles, with normal given by the normalized determinant gradient. In normal coordinates the determinant has strictly positive normal derivative on each sufficiently thin closed tube, and opposite signs at the two faces, by compactness. Both properties persist for small parameter changes. Each perturbed zero set is then one smooth graph over its circle by monotonicity, intermediate values and the implicit function theorem. Off the tubes the determinant is bounded away from zero on the remaining compact set. This proves persistence, also allowing nonsymmetric strengths.

## Sharpness at exponent one and an additional upper bound

Here is a separate paper proof. **Among all such binaries with $`h=1`$, seven is the exact maximum**, even allowing unequal positive cores and strengths, and even counting distinct images of a critical source. More generally, consider two distinct centres $`(\pm a,0)`$ with $`a>0`$, cores $`c_1,c_2>0`$, and strengths $`m_1,m_2>0`$. Let the powers on the squared softened distances be $`p_1/q_1,p_2/q_2`$ with all four integers positive (so $`h_i=2p_i/q_i-1`$ in the paper's convention). Then the number of images of any source is at most
```math
(2p_1+q_1)(2p_2+q_2)-2p_1p_2.
```
For $p_i=q_i=1$ this is $9-2=7$, attained above. We prove no sharpness for other powers.

Let the two positive coefficients multiplying the displacement vectors in the map be $l=m_1/((x-a)^2+y^2+c_1^2)^{p_1/q_1}$ and $n=m_2/((x+a)^2+y^2+c_2^2)^{p_2/q_2}$. With $t=1+l+n$, the source $(B,C)$ determines
```math
x=(B+a(l-n))/t,\qquad y=C/t.
```
Thus images inject into the common zeros in $\mathbb C^2$ of
```math
\begin{aligned}
f &=l^{q_1}\big[(B-a-2an)^2+C^2+c_1^2 t^2\big]^{p_1}-m_1^{q_1}t^{2p_1},\\
g &=n^{q_2}\big[(B+a+2al)^2+C^2+c_2^2 t^2\big]^{p_2}-m_2^{q_2}t^{2p_2}.
\end{aligned}
```
They have degrees $d=2p_1+q_1$ and $e=2p_2+q_2$. Their highest homogeneous parts are coprime. Indeed at any putative common nonzero zero, neither $l$ nor $n$ can vanish since the cores are positive. We would need
$2an=\pm i c_1(l+n)$ and $2al=\pm i c_2(l+n)$. These force $l+n\ne0$ and $2a$ purely imaginary, impossible. A common nonconstant homogeneous factor in two variables over $\mathbb C$ would have a linear factor.

On the line $t=0$ the two bracketed expressions coincide with $(B-a-2an)^2+C^2$. When $C\ne0$ there are two distinct common zeros on this line, with $f,g$ vanishing to orders at least $p_1,p_2$ at each. When $C=0$ there is one such zero with orders at least $2p_1,2p_2$ since each bracket is a sum of squares of affine forms vanishing there, and the subtracted terms have the indicated orders. No image has $t=0$.

For completeness the needed Bézout bound with these orders follows by polynomial dimension counting. Let $E_j$ be the complex polynomials in $l,n$ of degree at most $j$, dimension $(j+1)(j+2)/2$ for $j\ge0$. Take any finite selection of image points in coefficient coordinates, plus the indicated points on $t=0$. At each selected point let $r,s$ be the stated lower bounds on the vanishing orders of $f,g$, using $1,1$ for an image. In the quotient by the $(r+s-1)$-st power of that point's maximal ideal, polynomials are just Taylor polynomials of degree $\le r+s-2$. Further quotienting by $f,g$ leaves dimension at least
```math
\binom{r+s}{2}-\binom{s}{2}-\binom{r}{2}=rs,
```
since only multipliers of degrees through $s-2,r-2$, respectively, in translated coordinates can contribute. The map from $E_j$ to the product of all these local quotients is onto for large $j$ by the Chinese remainder theorem (powers of distinct maximal ideals are comaximal, and the product is finite dimensional). Its kernel contains $fE_{j-d}+gE_{j-e}$, whose summands intersect in $fgE_{j-d-e}$ by coprimality. Thus the sum of the $rs$ is bounded above by
```math
\dim E_j-\dim E_{j-d}-\dim E_{j-e}+\dim E_{j-d-e}=de.
```
The points on $t=0$ consume at least $2p_1p_2$ of this bound. This proves the claim for every finite selection and hence for all images. For coincident centres and $h=1$ the map is a positive scalar times the position vector relative to the centre. The central source gives one image and otherwise a scalar equation on the source ray has degree at most five after clearing the two positive denominators, with leading term of degree five. This also covers zero separation for the sharp $h=1$ assertion.
