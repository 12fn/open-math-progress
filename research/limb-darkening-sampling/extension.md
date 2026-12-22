# Which conditions cost the most volume?

> **Status — written by an AI referee and checked by one more AI session.** Claude Opus derived these results and ran Monte Carlo checks. The AI session building this page checked the algebra, found a shorter way to count the extra volume and wrote an [independent exact check](checks/extension.py). No human review. No Lean proof for this page.

Use $`a=c_2,\ b=-3c_3/4,\ c=2c_4`$ and $`q(x)=a-2bx+cx^2`$ from the [main proof](proof.md). The physical volume is $`D/9`$ and Eq. (28) keeps $`A/9`$. All volumes below are in the original coefficients. Planar boundaries have zero volume.

## The 5.18% excluded by Eq. (28)

**F excludes 2.39%.** For $`c\le0`$ and $`b>0`$, the minimum of the slope is $`m=q(1)`$. Write $`z=-c`$. Then $`r=c_2+c_3+c_4=m+2b/3+z/2`$. The variables $`m,b,z`$ are positive apart from boundaries, with $`r<1`$. The absolute determinant back to the original coefficients is $`2/3`$. The tetrahedron therefore has volume

```math
\frac23\cdot\frac{1}{6(2/3)(1/2)}=\frac13.
```

That is $`3/D`$ of the physical region. Equivalently, in the endpoint simplex of the main proof, $`c\le0`$ means $`\alpha/(\alpha+\beta)\le1/4`$. At fixed sum this takes a quarter of the available interval.

**G excludes a further 2.79%.** The remaining loss, with $`c_4>0`$, is $`1-(A+3)/D`$ of the original region. Changing F alone thus keeps $`(D-3)/D\approx97.6092\%`$. Changing G alone keeps $`(A+3)/D\approx97.2118\%`$, since for $`c_4<0`$ the right side of G is negative and C already gives $`c_2>0`$. Here G is read as the quotient in the paper. Multiplying by a negative denominator would reverse the inequality.

## Dropping the curvature condition

Keep I and II. The extra triples have $`B=-b\ge0`$. If $`c\ge0`$, the slope $`q`$ is increasing or constant. If $`c<0`$, it is concave. Either way, positivity at the two endpoints suffices. Take $`u=q(0)=a`$ and $`v=q(1)=a+2B+c`$. The extra region is one tetrahedron,

```math
 u,v,B>0,\qquad r=\frac{u+v}{2}+\frac B3<1.
```

The absolute determinant from $`(u,v,B)`$ to $`(a,b,c)`$ is one. Thus the added volume is $`(2/3)/(6\cdot(1/2)^2\cdot(1/3))=4/3`$.

The referee split this tetrahedron into three. In each row the coordinates are nonnegative and the determinant to $`(a,b,c)`$ has magnitude one. The last column includes the factor $`2/3`$.

| Range | Coordinates | $`r`$ | Volume |
|---|---|---|---|
| $`c\ge-B`$ | $`u,B,d=c+B`$ | $`u+5B/6+d/2`$ | $`4/15`$ |
| $`-2B\le c<-B`$ | $`u,s=-c-B,t=2B+c`$ | $`u+s/3+5t/6`$ | $`2/5`$ |
| $`c<-2B`$ | $`v,B,s=-c-2B`$ | $`v+B/3+s/2`$ | $`2/3`$ |

The independent program intersects the bounding planes in $`(c_2,c_3,c_4)`$ and computes the five tetrahedron volumes from their vertices. It also uses the main rational integral bounds to check the percentages.

**With only I and II the volume is $`D/9+4/3=15.275583661\ldots`$.** Of this larger set, III keeps $`D/(D+12)\approx91.2715\%`$ and modified A to G keep $`A/(D+12)\approx86.5445\%`$.

## Shorter volume formulas

Put $`\phi=\arctan\sqrt2`$. Since $`\pi/4<\phi<\pi/2`$, the tangent double-angle formula gives $`\arctan(2\sqrt2)=\pi-2\phi`$. Substitution in $`J`$ gives $`J(1)=27\sqrt2\,\phi+18`$ and $`J(0)=-27\sqrt2(\pi-2\phi)-12`$. Hence

```math
 D=42+27\sqrt2(\pi-\phi),\qquad
 A=12+27\sqrt2(3\pi/2-2\phi).
```
