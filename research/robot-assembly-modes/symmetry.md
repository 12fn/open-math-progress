# Equal legs and equal sides on a regular pin polygon

This concerns the hinged platform of [the main theorem](proof.md). A rigid regular platform has extra constraints and is treated separately.

**Theorem 3.** Put the pins on a regular n-gon in cyclic order, give all spokes the same nonzero length and give all platform sides the same nonzero length. For generic values of the two length ratios to the pin circumradius, the number of complex configurations is
```math
2^{n+1}-2(n+1).
```
All are simple. The same holds for a regular star traversal using any primitive n-th root. As always, labels are retained. No assertion about separation on this special locus is required.

Scale the pin circumradius to one. In isotropic coordinates write $`a_i=\omega^{i-1}`$, $`b_i=a_i^{-1}`$, with $`\omega`$ a primitive n-th root. Use common squared spoke length r and squared side length t. In this proof the moving coordinates are denoted by $`(x_i,y_i)`$ in the isotropic system, so
```math
y_i=L_i(x_i)=b_i+\frac{r}{x_i-a_i}.
```
For nonzero r this identifies the compactified circle with a projective line. The torus excludes $`x_i=a_i,\infty`$. With $`j=i+1`$ the cleared equations are
```math
(x_i-x_j)\left[B_i(x_i-a_i)(x_j-a_j)+r(x_j-a_j)-r(x_i-a_i)\right]
                       -t(x_i-a_i)(x_j-a_j)=0,\qquad\text{(9)}
```
where $`B_i=b_i-b_j`$. As before, take bidegree (2,2) closures. We first fix sufficiently small positive r, then take t near zero.

## 1. The fiber over t = 0

Each edge is a choice of two graphs of projective isomorphisms. Call the choices X (same x) and Y (same y, hence $`x_j=L_j^{-1}L_i(x_i)`$). The words with all steps X or all Y give the two diagonal families, parametrized respectively by a common x or a common y. These families are disjoint for small nonzero r. Indeed simultaneous membership with finite coordinates gives a point at squared distance r from all the pins. Subtracting the distance equations for three noncollinear pins forces the circumcenter and $`r=1`$. A common infinite x gives distinct $`b_i`$, and a common infinite y gives distinct $`a_i`$. A word with just one step of one type also lies in a diagonal family, by traversing the other $`n-1`$ edges.

We claim that every word with at least two steps of each type gives exactly two simple solutions off the diagonals, with no common solutions between such words. The return map in x is fractional linear. To analyze it, start just after a Y step followed by X. Follow the X run, then the next Y run from index h to index k. If the x input at h stays away from $`a_h`$, the common y along this Y run tends to $`b_h`$ as r tends to zero. At every subsequent index l in the run,
```math
x_l=a_l+\frac{r}{b_h+r/(x_h-a_h)-b_l}\longrightarrow a_l.
```
These expressions are analytic even at $`r=0`$ in the stated neighborhood. The index at the start of the X run differs from h since the word is mixed. Thus starting x near the pin abscissa at the start of that X run, one can compose the formulas around the cycle. The return map at $`r=0`$ is constant there, equal to that starting pin abscissa. It has a simple fixed point, which persists analytically. Traversing backwards gives a second such orbit. At the same starting site, its limiting x is $`a_h`$, since the next Y step in forward order starts at h. The limits differ. A projective isomorphism with a simple fixed point is not identity and has only two fixed points counted with multiplicity. This exhausts the word.

More explicitly, in the forward orbit the limiting x at any site is the a-coordinate of the destination of the most recently traversed Y edge, and limiting y is the b-coordinate of the destination of the most recently traversed X edge. The first assertion follows from the run formulas, the second from them and $`L_l`$ on each X step (there x stays away from $`a_l`$). The backward orbit has the same description in reverse traversal. For nonzero small r both coordinates stay finite throughout by these formulas. Every Y step changes the limiting x because there is another Y step, and every X step changes the limiting y for the same reason. Thus no step belongs to both graphs. The two fixed points give simple solutions of the full system by local successive substitution, as in §5 of the main proof. The number off the diagonals is therefore
```math
2(2^n-2-2n).\qquad\text{(10)}
```

## 2. Leaving the common-x diagonal

Write $`A_i=a_i-a_j`$ and put
```math
Q_i(x)=(x-a_i)(x-a_j),\qquad
D_i(x)=B_i Q_i(x)+r A_i=B_i(Q_i(x)-r a_i a_j).
```
The $`D_i`$ have simple roots and no two have a common root for small positive r. At zero the roots are the adjacent pins. At a shared pin $`a_i`$, the derivatives of the two nearby roots in r are
$`a_i a_{i+1}/(a_i-a_{i+1})`$ and $`a_{i-1}a_i/(a_i-a_{i-1})`$, distinct since $`\omega\ne-1`$. This proves the assertion, including $`n=3`$.

At finite common x with every $`D_i(x)\ne0`$, (9) solves locally for the next x near the identity, with first derivative $`-Q_i(x)/D_i(x)`$ in t. The return minus the input, divided by t, is analytic with value at zero
```math
-S(x)=-\sum_i \frac{Q_i(x)}{D_i(x)}.\qquad\text{(11)}
```
At a root of just one $`D_i`$, solve the other $`n-1`$ steps starting at site j. Substitute into edge i. The residual vanishes identically in the initial variable at $`t=0`$, and after division by t its value at this root is $`-Q_i(x)\ne0`$, because both $`x_i-x_j`$ and the bracket in (9) vanish there. Thus no solutions approach such a point as $`t\to0`$ through nonzero t.

We count the zeros of (11). Set $`P(x)=\prod_i(Q_i(x)-r a_i a_j)`$ and $`U(x)=P(x)S(x)`$. We have $`\sum 1/B_i=0`$, so
```math
U(x)=r\sum_i\frac{a_i a_j}{B_i}\prod_{k\ne i}(Q_k(x)-r a_k a_{k+1}).
```
It has degree at most $`2n-2`$. Rotation gives $`P(\omega x)=P(x)`$ and $`S(\omega x)=\omega S(x)`$, so $`U(x)=x(c_0+c_1 x^n)`$. Both coefficients are nonzero for small nonzero r. Indeed
```math
\lim_{r\to0}\frac{U(x)}r=(x^n-1)^2
                   \sum_i\frac{a_i a_j}{B_i Q_i(x)}.
```
The sum on the right has only simple poles and has a nonzero residue at 1. The residue is
```math
\frac{1}{1-\omega^{-1}}
\left(\frac{\omega}{1-\omega}
             +\frac{\omega^{-2}}{1-\omega^{-1}}\right)
=\frac{\omega-\omega^{-1}}{(1-\omega^{-1})(1-\omega)}\ne0.
```
Hence the displayed limit polynomial has a simple zero at 1, forcing both coefficients in its two-term form to be nonzero.

Consequently there are exactly $`n+1`$ simple finite zeros. None is a pole by the disjointness and noncancellation just proved. None equals $`a_i`$ for small r since
```math
S(a_i)\longrightarrow -1/B_{i-1}-1/B_i\ne0
```
(the two incident terms vanish and all others tend to their constants). These zeros yield $`n+1`$ distinct simple torus solutions by the implicit function theorem for the divided return. All other finite points of the diagonal have been excluded as limits.

## 3. The corner and completeness

The point $`x=\infty`$ of this diagonal needs a local order check. In $`u_i=1/x_i`$, near all zeros, (9) becomes
```math
(u_j-u_i)\big[B_i(1-a_i u_i)(1-a_j u_j)
             +r u_i(1-a_j u_j)-r u_j(1-a_i u_i)\big]
            -t u_i u_j(1-a_i u_i)(1-a_j u_j)=0.
```
Each output is an analytic function of the input with derivative 1 at zero. In the rotating coordinates $`v_i=a_i u_i`$ all steps are a single germ $`f`$ fixing zero with derivative $`\omega`$, by cyclic symmetry (or substitution). The return at site 1 is $`g=f^{\circ n}`$, tangent to identity. If $`g(v)-v`$ has first nonzero coefficient at degree m, comparison of degree m in $`g\circ f=f\circ g`$ gives $`\omega^m=\omega`$. Hence $`g(v)-v`$ is always divisible by $`v^{n+1}`$, also when identically zero. It vanishes identically at $`t=0`$, so the joint analytic series is divisible by $`t v^{n+1}`$.

The coefficient of t in $`g(v)-v`$ is $`v^2 S(1/v)`$, by (11) and the reciprocal change at site 1. This has exact order $`n+1`$ by $`\deg U=n+1,\deg P=2n`$. Hence the remaining analytic factor is a unit at $`(v,t)=(0,0)`$. For small nonzero t the only nearby solution is the corner itself, of length $`n+1`$. Interchanging x and y replaces $`\omega`$ by $`\omega^{-1}`$. The other diagonal therefore contributes $`n+1`$ simple torus points and the other corner of length $`n+1`$.

The compact space $`(\mathbb P^1)^n`$ prevents additional solutions for all sufficiently small nonzero t. Otherwise a sequence tending to zero would have a limiting solution of the special fiber outside the local descriptions, which cover that fiber. Thus (10) plus $`2(n+1)`$ simple torus points gives exactly the asserted number. Including both corner lengths recovers $`2^{n+1}`$.

Finally, the condition of having exactly the stated number of distinct torus points, all simple, is constructible in $`(r,t)`$ by elimination (test existence of that many distinct points, absence of one more, and nonsingularity). We obtained it for every sufficiently small positive r and all sufficiently small positive t depending on r. This is Zariski dense by testing polynomials first in t and then in r. A dense constructible set in the irreducible parameter plane contains a nonempty Zariski open. This proves Theorem 3.

## 4. The exceptional projection of the symmetric square

**Proposition.** On the generic two-parameter locus of Theorem 3 the numbers of distinct values of s for n from 3 to 8 are respectively 8, 12, 52, 114, 240 and 494. Only at n = 4 in this list does separation fail. No extrapolation to larger n is needed for Theorem 3.

First, for four pins there are eight solutions with $`X_1=X_3`$. The common point is one of the two intersections of the opposite spoke circles. For each point, $`X_2`$ and $`X_4`$ each have two independent choices by circle intersection with prescribed squared distance t from it. Indeed in Cartesian coordinates the common point is $`(0,\pm\sqrt{r-1})`$, so the centers for each intersection are nonisotropically separated for generic r, and t is generic. These eight solutions give at most two s values. Another eight have $`X_2=X_4`$, giving at most four s values since for each common point $`X_1`$ has just two choices. The sets are disjoint generically since having both coincidences would prescribe t from r up to finitely many choices. At most six solutions remain, so there are at most twelve values in total.

Here is an exact lower bound proof, also showing separation for the other sizes stated. [verify_symmetric.py](verify_symmetric.py) runs the path resultants of [CHECKS.md](CHECKS.md) at the specified primitive n-th roots in characteristic 65521 with $`(r,t)=(37,86)`$. See [the output](symmetric-checks.txt). It finds order $`n+1`$ at each end of the degree-$`2^{n+1}`$ binary return polynomial R and checks the path endpoint gcds. Its reported torus length uses the determinant argument in CHECKS.md, which works with arbitrary root multiplicities. In particular at four it counts **length**, without deriving simplicity from the projected roots. The number of distinct s values is computed by subtracting the degree of the gcd with the derivative from the degree of the projected norm. All degrees are smaller than the characteristic.

To justify passage to characteristic zero, keep R as a binary form of the full nominal degree in the first spoke parameter $`z_1=x_1-a_1`$. Its coefficients are in $`\mathbb Z[\omega,r,t]`$. The two successive eliminations of interest are R and its homogeneous resultant with
```math
(b_1-b_2) z_1^2+
((a_1-a_2)(b_1-b_2)+r-S) z_1+(a_1-a_2)r.
```
Denote the latter polynomial in S by E. Leading and trailing zero coefficients of R at specialization only supply **nonzero constants** in E, by the product formula (the quadratic has nonzero endpoint coefficients). Thus the trimmed computation gives E up to a unit after specialization.

Over generic r,t, an edge graph (9) has no vertical fiber. For a fixed finite moving point its two output circles can coincide only if $`r=t`$, and at either compactification endpoint the edge restricts to a nonzero binary form by (2). Inducting on the path resultants, for each fixed initial point they are nonzero forms whose projective roots are precisely the reachable endpoints, by the product formula with multiplicity. Therefore R vanishes precisely at initial points of closed paths. Theorem 3 and its proof give generically no partial boundary solutions (absence is constructible by the same argument used for simplicity). Hence the finite roots of E are exactly the desired s values. R and E are nonzero.

Finally specialization cannot increase the number of distinct finite roots of a nonzero polynomial when its reduction stays nonzero. To see this, homogenize E to its generic degree. If it has at most k distinct roots over the generic field's algebraic closure, its projective coefficient point lies in the union, over partitions of that degree into at most k positive parts, of images of tuples of linear forms raised to these powers and multiplied. Each image is closed over the base ring by projectivity, so the nonzero reduction also lies there. Homogenization may move a root to infinity, which cannot increase the finite count. This projective argument suffices without any choice of integral coordinates for the roots. The primitive roots in the code define valid specializations since the characteristic does not divide n. The modular distinct counts are thus lower bounds, matching the upper bounds from Theorem 3 and the square argument.

**Nine, ten and eleven pins.** The same argument applies to [regular_pins.cpp](regular_pins.cpp), a separate program by the second referee. It works modulo a 60-bit prime $`p\equiv1\pmod{27720}`$ with values of r and t drawn at random. For n = 9, 10 and 11 it finds order $`n+1`$ at each end of R, and 1004, 2026 and 4072 distinct values of s ([output](regular-pins.txt)). These lower bounds equal the number $`2^{n+1}-2(n+1)`$ of modes in Theorem 3, so s separates the modes for these three sizes as well. The program also repeats n = 5 to 8.
