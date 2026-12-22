# The distance at length 29 over the field of nine elements

**Theorem.** A four-dimensional linear code over $K=\mathbb F_9$ of length 29 has minimum distance at most 23. The bound is attained. The minimum length for dimension four and distance 24 is 30.

[An accompanying Lean proof](lean/faithfulness.md) verifies the theorem, including the construction. Sections 1–5 give a paper proof of the upper bound on distance. Section 6 verifies attainability. Section 7 gives a second, computational proof of the upper bound. In fact the computation proves a stronger planar statement than the paper argument needs.

## 1. Columns and projections

Assume there is a generator matrix with 29 columns and minimum distance at least 24. Every hyperplane of $K^4$ contains at most five columns, counting multiplicities and including any zero columns. Indeed the hyperplane is the kernel of a nonzero message, and the corresponding word has at most five zeros.

In the projective notation below points, lines and planes correspond to vector subspaces of dimensions 1, 2 and 3. A space of vector dimension $s$ has $(9^s-1)/8$ points, by grouping nonzero vectors into scalar classes. Hyperplanes through a fixed subspace are the points of the dual of the quotient. In particular through a vector 2-space there are ten hyperplanes, and every vector outside that 2-space lies in exactly one of them. Thus if the 2-space contains $b$ columns,
```math
29+9b\le 50.
```
So $b\le 2$. Every three columns are independent, which also excludes zeros and proportional pairs. Write $S$ for the 29 points in $\mathrm{PG}(3,9)$.

For $P\in S$, quotient by $P$. The other columns give 28 distinct points $T$ in $\mathrm{PG}(2,9)$ with at most four per line. The lines there correspond to planes through $P$. Call $P$ good if every line meets $T$ in one or four points. Such a $T$ is a unital. If every $P$ were good, each triple of $S$ would lie in a unique plane meeting $S$ in five points. Then $\binom{5}{3}$ would divide $\binom{29}{3}=3654$, a contradiction.

## 2. Local counts and a polynomial

For any such $T$ let $b_j$ count lines with $j$ points. Put $f=b_0$ and $k=28-b_1$. Counting lines, incidences and pairs gives
```math
\sum b_j=91,\qquad \sum j b_j=280,\qquad \sum \binom j2 b_j=378.
```
Here each point is on ten lines and each pair is on exactly one. Consequently
```math
b_2=3k-6f,\qquad b_3=8f-3k,\qquad b_4=63+k-3f.
```
Through a point of $T$ the sum of $4-j$ over the ten lines is $40-(28+9)=3$. Hence a point is on at most one tangent or 2-secant in total. It follows that $b_1+2b_2\le28$, giving
```math
2f\le k\le 12f/5.\qquad\text{(1)}
```
In particular $f=0$ is equivalent to goodness.

For a choice of representative vectors $v$ for $T$, consider on the dual plane the homogeneous polynomial
```math
H(x)=\sum_{v\in T} x(v)^8.
```
Its values on projective points are well defined, since nonzero elements have eighth power one. On the dual point of a $j$-secant it is $28-j=1-j$ in characteristic three. Thus the numbers of $+1$ and $-1$ values are
```math
p=f+b_3=9f-3k,\qquad m=b_2=3k-6f.\qquad\text{(2)}
```
The support size is $3f$, and $p>m$ when $f>0$ by (1). The sum of $H$ over any dual line is zero in $K$. For each summand its restriction is either identically zero or one at nine points and zero at one.

## 3. Small support

We show that **every bad point has $`f\ge7`$**. Suppose $`0<3f\le18`$. No line of the dual plane contains exactly one support point, by the zero line sums. Some line $L$ contains at least three. Indeed a support point needs company on all ten lines through it, so there are at least eleven support points. If no line contained three, every pair would have opposite signs, impossible.

Take $L$ as the line at infinity. The affine support size $W$ is at most 15. There is an empty affine line. If $L$ is entirely supported, $W\le8$ and any parallel class works. Otherwise choose a direction off the support on $L$. Each of its nine affine lines meeting the support needs at least two support points, so at least one is empty. Also $W>0$, since a line other than $L$ through a supported point of $L$ needs another supported point.

Choose coordinates making those parallels $X=c$. If exactly $t$ of them are occupied, $1\le t\le8$. Dehomogenizing $H$ gives a polynomial of total degree at most eight. On each unoccupied line its restriction in $Y$ is zero at all nine field elements, hence is the zero polynomial. Dividing out all $9-t$ distinct factors $X-c$ leaves a polynomial of total degree at most $t-1$. On each occupied line it has at most $t-1$ zeros. Thus
```math
15\ge W\ge t(10-t).
```
For $2\le t\le8$ the right side is at least 16. Hence $t=1$.

The support now lies in the union of two lines, $L$ and the projective completion $M$ of that occupied line. Take a supported point of $L$ outside $M$. Each of the other nine lines through it must meet $M$ in a supported point of opposite sign. This accounts for all nine points of $M$ outside $L$. Interchanging the roles of the lines gives the other nine, all of the first sign. There is no room for the intersection point. This contradicts $p>m$.

## 4. Global moments

Let $a_i$ be the numbers of planes containing $i$ members of $S$. Counting all planes, incidences, pairs with a plane, and triples with a plane gives
```math
\sum a_i=820,\quad \sum i a_i=29\cdot91=2639,\quad
\sum \binom i2 a_i=10\binom{29}2=4060,\quad
\sum \binom i3 a_i=3654.
```
Use coefficients $10,-6,3,-1$ in that order. This gives
```math
10a_0+4a_1+a_2=892.
```
With $F=\sum_{P\in S} f_P$ and $D=\sum_{P\in S} k_P$ we have $a_1=F$ and $2a_2=812-D$ by the definitions of $f,k$. Thus
```math
10a_0=486-4F+D/2\le486-14F/5.\qquad\text{(3)}
```
It follows that $F\le173$. By Section 3 at most 24 points are bad. At least five are good.

## 5. Five good points are impossible

Use the homogeneous polynomial on the four-dimensional message space
```math
G(x)=\sum_{v\in S} x(v)^8.
```
For each good $P$ its restriction to $x(P)=0$ vanishes. More generally its restriction there is exactly the polynomial of Section 2 in quotient coordinates. Functional vanishing on any such hyperplane is polynomial vanishing, by choosing linear coordinates on it and applying the univariate root bound in one variable at a time. Every individual degree is less than nine. The polynomial $G$ is nonzero by the triple contradiction in Section 1 and (2).

In *any* linear coordinates each monomial of $G$ comes from a product of two variables and two cubes of variables, repetitions allowed. Indeed the eighth power of a linear form is its square times the square of its cube, and cubing is additive.

**First suppose four good points are independent.** Use their evaluations as coordinates $x_1,\ldots,x_4$. Vanishing on the coordinate hyperplanes forces every monomial to contain all four variables. Thus
```math
G=x_1x_2x_3x_4\sum_{i<j} c_{ij} x_i^2 x_j^2.
```
A fifth good point gives a vanishing hyperplane, which after relabeling has equation $x_1=a x_2+b x_3+c x_4$ with $ab\ne0$. This uses independence of every triple. The leading product remains a nonzero polynomial under substitution, so the sum must vanish. Its coefficients of $x_2^4$ and $x_3^4$ give $c_{12}=c_{13}=0$. The coefficient of $x_2 x_3 x_4^2$ then gives $2ab c_{14}=0$. The three remaining monomials are distinct, giving $G=0$, impossible.

**Otherwise all good points are coplanar.** There are exactly five since a plane holds at most five. Take three as the first three basis vectors and complete to a basis. Write the dual coordinates as $x,y,z,u$. Every monomial contains $xyz$. Its only possible terms involving $u$ are
```math
xyz\,\big[u(Ay^2z^2+Bx^2z^2+Cx^2y^2)+u^3(D'x^2+Ey^2+Jz^2)\big].
```
A fourth good point gives $x=ay+bz$ with $ab\ne0$. Both parenthesized coefficients must vanish after substitution. In the first use $z^4$ and $y^4$ to obtain $B=C=0$, then $A=0$. In the second use $yz$ to get $D'=0$, then $E=J=0$. Thus $G$ is independent of $u$.

For each of the 24 points outside that plane the restriction $x(P)=0$ (evaluation at $P$) amounts to solving for $u$ as a linear form in $x,y,z$. Hence these 24 restrictions have identical sign counts. By (2) they have the same $f,k$. Now $7\le f\le173/24$, so $f=7$ and (1) gives $14\le k\le16$. Equation (3) gives
```math
10a_0=12k-186,
```
which is negative or equal to six. This finishes the upper bound without a search.

## 6. Attainment

The rows in [the certificate](cert/generator.txt) give a generator over $K=\mathbb F_3[i]/(i^2+1)$, with digit $a+3b$ denoting $a+bi$, $`0\le a,b<3`$. This is the quasi-cyclic construction listed by [Grassl](https://www.codetables.de/BKLC/BKLC.php?q=9&n=29&k=4), using $w=2+i$, truncated to 30 columns. Only the explicit entries are needed. The independent checker [code.py](check/code.py) tests all $9^4-1$ nonzero coefficient vectors. The minimum weights of the first 29 and all 30 coordinates are 23 and 24 respectively. Positivity proves rank four, and linearity identifies minimum nonzero weight with minimum distance. A shorter code of distance at least 24 could be zero-extended to length 29. This gives both equalities.

## 7. Independent exhaustive route

We certify that every 28-point subset of $\mathrm{PG}(2,9)$ with line intersections at most four is a unital. This implies the upper bound already by Section 1. It uses no lifting search and does not classify unitals up to equivalence.

Here is a weaker, purely counting alternative to Section 3 for this computation. Suppose $f>0$. At a positive dual point, on each of the ten lines count other positives once and negatives twice. The count is $2\bmod 3$ by the line sum, hence at least two. Thus $p-1+2m\ge20$, i.e. $k\ge f+7$. By (1), $f\ge5$. If $f=5$, $k=12$, $p=9$, $m=6$ and equality holds. Every pair of positive points then lies on a line with precisely one further positive and no negatives. If no three of the five dual points of empty lines are collinear, their ten pairs must be completed by the four other positives. Each can complete at most two pairs, since pairs completed by the same point are disjoint. This is impossible.

Therefore we need only the following two cases. In dual coordinates any invertible linear change is allowed, since the inverse transpose on primal points preserves incidence.

* If three empty lines concur, take those dual points to $e_1,e_2,e_1+e_2$. No fourth empty line passes through that intersection, since the other six lines could hold only 24 points. Take a fourth dual point to $e_3$. This normalization is possible by scaling representatives of the first two to sum to the third and extending the basis. A fifth takes the form $(a,b,1)$ with $(a,b)\ne(0,0)$. A common scaling of the first two coordinates leaves ten possibilities, $(1,b,1)$ and $(0,1,1)$.
* Otherwise there are at least six empty lines, no three concurrent. Choose six. Any four dual points give a frame, normalized to $e_1,e_2,e_3,(1,1,1)$ by scaling basis vectors. The other two run through all unordered distinct frame extensions with no collinear triple. The independent verifier enumerates these directly. It checks coverage from the supplied cases by coordinate swaps, $(x,y,z)\mapsto(x,x-y,x-z)$ (swapping $e_1$ and the all-ones point), and division coordinatewise by either extra point, taking it to the all-ones point. These are invertible. It suffices that the closure covers every extension, regardless of redundancy.

In each case remove the union of the displayed empty lines. The certificate partitions what remains into rows along lines of a pencil. The verifier checks the partition, including that each row line contains no point of another row. A solution selects at most four per row. The certificate and traversal are specified in [CHECKS.md](CHECKS.md). The standalone checker verifies every possible selection fails. Since no further assumptions were made on the remaining lines, this proves the planar claim.
