# Which scales generate a weaving pattern?

**Source and convention (citation).** Mircea Draghicescu, [*3D Weaving Patterns and Modular Kirigami*](https://archive.bridgesmathart.org/2024/bridges2024-259.pdf#page=2), Bridges 2024, pp. 259–266, unnumbered conjecture on p. 260.

> We conjecture that for any skew polygon $P$, if $C(P)$ then there exists a $k>1$ such that $P,k$ generates a weaving pattern.

Use the formal definition on p. 260. The polygon is nonplanar with nonzero edges, parallel edges of equal length, and disjoint supporting lines for nonconsecutive edges ($C(P)$). The line set includes all finite sequences of the allowed translations. Whenever two distinct lines meet, their generating edges must be adjacent. This tests all representations of the lines. Counting a line as intersecting itself under two copies of the very same edge would defeat even the identity translation.

**Result (hand proof throughout).** All integers $k>M$ work, with the sharp polygon-dependent $M$ below. For real $k>1$ the exceptional set is finite or countably infinite and dense. Both possibilities occur.

**Scope.** This is for the formal definition, which restricts which edges may meet but not where. The further statement on p. 260 that all crossings lie in $V(P,k)$ does not follow, and some integer pentagons violate it for every $k>1$ (see the last section). Here $V(P,k)$ is the set of all translated vertices $p_i+kG$, with $G$ as below. With that as an extra requirement the conjecture is false.

## Test one pair

Number vertices $p_i$ cyclically starting at zero and put $d_i=p_{i+1}-p_i$, $L_i=p_i+\mathbb R d_i$. The available translations are exactly $kG$ for $G=\sum_i\mathbb Z d_i$, since either sign of every step is allowed. Distinct copies of the same line are parallel. Fix nonconsecutive $i,j$ and form

```math
q:\mathbb R^3\to\mathbb R^3/\mathrm{span}_{\mathbb R}(d_i,d_j),\qquad
H=q(G),\qquad u=q(p_j-p_i).
```

Walking around the polygon shows $u\in H$, and $C(P)$ gives $u\ne0$. Some two copies have a common point exactly when

```math
u\in kH.\qquad\text{(1)}
```

Indeed subtract one translation from both lines. A meeting means $p_j-p_i-kg$ is a real linear combination of the two directions for some $g\in G$. Conversely such a combination supplies the two line parameters.

For parallel edges (1) gives coincidence. This too forces a forbidden meeting of **distinct** lines. A skew quadrilateral cannot have parallel opposite edges since the four vertices would be coplanar. In a cycle of length at least five, one of the neighbours of $i$ is not a neighbour of $j$ (otherwise the four edges form the whole cycle). Translate that neighbour with $i$. It crosses the common line and is forbidden relative to $j$. Consecutive edges cannot be collinear under $C(P)$, since the preceding edge would then meet a nonconsecutive edge. Thus (1) detects failure exactly, also under the distinct-line convention.

## Sharp integer bound

As a finitely generated torsion-free abelian group, $H$ has a $\mathbb Z$-basis by the structure theorem. In that basis define

```math
m_{ij}=\gcd(|u_1|,\ldots,|u_r|),\qquad M=\max_{i,j\ \mathrm{nonconsecutive}}m_{ij}.
```

Here $u_\ell$ are **integer group coordinates**. Real linear independence of the basis is unnecessary. Equation (1) holds for an integer $k>1$ exactly if $k\mid m_{ij}$. Thus the bad integers are precisely those $k>1$ dividing at least one $m_{ij}$. The bound is independent of basis, and $M$ itself fails whenever $M>1$.

An alternative explicit upper bound needs only rational linear relations. Extend $u$ to a basis over $\mathbb Q$ of the rational span of $H$, using the vectors $q(d_s)$. Let $D_{ij}$ be the least common multiple of the denominators of their first coordinates. In (1) the first coordinate of $u/k$ is $1/k$, hence $k\mid D_{ij}$ for bad integers from this pair. One can take $1+\max D_{ij}$ as a sufficient starting scale. This presupposes exact relations for the given input. For rational vertices, after clearing denominators, a nonparallel pair simply gives

```math
m_{ij}=\frac{|(d_i\times d_j)\cdot(p_j-p_i)|}
{\gcd_s |(d_i\times d_j)\cdot d_s|},
```

since the scalar triple product represents the quotient and the denominator generates the image. For a parallel pair use $x\mapsto d_i\times x$ and take an integer basis of the generated columns.

## Real scales

Put $`A=\{a\in\mathbb R:au\in H\}`$. This additive group contains 1 and embeds in $H$. It is countable. Exactly the reciprocals of its elements in $(0,1)$ fail for this pair. If the positive elements have infimum zero, arbitrarily small positive steps and their multiples meet every open interval, giving density. Otherwise the infimum is attained (two sufficiently close distinct approximants would have smaller positive difference). Division with remainder then gives $A=\alpha\mathbb Z$ for that least positive element. Since $1\in A$, necessarily $\alpha=1/m_{ij}$ by the integer test. The finite list is then $m_{ij}/s$ for $`1\le s<m_{ij}`$. Take the finite union over pairs. In particular almost every scale works, even in the dense case. For rational coordinates all quotient images can be put inside a scaled integer grid by the maps above, so only the finite case occurs.

## Examples and limits of the definition

Take the pentagon with vertices

```math
(0,0,0),\quad(1,0,0),\quad(1,0,t),\quad(1,1,t),\quad(0,b,1),\qquad t,b>1.
```

The first four are affinely independent. For pairs $02,03,13,14,24$ the signed triple products in the numerator above are respectively $t,bt-1,-t,-bt,1$. Thus $C(P)$ holds, with no parallel pair. At $b=2$ and integral $t\ge2$ the corresponding image groups are generated respectively by $1,1,t,2t,1$ (for $03$ use $t-1,t$). Hence $M=2t-1$ is unbounded even for five edges. At $t=b=2$ the bad real scales are $3/2,2,3$.

At $t=b=\sqrt2$, pair $02$ has height group $\mathbb Z+\mathbb Z t$ and $u$ of absolute height $t$. Its group $A$ contains $1$ and $1/t$, so cannot be cyclic. The bad scales are dense and unbounded. Yet all integers above one work here. In the same pair order the groups under the signed triple product have respective integer bases $(1,t)$, $(t-1,2-t)$, $(t,2-t)$, $(2)$ and $(1)$, by substitution in the five generators. The five offsets $t,1,-t,-2,1$ are all primitive in these bases.

## Crossings that are not translated vertices

The source describes its condition as one that ensures that "no pattern lines meet at some 'extraneous' intersection point" (p. 259), and says that "The set of intersection points of the lines in a weaving pattern L(P, k) is V(P, k)" (p. 260). The formal rule does not imply this.

**An integer pentagon (hand proof).** Take

```math
P=(0,0,0),\ (0,2,1),\ (0,0,2),\ (1,0,0),\ (1,1,0).
```

Its edges are $d_0=(0,2,1)$, $d_1=(0,-2,1)$, $d_2=(1,0,-2)$, $d_3=(0,1,0)$, $d_4=(-1,-1,0)$. They generate $\mathbb Z^3$, since $d_0-2d_3=(0,0,1)$ and $d_2+2(0,0,1)=(1,0,0)$. No two are parallel and the first three are independent. For the pairs $02,03,13,14,24$ the signed volumes $(d_i\times d_j)\cdot(p_j-p_i)$ are $-4,-1,-1,4,2$, so $C(P)$ holds. The contents are $4,1,1,4,2$. So $M=4$, and the scales $k>1$ that fail the formal rule are exactly $4/3,2,4$.

The line $L_0$ is $`\{(0,2r,r)\}`$. The line $L_1$ is given by $x=0$, $y+2z=4$. For an integer $s$, moving $L_1$ by $s$ pattern translations along $d_3$ gives $x=0$, $y+2z=4+sk$, and this line meets $L_0$ at

```math
X_s=\left(0,\ 2+\tfrac{sk}2,\ 1+\tfrac{sk}4\right).
```

The edges $0$ and $1$ are adjacent, so the formal rule allows this crossing. When is $X_s$ a translated vertex, that is, when is $X_s-p\in k\mathbb Z^3$ for a vertex $p$? Put $v=1/k\in(0,1)$.

* The last two vertices are excluded, since they would need $-v\in\mathbb Z$.
* $p=(0,0,0)$ needs $2v+s/2\in\mathbb Z$ and $v+s/4\in\mathbb Z$. For $s=1$ this gives $k=4/3$, for $s=2$ it gives $k=2$.
* $p=(0,2,1)$ needs $s/2,s/4\in\mathbb Z$, impossible for $s=1,2$.
* $p=(0,0,2)$ needs $2v+s/2\in\mathbb Z$ and $-v+s/4\in\mathbb Z$. For $s=1$ this gives $k=4$, for $s=2$ it gives $k=2$.

So $`X_1`$ is a translated vertex only for $`k\in\{4/3,4\}`$ and $`X_2`$ only for $`k=2`$. No scale satisfies both, and **for every real $`k>1`$ this polygon has a crossing outside $`V(P,k)`$**. In fact $`X_1`$ alone is enough: the two scales at which it is a translated vertex fail the formal rule. [pentagon.py](pentagon.py) repeats this computation exactly, over all real $`k>1`$.

**A sufficient condition (hand proof).** If, for each $i$, every element $`a\,d_i+b\,d_{i+1}`$ of $G$ has $`a\,d_i`$ in $G$, then all crossings allowed by the formal rule lie in $V(P,k)$ for every $k$. This includes all skew quadrilaterals. Indeed, after subtracting a translation, two lines from adjacent edges are $L_i$, which passes through $p_{i+1}$, and $L_{i+1}+kg$, which passes through $p_{i+1}+kg$, with $g\in G$. If they meet, then $`g=a\,d_i+b\,d_{i+1}`$ for real $a,b$ and they meet at $`p_{i+1}+k\,a\,d_i`$. For a skew quadrilateral $G$ is free on $d_i,d_{i+1},d_{i+2}$, so $a$ is an integer. In the pentagon $(0,1,0)=(d_0-d_1)/4$, which breaks the condition.

**An irrational example.** The spacing discussion on p. 260 can fail in a stronger way. In the example $t=b=\sqrt2$ above take any integer $k>1$. The line $L_1$ meets copies of $L_2$ at heights $t+k(\mathbb Z t+\mathbb Z)$ by translating along $d_1,d_4$. Thus even the crossings on one line can be dense. In fact $(1,0,t-k)$ is such a crossing but is no translated vertex. The group $G$ is generated by $(1,0,0),(0,0,t),(0,1,0),(0,b,1)$. Matching the first coordinate forces the original vertex to be $p_1,p_2$ or $p_3$. Matching the second forces the last generator's coefficient to vanish by irrationality and excludes $p_3$ since $k>1$ is integral. The remaining heights are in $k t\mathbb Z$ or $t+k t\mathbb Z$, neither containing $t-k$. So the formal condition does not imply that crossings are translated vertices, even for integer polygons. The paper's cube examples do have this property.

**Separate checks (exact computation).** [check.py](check.py) compares bounded translation enumeration with the group test for the integral pentagon at $t=b=2$, a skew quadrilateral and the paper's $H_1,H_2$ (pp. 262–263). It adds the pentagon above and a hexagon with a parallel pair of content 2. It checks all predicted failures and rational scales below eight with denominator at most four, allowing up to five steps in the enumeration. The contents of parallel pairs are computed by integer row reduction. Both of the paper's hexagons have only unit contents, including parallel pairs. The proof of the general statement uses no finite search.
