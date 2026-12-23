# Proofs

> **Status.** Written by an AI agent. Two AI referees (both Claude, in separate sessions) read every step and recomputed the numbers with their own programs. The coordinating AI session also read the proofs and confirmed all inequalities with its own exact program. No human has read it. Not in Lean.

**Which designs are covered here.** In this file every design is *binary* (no variety twice in a block) and *equireplicate* (each variety on 8 plots). The step to all block designs with 36 varieties and 48 blocks of 6 is in [all-block-designs.md](all-block-designs.md).

## 0. Setting

A *design* has 36 points (varieties) and 48 blocks of 6 distinct points, and every point lies in 8 blocks. It need not be resolvable unless we say so. $`N`$ is the $`36\times48`$ incidence matrix, $`K=NN^{T}`$, $`J`$ is the all-ones matrix, and

```math
X=K-7I-J .
```

The entry $`K_{xy}`$ is the *concurrence* of $`x`$ and $`y`$, the number of blocks containing both. $`X`$ is a symmetric integer matrix with zero diagonal, off-diagonal entries at least $`-1`$, and row sums $`6\cdot8-8-35=5`$. Its eigenvalues are 5, on the all-ones vector, and $`\lambda_1,\dots,\lambda_{35}`$. Since $`K`$ is positive semidefinite, $`\lambda_i\ge-7`$. The canonical efficiency factors are $`(41-\lambda_i)/48`$. A disconnected design has efficiency 0, so assume that the design is connected. Then $`\lambda_i<41`$.

Put $`\mu_i=41-\lambda_i`$, and for $`t\ge41`$

```math
F(t)=\mathrm{tr}\,(tI-X)^{-1}=\frac1{t-5}+\sum_i\frac1{t-\lambda_i}.
```

The A-value is $`A=35/\bigl(48\,(F(41)-\tfrac1{36})\bigr)`$. So a design is A-optimal exactly when it minimises $`F(41)`$. D-optimal means that $`\prod\mu_i`$ is largest. For $`0<p\le1`$, $`\Phi_p`$-optimal means that $`\sum\mu_i^{-p}`$ is smallest. Here $`p=1`$ is A, and $`p\to0`$ is D.

A *Sylvester design* is one for which $`X`$ is the adjacency matrix of the Sylvester graph, whose spectrum is $`5^1,2^{16},(-1)^{10},(-3)^9`$. Write $`F_S`$ for its $`F`$. The moments $`m_j=\mathrm{tr}\,X^j`$ for $`j=0,\dots,6`$ are 36, 0, 180, 0, 1620, 1440, 23220, and $`A=7007/8196=0.8549292337\dots`$.

A *parallel class* is a set of 6 disjoint blocks, which then cover the points. A block is *clean* if no two of its points occur together in another block.

**Theorem A.** Suppose that every point lies in some clean block that belongs to a parallel class. Then $`F(t)\ge F_S(t)`$ for every $`t\ge41`$, with equality for some $`t`$ only if the design is a Sylvester design. Hence among these designs exactly the Sylvester designs are A-optimal, D-optimal, and $`\Phi_p`$-optimal for each $`0\le p\le1`$.

In a resolvable design every block belongs to a parallel class. The hypothesis is then just "the clean blocks cover the points". One replicate of six clean blocks is enough. Sylvester designs with this property exist (section 7).

**Theorem B.** If a design has $`F(t)\le F_S(t)`$ for some $`t\ge41`$, then it is a Sylvester design, or $`X`$ is the adjacency matrix of a 5-regular graph of girth at least 5 with between 117 and 143 pentagons. Every design satisfies

```math
A\le 0.85492928453 ,
```

which exceeds the Sylvester value by less than $`5.1\cdot10^{-8}`$.

**Theorem C (graphs).** Let $`G_0`$ be a connected $`k`$-regular graph on $`n`$ vertices with $`d+1`$ distinct eigenvalues $`k>\theta_1>\dots>\theta_d`$, $`d\ge2`$, and girth at least $`2d-1`$. Let $`G`$ be a $`k`$-regular graph on $`n`$ vertices with girth at least $`2d-1`$ and at least as many $`(2d-1)`$-cycles as $`G_0`$. Then for every $`t>k`$

```math
\mathrm{tr}\,(tI-A(G))^{-1}\ \ge\ \mathrm{tr}\,(tI-A(G_0))^{-1},
```

with equality exactly when $`G`$ has the same spectrum. *This is a short consequence of the linear programming method of Nozaki and of Cohn and Kumar. We do not claim it as new, see [PRIOR_WORK.md](PRIOR_WORK.md).*

Every numerical inequality below says that a rational function of $`t`$ is positive for all $`t\ge41`$. [check.py](checks/check.py) proves each one exactly. It substitutes $`t=41+s`$ and checks that all coefficients of numerator and denominator are nonnegative, with positive constant terms.

## 1. From F to the optimality criteria

For $`\mu>0`$ and $`0<p<1`$,

```math
-\log\mu=\int_0^\infty\Bigl[\frac1{s+\mu}-\frac1{s+1}\Bigr]ds,\qquad
\mu^{-p}=\frac{\sin\pi p}{\pi}\int_0^\infty\frac{s^{-p}}{s+\mu}\,ds .
```

With $`t=41+s`$, the inequality $`F(t)\ge F_S(t)`$ for all $`t\ge41`$ shows that $`\sum-\log\mu_i`$ and $`\sum\mu_i^{-p}`$ are at least their Sylvester values. If the first inequality is strict for every $`t`$, so are the others.

## 2. Excluding X that is not a graph of girth at least 5

Let $`e=\mathrm{tr}\,X^2-180`$. Since the row sums are 5, $`e`$ is the sum of $`x(x-1)`$ over the entries $`x`$ at ordered pairs. Each term is a nonnegative even integer, and each pair is counted twice. So $`e`$ is a nonnegative multiple of 4, and $`X`$ is a 0/1 matrix exactly when $`e=0`$.

**Case e ≥ 32.** Since $`0<t-\lambda\le t+7`$,

```math
\frac1{t-\lambda}=\frac1t+\frac{\lambda}{t^2}+\frac{\lambda^2}{t^2(t-\lambda)}\ \ge\ \frac1t+\frac{\lambda}{t^2}+\frac{\lambda^2}{t^2(t+7)} .
```

So $`F\ge 36/t+212/(t^2(t+7))>F_S`$.

**Case 4 ≤ e ≤ 28.** A pair with entry $`-1`$ contributes 4 to $`e`$, so there are at most $`e/4`$ such pairs. The squared norm of a row exceeds 5 by at most $`e/2`$, because each pair contributes equally to two rows. A triangle $`\{i,j,k\}`$ with $`x_{ij}x_{jk}x_{ki}<0`$ has an entry equal to $`-1`$. Charge it to such a pair and use Cauchy–Schwarz on two rows:

```math
m_3\ \ge\ -6\cdot\frac e4\Bigl(5+\frac e2\Bigr).
```

Dropping the nonnegative terms $`\lambda^4/(t^4(t-\lambda))`$ gives $`F\ge 36/t+(180+e)/t^3+m_3/t^4`$. For each $`e=4,8,\dots,28`$ this exceeds $`F_S`$.

From now on $`e=0`$, and $`X`$ is the adjacency matrix of a 5-regular graph $`G`$, the *excess graph*.

**G has a triangle.** Then $`m_3\ge6`$. Counting degenerate closed walks gives $`m_4\ge36(2\cdot25-5)=1620`$, and $`m_5\ge0`$. So $`F\ge36/t+180/t^3+6/t^4+1620/t^5>F_S`$.

**G is triangle-free with q ≥ 2 four-cycles.** Now $`m_4=1620+8q`$ and $`m_5=10p`$, where $`p`$ is the number of 5-cycles. Let $`q_v`$ be the number of 4-cycles through $`v`$. The second neighbourhood $`N_2(v)`$ has $`s\ge20-q_v`$ points. It sends $`5s-20`$ edge-ends to itself and to the $`30-s`$ points further out, which absorb at most $`5(30-s)`$. So $`N_2(v)`$ contains at least $`5s-85\ge15-5q_v`$ edges. Different edges give different 5-cycles through $`v`$. Summing over $`v`$, with $`\sum q_v=4q`$, gives $`p\ge108-4q`$.

Also $`\lambda^2(\lambda^2-9)^2\ge0`$, with value 6400 at $`\lambda=5`$. So $`m_6\ge18m_4-81\cdot180+6400=18m_4-8180`$. Since $`\lambda\ge-5`$,

```math
F\ \ge\ \frac{36}t+\frac{180}{t^3}+\frac{1620+8q}{t^5}+\frac{1080-40q}{t^6}+\frac{18(1620+8q)-8180}{t^6(t+5)} .
```

The right side increases with $`q`$, and at $`q=2`$ it exceeds $`F_S`$.

**The case q = 1** is excluded in section 4, after the pentagon counts.

## 3. Pentagon counts

Let $`G`$ be 5-regular and triangle-free on 36 vertices, and $`x`$ a vertex on no 4-cycle. Its first and second neighbourhoods $`N_1,N_2`$ have 5 and 20 points. Let $`F(x)`$ be the set of the remaining 10 *far* points, and $`f(x)`$ the number of edges inside $`F(x)`$. If $`N_2`$ contains $`i`$ edges and $`e'`$ edges run from $`N_2`$ to $`F(x)`$, then $`80=2i+e'`$ and $`50=e'+2f(x)`$, so $`i=15+f(x)`$. The edges inside $`N_2`$ correspond to the 5-cycles through $`x`$. Hence

```math
x\ \text{lies on exactly}\ 15+f(x)\ \text{five-cycles.}\qquad\text{(1)}
```

For any vertex $`u`$, also one on a 4-cycle, $`f(u)`$ is the number of edges among the points at distance at least 3 from $`u`$.

**Lemma 1.** If $`G`$ has girth at least 5, then $`p=108+S/5`$, where $`S=\sum_xf(x)`$.

**Lemma 2.** If $`G`$ has girth at least 5, then $`\sum_{u\sim x}f(u)\ge15-7f(x)`$ for every $`x`$.

**Lemma 3.** If $`G`$ has exactly one 4-cycle and $`x`$ is not on it, then $`\sum_{u\sim x}f(u)\ge13-7f(x)`$.

*Proof.* Lemma 1 is (1) summed over all $`x`$. For the others put $`f=f(x)`$. For $`u\sim x`$ let $`C_u`$ be the 4 neighbours of $`u`$ other than $`x`$. The five sets $`C_u`$ partition $`N_2`$. For $`c\in N_2`$ let $`d(c)`$ and $`g(c)`$ be the numbers of neighbours of $`c`$ in $`N_2`$ and in $`F(x)`$, so $`d+g=4`$. By the counts above, $`\sum d=30+2f`$ and $`\sum g=50-2f`$.

Two points of $`F(x)`$ have at most one common neighbour, and none if they are adjacent. There is one possible exception in Lemma 3: two opposite corners of the 4-cycle may lie in $`F(x)`$, with the other two corners as common neighbours. Then only this one pair of corners matters, because the common neighbours that count lie in $`N_2`$. Hence $`\sum_c\binom{g(c)}2\le45-f+\varepsilon`$ with $`\varepsilon=0`$ in Lemma 2 and $`\varepsilon=1`$ in Lemma 3. So $`\sum g^2\le2(45-f+\varepsilon)+50-2f`$, and

```math
\sum d^2=\sum(4-g)^2=320-8(50-2f)+\sum g^2\ \le\ 60+2\varepsilon+12f .
```

A point of $`N_2`$ that is outside $`C_u`$ and not adjacent to $`C_u`$ is far from $`u`$. So $`f(u)`$ is at least the number of edges of $`N_2`$ that avoid $`C_u`$, minus the number of these that have an end adjacent to $`C_u`$. An edge of $`N_2`$ joins two different sets $`C_u`$, as there are no triangles. So the first number, summed over $`u`$, gives $`3(15+f)`$. For the second, take an edge $`yz`$ with $`y`$ adjacent to some $`c\in C_u`$, and assign to it the path $`c,y,z`$ inside $`N_2`$. The path determines $`u`$ and the edge. So the total is at most the number of ordered paths of two edges in $`N_2`$, which is $`\sum d(d-1)\le60+2\varepsilon+12f-30-2f`$. Therefore

```math
\sum_{u\sim x}f(u)\ \ge\ 45+3f-30-2\varepsilon-10f=15-2\varepsilon-7f .\qquad\blacksquare
```

**Consequence for q = 0.** Summing Lemma 2 over $`x`$ gives $`5S\ge540-7S`$. So $`S\ge45`$ and $`p\ge117`$.

**Consequence for q = 1.** Let $`C`$ be the 4-cycle. For $`x`$ on $`C`$, $`N_2`$ has 19 points and $`F(x)`$ has 11. Then $`75=2i+e'`$ and $`55=e'+2f(x)`$ give $`i=10+f(x)`$, so at least $`10+f(x)`$ five-cycles pass through $`x`$. With (1), $`5p\ge32\cdot15+4\cdot10+S=520+S`$. Summing Lemma 3 over the 32 vertices off $`C`$ gives $`5S\ge416-7S`$. So $`S\ge35`$ and $`p\ge111`$.

## 4. A six-moment bound, the case q = 1, and the ceiling

For real $`a,b,c`$ let $`P(l)=(l-a)^2(l-b)^2(l-c)^2`$. For $`t>5`$ and $`\lambda<t`$ with $`P(t)>0`$,

```math
\frac1{t-\lambda}=\frac{P(t)-P(\lambda)}{P(t)(t-\lambda)}+\frac{P(\lambda)}{P(t)(t-\lambda)}\ \ge\ \frac{P(t)-P(\lambda)}{P(t)(t-\lambda)} .
```

The right side is a polynomial of degree 5 in $`\lambda`$ with positive leading coefficient $`1/P(t)`$. Summed over the 35 non-principal eigenvalues it depends only on their moments $`35,\,-5,\,155,\,-125,\,995+8q,\,10p-3125`$, and it increases with $`p`$. This is a moment bound of a standard type.

* **q = 1, p ≥ 111.** With nodes $`-7/2,\,-5/3,\,35/18`$ the bound exceeds $`F_S`$ for all $`t\ge41`$. So $`q=1`$ is excluded.
* **q = 0, p ≥ 117.** With nodes $`-31/9,\,-13/8,\,68/35`$ and $`t=41`$ it gives $`A\le0.85492928453`$. In the excluded cases $`A`$ is below the Sylvester value, so the ceiling holds for every design of this file.

So a design with $`F(t)\le F_S(t)`$ for some $`t\ge41`$ has $`e=0`$ and an excess graph of girth at least 5 with $`p\ge117`$.

## 5. Girth at least 5: optimal once p ≥ 144

Let $`h(l)=(l-2)^2(l+1)^2(l+3)`$, of degree 5. For non-principal eigenvalues

```math
\frac1{t-\lambda}=\frac{h(t)-h(\lambda)}{h(t)(t-\lambda)}+\frac{h(\lambda)}{h(t)(t-\lambda)} .
```

The first term is a polynomial of degree 4 in $`\lambda`$, so its sum is the same for $`G`$ and for the Sylvester graph. The non-principal eigenvalues of the Sylvester graph are zeros of $`h`$. Hence

```math
F(t)-F_S(t)=\frac1{h(t)}\sum_i\frac{h(\lambda_i)}{t-\lambda_i} .
```

Now $`\frac1{t-\lambda}=\frac1{t+3}+\frac{\lambda+3}{(t-\lambda)(t+3)}`$. So

```math
\sum_i\frac{h(\lambda_i)}{t-\lambda_i}=\frac1{t+3}\Bigl[\sum_ih(\lambda_i)+\sum_i\frac{(\lambda_i-2)^2(\lambda_i+1)^2(\lambda_i+3)^2}{t-\lambda_i}\Bigr],
```

and $`\sum h(\lambda_i)=10(p-144)`$, because only the fifth moment differs. Therefore **p ≥ 144 implies F ≥ F_S**. Equality forces $`p=144`$ and all $`\lambda_i\in\{2,-1,-3\}`$. The moments $`35,-5,155`$ then give the multiplicities 16, 10, 9. This proves Theorem B, apart from the identification of the equality case.

**Equality is the Sylvester graph.** Then $`A=A(G)`$ satisfies $`(A-2)(A+1)(A+3)=A^3+2A^2-5A-6I=4J`$. For points at distance 3 this gives $`(A^3)_{xy}=4`$, so $`y`$ has 4 neighbours in $`N_2(x)`$. Distance greater than 3 is impossible, since the left side would be 0. At distance 2, $`2+(A^3)_{xy}=4`$, so $`y`$ has 2 neighbours in $`N_2(x)`$ and 2 in $`F(x)`$. So $`G`$ is distance-regular with intersection array $`\{5,4,2;1,1,4\}`$. The Sylvester graph is known to be the only such graph (Brouwer, Cohen and Neumaier, [*Distance-Regular Graphs*](https://doi.org/10.1007/978-3-642-74341-2); also [Brouwer's page](https://www.win.tue.nl/~aeb/graphs/Sylvester.html)). We read the page, not the book. $`\blacksquare`$

*A cross-check of that uniqueness, found by the referee.* The distance-3 matrix is $`J+4I-A-A^2`$, with spectrum $`10^1,4^{10},(-2)^{25}`$. So the distance-3 graph is strongly regular with parameters $`(36,10,4,2)`$, which makes it the $`6\times6`$ grid ([Shrikhande 1959](https://doi.org/10.1214/aoms/1177706207)). The points of a row have pairwise distance 3, so every other point has exactly one neighbour in the row. Therefore $`G`$ is a 6-fold cover of $`K_6`$ of girth at least 5. [ref_unique.cpp](audit-opus/programs/ref_unique.cpp) lists all of these and finds one isomorphism class.

**What this shows about E-optimality, and what it does not.** E-optimal means that the smallest $`\mu_i`$ is largest. With $`g(l)=(l-2)(l+1)^2(l+3)^2`$, also $`\sum g(\lambda_i)=10(p-144)`$. So for girth at least 5 and $`p\ge144`$ the largest $`\lambda_i`$ is at least 2, its value for Sylvester. **We prove nothing else about E-optimality.** In particular we have not excluded, for this criterion, designs with $`e>0`$, with triangles or 4-cycles in the excess graph, or with $`p\le143`$. So E-optimality is not proved in the class of Theorem A either.

## 6. Clean blocks force p ≥ 144

Let $`e=0`$, let $`G`$ have girth at least 5, and let $`B`$ be a clean block in a parallel class.

*B is an independent perfect code: its points are pairwise non-adjacent, and every other point has exactly one neighbour in B.* Two points of $`B`$ have concurrence 1, so they are not adjacent in $`G`$. Let $`y`$ be outside $`B`$. One of the 8 blocks on $`y`$ is its block in the parallel class, which misses $`B`$. Each of the other 7 meets $`B`$ in at most one point, since $`B`$ is clean. So $`\sum_{z\in B}K_{yz}\le7`$. As $`K_{yz}=1+X_{yz}`$, $`y`$ has at most 1 neighbour in $`B`$. The 6 points of $`B`$ send 30 edges outwards, and there are 30 points outside. So each gets exactly one.

*f(x) ≥ 5 for x in B.* Two points of $`B`$ are not adjacent and share no neighbour, so $`B\setminus\{x\}\subset F(x)`$. The other 5 points of $`F(x)`$ lie outside $`B`$. Each has a neighbour in $`B`$, which is not $`x`$. So this neighbour lies in $`B\setminus\{x\}`$ and hence in $`F(x)`$. These are 5 distinct edges inside $`F(x)`$.

If every point lies in such a block, then $`S\ge180`$ and $`p=108+S/5\ge144`$. With sections 1, 2, 4 and 5 this proves Theorem A. More generally, if $`c`$ points lie in clean blocks belonging to parallel classes, then $`p\ge108+c`$. $`\blacksquare`$

## 7. The bound is attained

Let $`G`$ be the Sylvester graph on a $`6\times6`$ grid whose rows and columns contain exactly the pairs at distance 3. The 6 rows, the 6 columns and the 36 closed neighbourhoods (a point with its 5 neighbours) form 48 blocks with $`K=7I+J+A(G)`$. The rows and the columns are clean. The closed neighbourhoods of the 6 points of one column partition the points, so the design is resolvable. It is listed in [certificate.json](checks/certificate.json) and checked by `check.py`. This is a known design (Bailey, Cameron, Soicher and Williams).

The referee also read the three designs with eight replicates off the source paper. All three lie in the class of Theorem A.

## 8. Proof of Theorem C

If the girth is at least $`2d-1`$, all closed walks of length at most $`2d-2`$ are tree-like, so the moments of order $`0,\dots,2d-2`$ depend only on $`n`$ and $`k`$. In length $`2d-1`$ the closed walks go once round a $`(2d-1)`$-cycle, with $`2(2d-1)`$ walks for each. Take $`h(l)=(l-\theta_1)^2\cdots(l-\theta_{d-1})^2(l-\theta_d)`$, of degree $`2d-1`$, and repeat section 5 with $`\theta_d`$ in place of $`-3`$. The difference of the traces is

```math
\frac1{h(t)(t-\theta_d)}\Bigl[2(2d-1)(c-c_0)+\sum_i\frac{(l_i-\theta_1)^2\cdots(l_i-\theta_d)^2}{t-l_i}\Bigr],
```

where $`c,c_0`$ are the numbers of $`(2d-1)`$-cycles, and one eigenvalue $`k`$ is left out of each spectrum. Here $`h(t)>0`$ for $`t>k`$, and both parts are nonnegative. In the equality case all remaining eigenvalues of $`G`$ lie in $`\{\theta_1,\dots,\theta_d\}`$, and the moments of order $`0,\dots,d-1`$ determine their multiplicities. $`\blacksquare`$

## 9. Why this does not settle the full conjecture

The condition $`p\ge144`$ can fail for graphs. `certificate.json` contains a 5-regular graph of girth 5 on 36 vertices with 137 pentagons, for which $`41I-A`$ gives $`0.8549292424>0.8549292338`$. If this graph were the excess graph of a design, that design would beat the Sylvester designs. We do not know whether it is one. So a proof of the full conjecture must use the existence of the 48 blocks beyond the clean-block argument, or must go through these graphs one by one.
