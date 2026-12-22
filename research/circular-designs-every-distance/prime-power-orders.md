# Many distances at the orders p^(2d)

**Theorem.** For every positive integer $`k`$, every odd prime $`p`$, and every integer $`d\ge100(k+1)^2`$, on $`n=p^{2d}`$ letters there exists a single circle covering every ordered pair of distinct letters exactly once at each lag from 1 through $`k`$, with no equal pairs.

Aldred, Bailey, McKay and Wanless ([Biometrika 101 (2014)](https://users.cecs.anu.edu.au/~bdm/papers/CircularDesigns.pdf#page=7), §5) wrote that it is "not clear whether an idempotent Eulerian sequence can be balanced at greater distances", meaning distances above 3. The theorem shows that it can, for every number of distances, at the orders stated. It says nothing about other orders.

[proof-every-distance.md](proof-every-distance.md) now covers every large order for each fixed $`k`$, but its bound is not explicit. This page is kept because it gives explicit orders, for every odd prime, and because it allows the number of distances to grow with the extension degree. Its set of orders has density zero. We give a paper proof.

## 1. The starting collection

Write $`q=p^d`$, $`F=\mathbb F_q`$ and choose a generator $`g`$ of $`F^*`$. We give explicit bounds at the end. The letters are the points of $`F^2`$. For each affine line, and each center $`C`$ on it, take a circle
```math
C+g^i e\qquad (i\bmod q-1),
```
where $`e`$ is any nonzero vector in the line's direction. Changing $`e`$ rotates the word. Call a line with its chosen center a *node* and keep this terminology for the original circles even when we rewire them.

Two different points determine one line. At lag $`j\le k<q-1`$, in forward order their difference uniquely determines $`g^i e`$ by dividing by $`g^j-1`$, and the first point then determines $`C`$. Hence the collection covers the required pairs exactly. We will rewire it in two stages.

* In the first stage, group the nonvertical nodes by the center's first coordinate $`c`$. For fixed $`c`$, a node has parameters $`z=(b,r)\in F^2`$, with center $`(c,b)`$ and slope $`r`$. At offset $`i`$ its letter is $`(c+g^i,b+rg^i)`$.
* In the second stage, group the nonhorizontal nodes by the center's second coordinate $`b`$. For fixed $`b`$, the parameters are $`z=(c,s)`$, and at offset $`i`$ the letter is $`(c+sg^i,b+g^i)`$. Here $`s=0`$ describes a vertical line. When both descriptions apply, $`r=1/s`$.

In either description one coordinate at a given offset is constant in the group. The other is the form
```math
H_i(z)=z_1+g^i z_2.
```
All offsets within a stage are taken in an interval shorter than $`q-1`$. Thus any two forms at different offsets are independent over $`F`$.

## 2. Permutations obtained by local cuts

A switch at a given boundary in a group permutes the continuations of the nodes there. We space boundaries using disjoint intervals of $`2k`$ letters each, cutting between the halves. For any left and right offsets $`i,j`$ in the interval with $`j-i\le k`$, it suffices that
```math
z\mapsto (H_i(z),H_j(Pz))                     \tag{1}
```
be bijective on $`F^2`$ for the permutation $`P`$ used at that boundary. Indeed, this reproduces the list of ordered pairs crossing there. The cutting rule at the start of §1 of [proof-every-distance.md](proof-every-distance.md) gives this, as no such pair crosses two cuts. We may omit nodes on which the permutation is the identity, subtracting identical contributions on both sides of (1).

For a sequence of switches in a common interval, follow each path from the start to the end of the interval. The net routing is the composition of the switch permutations in time order. Every path moves forward in offset, so there is no cycle trapped inside the interval. Thus for connectivity this entire sequence acts like one permutation of the continuations. The pair-count argument always uses the individual cuts.

### A translation with small support

Fix a displacement $`a\in F^2`$. We want translation by $`a`$ on a small affine subspace, followed later by its inverse, possibly with other switches in between. For each of the two cut boundaries and every relevant comparison $`i,j`$, let $`M_{ij}a`$ be the unique vector with
```math
H_i(M_{ij}a)=0,\qquad H_j(M_{ij}a)=H_j(a).
```
These are $`F`$-linear operators in $`a`$. Form $`W(a)`$, the span **over $`\mathbb F_p`$** of $`a`$ and all these vectors for the two boundaries. On any coset $`x+W(a)`$ translate by $`a`$, fixing everything else. This is a permutation. Its inverse uses $`-a`$ on the same coset. At either prescribed boundary (1) follows since the new pair on the coset is the old pair evaluated at $`z+M_{ij}a`$ for the positive translation, and at $`z-M_{ij}a`$ for the negative one. These permute the coset.

There is a uniform constant
```math
B=p^{1+k(k+1)}
```
bounding the size of $`W(a)`$. More precisely its elements are $`Ma`$ for a list of at most $`B`$ linear operators $`M`$ independent of $`a`$, by taking $`\mathbb F_p`$-linear combinations of the identity and the projection operators.

### Four cuts for a 3-cycle

Choose four consecutive switch boundaries. Use translations $`A,B'`$ on $`x+W_1(a)`$, $`x+W_2(b')`$, where the first subspace uses boundaries 2 and 4 and the second uses 1 and 3. If their intersection as subspaces is zero and both displacements are nonzero, the two supports meet just at $`x`$. Apply the permutations in time order
```math
(B')^{-1}, A^{-1}, B', A .
```
Their product is the 3-cycle $`(x, x+a, x+b')`$. Indeed the paths from these three points end at the respective next points, and at all other points the translations cancel, since the two supports meet only at $`x`$.

We need to avoid a forbidden set $`E\subset F`$ of second parameters during some applications. Its size will be controlled in §4. The following useful consequence allows arbitrary prescribed triples away from that set.

**Claim.** On any three distinct nodes $`x,y,z`$ whose second parameters are outside $`E`$, we can realize the 3-cycle $`(x,y,z)`$ in 16 prescribed boundaries. No node with second parameter in $`E`$ need participate. Across all 16 boundaries the union of supports has size at most $`8B`$.

Choose two helper nodes $`u,v`$. Let $`A_w=(w,u,v)`$. With composition read right to left,
```math
(x,y,z)=(x,y,u)(y,z,u)= A_y A_x^{-1} A_z A_y^{-1}.
```
Use four boundaries per factor as above, interchanging the helpers when an inverse is wanted. We show a choice of the same helpers works for all four factors. Choose them uniformly and independently from $`F^2`$. The probability of collision with each other or with the three nodes is at most $`7/q^2`$. For any one factor the two displacement vectors are independent and uniform. For fixed operators $`M,N`$ from its two lists, a nonzero equality $`Ma=Nb'`$ has probability at most $`1/q`$, by conditioning on $`a`$, since a nonzero $`N`$ has rank at least one over $`F`$ and a zero $`N`$ cannot give a nonzero equality. For each operator $`M`$, the second coordinate of $`w+Ma`$ is either that of $`w`$ identically or uniform in $`F`$, according as the second row vanishes or not. Thus the total failure probability is at most
```math
7/q^2+4(B^2+2B|E|)/q<1
```
under the bounds checked in §4. The claim follows.

### Parallel execution

Consider a list of disjoint triples that are translates of a single ordered triple. We use this only with $`E`$ empty or when the translating vectors preserve the second parameter. In one set of 16 boundaries choose helpers for the prototype and translate them as well. The union of supports for each triple is a translate of the same set of size at most $`8B`$. Any one such union intersects at most $`(8B)^2`$ other unions since the distinct translation vectors causing intersection differ from its own by a member of the difference set. Greedily choose disjoint unions, removing at most $`1+(8B)^2`$ candidates per choice. Thus at least a fixed positive fraction of the triples can be executed in parallel. At each boundary the permutations on the disjoint supports preserve their respective lists separately.

Repeat on the remaining triples with fresh boundaries and freshly chosen helpers. The triples themselves are disjoint so the net action is the requested product, even if later auxiliary supports meet earlier ones. There are at most $`q^2`$ triples. With $`C=1+64B^2`$, use
```math
R=\left\lceil C(1+2d\log p)\right\rceil\le260dpB^2
```
sets of 16 boundaries, with the natural logarithm. Indeed $`q^2(1-1/C)^R<1`$, so all triples are executed. This bound is uniform in the starting offsets, subject only to the offsets being distinct and the displayed failure bound being less than one. Call one such list of translated triples a layer.

## 3. First stage

Order the $`2d`$ base-$`p`$ digits of a node $`(b,r)`$ by taking the $`d`$ digits of $`r`$ first (least significant), then those of $`b`$, in fixed vector space bases. Adding one to the counter modulo $`q^2`$ is a cycle on the nodes. Use $`2d`$ operations, in order from highest digit to lowest. At each digit add one modulo $`p`$ if all lower digits are $`p-1`$. The lower digits are still unchanged when tested. Each operation consists of disjoint translates of one $`p`$-cycle. Such a cycle is a product of $`(p-1)/2`$ triples, since
```math
(a_1,a_2,\ldots,a_p)=(a_1,a_2,a_3)(a_3,a_4,a_5)\cdots(a_{p-2},a_{p-1},a_p).
```
Apply the displayed factors from right to left. Perform each triple simultaneously over all choices of the other digits meeting the condition, using one layer as in §2. Use the counter for every $`c\ne0`$. Thus there is one resulting circle per such $`c`$.

For $`c=0`$ we want **two** circles. Before the counter, multiply the highest digit of $`b`$ by a generator $`\eta`$ of $`\mathbb F_p^*`$, leaving the other digits fixed. Here are the switches implementing this.

1. At one boundary use $`(b,r)\mapsto(g^{-1}b,r)`$. In (1) the determinant is $`g^j-g^{i-1}\ne0`$ since $`1\le j-i\le k<q-2`$. On the $`d`$ digits of $`b`$ the determinant of this operation over $`\mathbb F_p`$ is $`\eta=g^{-(q-1)/(p-1)}`$, of order $`p-1`$. Indeed $`g^{-1}`$ generates the field over $`\mathbb F_p`$, and multiplication in the power basis has characteristic polynomial its minimal polynomial. Its roots are the $`d`$ Frobenius conjugates, whose product is the stated determinant.
2. The desired digit scaling composed with the inverse of the preceding linear map has determinant one. On the digits of $`b`$ any such matrix is a product of at most $`d^2+7d`$ additions of a multiple of one digit to another. For clarity, eliminate successive columns by row additions. At a zero pivot first add some lower row with a nonzero entry there. Use at most $`d-1`$ further additions per column to clear the other entries. The diagonal matrix of determinant one that remains is a product of at most $`d-1`$ matrices scaling two rows by $`a,a^{-1}`$. Each requires six additions, since on those two rows
```math
 U(a)V(-1/a)U(a)=\begin{pmatrix}0&a\\-1/a&0\end{pmatrix},
 \qquad U(a)=\begin{pmatrix}1&a\\0&1\end{pmatrix},\quad V(a)=U(a)^{\mathsf T},
```
and multiplying this expression by the one for $`a=-1`$ gives the desired diagonal. Inverses of additions are additions as well.
3. A digit addition with a specified multiplier can be split according to the value of the controlling digit. At each value the operation on the other digit is either trivial or a $`p`$-cycle, so fewer than $`p^2`$ layers suffice per addition.

Write the lower rank as $`j`$ modulo $`L=p^{2d-1}`$, and the highest digit as $`h`$. The resulting return on the original nodes is
```math
(j,h)\longmapsto(j+1\bmod L,\eta h+\mathbf 1_{j=L-1}).
```
On returning to rank 0 this is $`h\mapsto\eta h+1`$ because $`L\equiv1\pmod{p-1}`$. There is a fixed point $`h_*=1/(1-\eta)`$ and one cycle on the remaining $`p-1`$ values, as seen by subtracting $`h_*`$. Thus there are two resulting circles. In the shorter one, at the entry to the first-stage interval, $`h=\eta^j h_*`$. The longer one contains all other values at rank $`j`$.

For fixed $`b`$, varying $`r`$ lets $`j`$ range over $`q`$ successive integers. Every $`p-1`$ consecutive ranks in that range give every nonzero highest digit once on the shorter circle. Consequently the longer circle uses the outside portions of at least $`\lfloor q/(p-1)\rfloor`$ nodes at each fixed $`b`$. The shorter one does so too whenever the highest digit of $`b`$ is nonzero. Here the outside portion of a node is the arc from the end of its first-stage interval to its next entry. Its membership is determined by the node's orbit under the return permutation.

## 4. Second stage and spacing

Take
```math
J=10^6 k d^3 p^3 B^2
```
letter positions per stage. Each group in either stage uses at most one single preliminary boundary and $`20d^2p^2`$ layers. This covers the linear map and counter of §3 and also the shorter counter and one 3-cycle below. Each layer takes at most $`16R`$ boundaries. At $`2k`$ positions per boundary this fits since $`2k(1+20d^2p^2\cdot16\cdot260dpB^2)\le J`$. In either orientation use offsets in $`[0,J)`$, with $`2J<q-1`$. For the second stage forbid slopes
```math
E=\{g^{i-j}:0\le i,j<J\}.
```
This set excludes zero and has size at most $`2J-1`$. We verify the estimates. We have $`B^2\le p^{d/50}`$ and $`10^6 d^4 p^3\le p^{d/4}`$ for $`d\ge400`$, by checking $`d=400,p=3`$ and using $`(1+1/400)^4<3^{1/4}`$. Hence $`J\le q^{1/3}`$, giving $`2J<q-1`$ as required. In particular
```math
      7/q^2+4(B^2+2B|E|)/q \le 7/q^2+20q^{-1/3}<1,
      \qquad 1+|E|<\lfloor q/(p-1)\rfloor,
```
using $`p\le q^{1/400}`$. This verifies all the bounds, with no dependence of the layer count on the forbidden set.

If a node with $`s\ne0`$ participates in the second stage, then $`s\notin E`$. Its second-stage first-coordinate displacements $`s g^j`$ are disjoint from the first-stage displacements $`g^i`$. Thus its entire second-stage interval is on its untouched outside portion. Vertical nodes were not cut at all in the first stage. No required interval in this stage has been broken.

Fix $`b`$. First join the $`q`$ vertical nodes $`(c,0)`$ for this $`b`$ by the counter in base $`p`$ on $`c`$ alone. The triples at each digit are translates preserving the second parameter, so §2 applies with this $`E`$. The net action fixes all other nodes. At this point there is one vertical circle per $`b`$, in addition to the $`q+1`$ circles of the first stage. This description concerns the net routing. Some interior segments have changed places, but every portion following the counter interval still belongs to the indicated circle because the net permutation is the identity there on nonvertical nodes.

Use the longer circle at $`c=0`$ as the common circle. Assign the other $`q`$ first-stage circles bijectively to the $`q`$ values of $`b`$, assigning the shorter circle at zero a $`b`$ whose highest digit is 1. In the group for each $`b`$, choose one vertical node, one node on the common circle and one on its assigned circle. For the latter two choose $`r\ne0`$ with $`1/r\notin E`$. This is possible by the lower bounds in §3, since $`1+|E|<\lfloor q/(p-1)\rfloor`$. For $`c\ne0`$ all slopes are on its single circle. In the remaining 16 boundaries per group realize one 3-cycle on the selected nodes using §2. These operations for different $`b`$'s involve disjoint node sets.

A 3-cycle of continuations at one position in each of three different circles merges the three. Equivalently trace the paths through the 16-boundary interval using its net permutation. Process the values of $`b`$ in any order. Each time the common circle absorbs two new circles. Previously used intervals have not touched any later one since a node has a unique second center coordinate. This leaves exactly one circle. All changes preserve the required lists at every lag, so its length, by counting the lag-one pairs, is $`q^2(q^2-1)`$. This proves the theorem. $`\square`$


## Supplementary check

The paper argument uses no search. As a regression test, [checks/prime_powers.py](checks/prime_powers.py) instantiates the four-factor identity of §2 at lag bound 4. It uses eight distinct subfield slopes per boundary in a vector space over the field of order 9. It explicitly forms the translation supports for each pair of boundaries and checks all 160 crossing lists on the moved states, then traces their composed action. The second test traces the two counter orbits and counts available slopes in small examples at four odd primes. A third test evaluates the inequalities of §4 at 108 choices of $`k`$, $`p`$ and $`d`$. These are tests of local identities and of examples only. No part of this page is checked by Lean.
