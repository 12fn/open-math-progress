# Proof: anomalies persist

> **Checking status:** AI-generated, read by two AI referees, no human review. The first read an earlier draft. The second, on our other machine, read this text and added the case of eleven objects with $`t=1`$, $`r=2`$. This file has no Lean part.

**Contents.** [Statements](#statements-and-inputs) · [One block, every dimension](#one-block-of-weighings) · [Many residues at one block](#how-many-residues-at-one-block) · [Unbounded T(n)](#a-graph-comparison-across-the-bipartiteness-threshold) · [Upper bound](#a-general-upper-bound) · [Seven and eleven objects](#exact-small-dimensions) · [Every intermediate number of blocks](#persistence-at-every-intermediate-integer) · [More on eleven objects](#extra-fixed-budget-checks-in-dimension-eleven)

## Statements and inputs

Write $`n=4p-1`$, $`m=nt+r`$, $`0\le r<n`$, with $`p,t`$ positive integers. Let $`G(m,n)`$ be the maximum of $`\det(X^TX)`$ over binary $`m\times n`$ matrices. By [Ábrego, Fernández-Merchant, Neubauer and Watkins (AFNW), Theorem 1.1](https://www.csun.edu/~ba70714/publications/tracemin.pdf#page=3), there is a polynomial $`P(n,r,t)`$ giving this value for all sufficiently large $`t`$ with $`n,r`$ fixed. An **anomaly** at $`(t,r)`$ is strict excess, $`G(nt+r,n)>P(n,r,t)`$, at some integer $`t\ge1`$. $`T(n)`$ is the largest $`t`$ with an anomaly at some residue $`r`$. The authors use the word without defining it. This definition, and the name $`T(n)`$, are ours.

**Theorem.** Every $`p\ge2`$ admits an anomaly at $`t=1`$. Moreover, for $`h=2^k,\ k\ge16`$,
```math
 n=10h-1,\quad r=8h+5,\qquad T(n)\ge h/32 .
```
Here the indicated residue works at $`t=h/32`$. In fact
```math
 \limsup_{p\to\infty}\frac{T(4p-1)}{4p-1}\ \ge\ \frac1{250}.
```
The result is unconditional. We also show that for each of the displayed dimensions, every integer $`t`$ from 1 through $`h/32`$ admits an anomaly when the residue may vary. Further results below give an upper bound and exact values for seven and eleven objects. The maximum defining $`T`$ exists for $`p\ge2`$ by the first assertion, eventual equality and finiteness of the residue set.

Here are the exact ranges of the two polynomial formulas used, from [AFNW, Theorems 1.2 and 1.5](https://www.csun.edu/~ba70714/publications/tracemin.pdf#page=4). Write $`c_D(z)=\det(zI-A_D)`$ for a simple graph and $`z=pt+d`$. Trace minimization is lexicographic minimization of the adjacency power traces from 3 through the number of vertices, within the stated regular graph class.

* For $`r=4d+1`$, $`0\le d<p`$, take a trace-minimal $`d`$-regular graph $`D`$ on $`2p`$ vertices. Then $`P=4(t+1)c_D(z)^2/t^2`$.
* For $`r=4d`$, $`0\le d\le p/2`$, take a trace-minimal $`d`$-regular graph $`D`$ on $`4p`$ vertices. Then $`P=4c_D(z)/t`$.
* For $`r=4d`$, $`p/2<d<p`$, the graph $`B`$ minimizes within the bipartite $`(p+d)`$-regular graphs on $`4p`$ vertices. Then $`P=4(pt+2d)c_B(z)/[(t-1)(p(t+1)+2d)]`$.

These are polynomial identities after cancellation. In particular, any removable singularity is evaluated after cancellation. No assertion that $`G=P`$ at a small $`t`$ is needed. The first formula has no half-range restriction.

Throughout, $`J`$ denotes an all-ones matrix and $`{\bf1}`$ an all-ones column, with sizes given by context. We use Hadamard matrices (orthogonal sign columns in a square matrix) of orders $`2^i`$ and $`2^i(q+1)`$ for prime powers $`q\equiv3\pmod4`$, $`i\ge0`$. For completeness, take the matrix $`C_{xy}=\chi(x-y)`$ of the quadratic character of the field of size $`q`$, with $`\chi(0)=0`$. It is skew, has zero row sums, and $`CC^T=qI-J`$. Indeed for unequal $`x,y`$, as $`u\ne y`$ varies, $`(x-u)/(y-u)`$ runs over the field except 1, so the correlation is $`-1`$. Border $`C-I`$ on top and left with ones. This gives the required order $`q+1`$. Tensoring with the order-two Hadamard doubles orders, starting also from order one. We may normalize any row and column to ones by sign changes.

For a $`D`$ of degree $`d<z`$, the adjacency eigenvalues lie in $`[-d,d]`$ by the maximum row sum norm. Expansion on each eigenvalue gives
```math
 \log(c_D(z)/z^{|D|})=-\sum_{j\ge1}\frac{{\rm tr}\,A_D^j}{jz^j}.\qquad\text{(1)}
```
All traces are nonnegative by counting closed walks.

## One block of weighings

Let $`a`$ be the largest power of two at most $`p`$. If $`p<3a/2`$ take $`u=3a/2`$, otherwise take $`u=2a`$. Thus $`p<u\le3p/2`$, and $`4u`$ is a power of two or a doubling of order 12 (including order 12 itself). Set $`d=u-p`$. Delete the first row and column of a normalized Hadamard matrix of order $`4u`$, keep any $`n`$ of the remaining columns, and encode negative signs by 1 and positive signs by 0. Each column has $`2u`$ ones and each two have $`u`$ common ones by orthogonality including the deleted row and column. Hence
```math
 m=4u-1=n+4d,\qquad X^TX=u(I+J),\qquad \det X^TX=4p\,u^n.
```
Here $`4d\le 2p<n`$. The first branch of Theorem 1.5 applies. At $`t=1`$, (1) and $`{\rm tr}\,A_D=0,\ {\rm tr}\,A_D^2=4pd`$ give
```math
 P\le 4u^{4p}\exp(-2pd/u^2).
```
The logarithm of the determinant ratio is at least $`f(x)=2x/(1+x)^2-\log(1+x)`$, $`x=d/p\in(0,1/2]`$. Its derivative is $`(1-4x-x^2)/(1+x)^3`$, so it first increases and then decreases. Also $`f(0)=0`$ and $`f(1/2)>0`$, since $`\log(3/2)\le1/2-1/8+1/24<4/9`$. This proves strict excess. It settles the suspicion in [§1.2, p. 4](https://www.csun.edu/~ba70714/publications/tracemin.pdf#page=4) for every dimension in its setting, with an anomaly allowed at any $`t\ge1`$ as in their only stated condition $`m\ge n`$. The example they give has $`t=2`$, and existence at $`t\ge2`$ in every dimension remains open. The argument makes no assertion for other congruence classes of $`n`$, or that every residue works.

## How many residues at one block?

The same comparison gives a quantitative supply of distinct residues. If $`4u`$ is a Hadamard order and $`p<u\le9p/8`$, both $`4d`$ and $`4d+1`$ work for $`d=u-p`$. Indeed the first follows as above. For the second append any binary row of weight $`2p`$. The determinant multiplier by the rank-one determinant formula is $`1+p/u`$, since $`(I+J)^{-1}=I-J/(4p)`$. Theorem 1.2 and (1), now squaring the graph polynomial on $`2p`$ vertices, give a ratio of the new determinant to $`P`$ at least
```math
 \frac{1+x/2}{(1+x)^2}\exp\left(\frac{2x}{(1+x)^2}\right),\qquad x=d/p.
```
The logarithmic derivative is $`(1-9x-7x^2-x^3)/((2+x)(1+x)^3)`$, so the minimum on the closed interval is at an endpoint, with strict increase then strict decrease. The value at zero is one, and at $`1/8`$ replacing the exponential by $`1+y+y^2/2`$ for $`y=16/81`$ gives $`542980/531441>1`$.

For $`p\ge16`$, take the largest power of two $`a\le p`$. Round $`p`$ strictly upwards to the next $`u`$ of the form $`aj/16`$ with $`j=18,20,22,24,26,28,30,32`$. This is at most $`9p/8`$ by successive ratios, starting at $`j=16`$. Each order $`4j`$ exists by doubling the respective seeds of orders $`72,20,44,12,104,28,60,1`$, all given by the field construction or the trivial matrix. Thus we have at least two residues.

More strongly, for **each fixed positive integer $`L`$**, the number of anomalous residues at $`t=1`$ is $`\gg_L(\log p)^L`$, even counting either of the two indicated congruence classes separately. Choose $`L`$ distinct odd primes $`l\ge5`$ and use the orders $`Q_l=3^l+1`$. The odd parts $`Q_l/4`$ are pairwise coprime and have no prime factor at most 16. Indeed the order of 3 modulo any odd prime divisor must divide $`2l`$ and not $`l`$, and cannot equal 2 since that would give a divisor of 4. It is therefore $`2l`$. An odd prime divisor is at least $`2l+1`$, and for $`l=5,7`$ the odd parts are 61 and 547, neither divisible by any prime at most 16.

Let $`D=\prod_l Q_l^{e_l}`$ range over nonnegative exponents satisfying $`D\le p/16`$. Tensor products give order $`D`$. Apply the rounding above to the real number $`p/D`$ in place of $`p`$, then multiply the rounded value by $`D`$. The resulting integer $`u`$ has $`4u`$ a Hadamard order in the required interval. The odd factors of $`u/D`$ all divide $`j/2\le16`$. Thus a prime from each $`Q_l/4`$ recovers the corresponding exponent, proving distinctness. Even the box $`0\le e_l\le\log(p/16)/(L\log Q_l)`$ has the claimed order of magnitude. This proves the residue bound without a general existence conjecture.

## A graph comparison across the bipartiteness threshold

Take $`h=2^k`$ with $`k\ge16`$ and put
```math
 v=5h=2p,\quad N=2v=4p,\quad n=N-1,\quad d=2h+1,\quad r=4d+1=8h+5.
```
Thus $`d<p`$ and $`r<n`$. Let $`D`$ be the graph of Theorem 1.2. It is triangle-free because a bipartite $`d`$-regular competitor exists (use $`d`$ cyclic matchings between two parts of size $`p`$), and the third trace counts six times the triangles.

In fact $`D`$ is bipartite. Otherwise take a shortest odd cycle of length $`g\ge5`$. It is chordless, since a chord would give a shorter odd cycle. An outside vertex with at least three neighbors on the cycle cuts it into gaps of length at least two, one of which is odd and at most $`g-4`$. That gap together with the vertex contradicts minimality. Thus every vertex has at most two neighbors on the cycle, giving $`gd\le2v`$, impossible for $`d>2v/5`$. In particular $`D`$ has eigenvalues $`d,-d`$ and $`{\rm tr}\,A_D^4\ge2d^4`$.

Build a second graph $`F`$ by replacing each vertex of a pentagon by $`h`$ independent vertices and joining consecutive clusters completely. Then add a perfect matching between vertices in clusters at distance two. Specifically split each cluster $`i`$ into two equal parts, and match its first part bijectively to the second part of $`i+2`$, taking indices modulo five. Write $`A_F=B+M`$, where $`B=A_{C_5}\otimes J_h`$ and $`M`$ is the matching matrix. Then $`M^2=I`$ and $`{\rm tr}\,BM=0`$. The pentagon has traces 0, 10, 0, 30 in degrees 1 through 4 (a return in four steps uses two steps each way). Between vertices at distance two on the pentagon there is one walk of length two and one of length three. Hence $`{\rm tr}\,B^2M=5h^2`$ and $`{\rm tr}\,B^3M=5h^3`$. By cyclicity of trace,
```math
\begin{aligned}
 {\rm tr}\,A_F^3&=3{\rm tr}\,B^2M=15h^2,\\
 {\rm tr}\,A_F^4&={\rm tr}\,B^4+4{\rm tr}\,B^3M+
 4{\rm tr}\,B^2+2{\rm tr}\,(BMBM)+5h\\
 &\le 30h^4+20h^3+60h^2+5h.
\end{aligned}
```
Here $`{\rm tr}\,(BMBM)\le\|BM\|_F^2={\rm tr}\,B^2`$ by Cauchy–Schwarz. This choice halves the third trace compared with internal matchings, which have twice as many common neighbors per added edge.
Both graphs are $`d`$-regular and have equal first and second traces. Using $`{\rm tr}\,A_F^j\le d^{j-4}{\rm tr}\,A_F^4`$ for $`j\ge4`$, (1) gives
```math
 z^4\log\frac{c_F(z)}{c_D(z)}
 \ \ge\ \frac{2d^4}4-5h^2 z
 -\frac{30h^4+20h^3+60h^2+5h}{4(1-d/z)}.\qquad\text{(2)}
```
For $`t=h/32`$, we have $`d/z<1/1000`$, $`5z/h^2<0.4`$ and $`(30+20/h+60/h^2+5/h^3)/(4(1-d/z))<7.6`$, directly from $`h\ge65536`$. The first term is at least $`8h^4`$, so the comparison is strict. More generally if $`t=\lfloor ch\rfloor`$ with fixed $`0<c<1/25`$, the right side divided by $`h^4`$ tends to $`1/2-25c/2>0`$.

The triangle count is what disqualifies $`F`$ in the eventual polynomial. Its saving in fourth trace has order $`h^4`$, enough to pay for the third trace of order $`h^2`$ even at shifts of order $`h^2`$. The next step is essential because an abstract graph comparison by itself provides no binary matrix at that shift.

## Realizing the competing graph at a controlled number of weighings

Use two copies of $`F`$, and write $`b=({\bf1}_v,-{\bf1}_v)^T`$ with the two blocks stacked. We seek a sign matrix $`Y`$ with $`N`$ columns whose rows each sum to zero and whose Gram matrix is
```math
 K=(Nt+4d)I-tJ+bb^T-4{\rm diag}(A_F,A_F).\qquad\text{(3)}
```
Its diagonal is $`(N-1)t+4d+1=m`$. Multiply individual rows by signs so the first column is positive. Encode negative entries in the remaining columns by 1 and positive entries by 0. Equivalently, $`X=YU/2`$ after the sign changes, with columns of $`U`$ given by $`e_0-e_j`$, $`1\le j<N`$. These form a basis of $`{\bf1}^\perp`$, with $`\det U^TU=N`$. Hence
```math
 \det X^TX=N\det\big((K/4)|_{{\bf1}^\perp}\big)
 =N p(t+1)\left(\frac{c_F(z)}{pt}\right)^2
 =\frac{4(t+1)}{t^2}c_F(z)^2.\qquad\text{(4)}
```
Indeed on $`b`$ the eigenvalue of $`K/4`$ is $`pt+p`$, and on the sum-zero subspace of each block one uses $`zI-A_F`$ with the constant factor $`z-d=pt`$ removed. Theorem 1.2 and (2) now give the desired anomaly once (3) has been realized.

### Part I. Two inflated pentagons

On ten columns take $`b_0`$ equal to five positive signs followed by five negative signs. Use two copies of $`b_0`$ as rows. In $`\mathbb Z/5`$, put $`E=\{2,-2\}`$, $`L=\{1,-1\}`$. For each of the following five triples $`(S,T,a)`$ and each $`i\in\mathbb Z/5`$ include a row with positives exactly on $`i+S`$ in the first five columns and negatives exactly on $`i+a+T`$ in the last five:
```math
 (E,L,0),\ (E,L,0),\ (L,E,2),\ (L,E,-2),\ (L,L,0).
```
All 27 rows are balanced. Their Gram matrix is
```math
 K_0=28I_{10}-2J_{10}+b_0b_0^T-4{\rm diag}(A_{C_5},A_{C_5}).
```
To check it, each block uses two adjacent pairs and three nonadjacent pairs before cyclic translation. Two different positions have product sum $`-3+4c`$ over a set of five translates, where $`c`$ is the number of translates containing both. Adding the two constant rows gives $`-5`$ on neighbors and $`-1`$ on other distinct positions. For a cross pair the same contribution reverses sign. The differences $`a+T-S`$ counted as a multiset over the five triples contain each residue four times. In fact each mixed triple gives all residues except $`a`$, and the last gives $`0,0,2,-2`$. The total cross entry is therefore $`-2+15-16=-3`$, as required.

Repeat each column $`h`$ times. Next take an order-$`h`$ Hadamard with first row ones, delete that row, and call the resulting matrix $`R`$. Take any ten columns $`Q`$ of an order-28 Hadamard (use $`q=27`$). Append the rows of $`Q\otimes R`$, which are balanced. Their Gram contribution is $`28I_{10}\otimes(hI_h-J_h)`$. Added to $`K_0\otimes J_h`$, this gives
```math
 28h I_N-2J_N+bb^T-4{\rm diag}(B,B).
```
This is (3) with $`t=2`$, degree $`2h`$ and the matchings omitted.

### Part II. Adding the matchings

Order the $`N`$ columns in $`v`$ pairs according to the two copies of the matching, and let $`M_*`$ interchange the two entries of every pair. We will add
```math
 (Ns+4)I_N-sJ_N-4M_* .\qquad\text{(5)}
```
An order-$`v`$ Hadamard exists by doubling order 20 (use $`q=19`$). Take $`s`$ copies with the all-ones row deleted in each, and duplicate every column into its pair. Also take $`v`$ orthogonal sign columns of length $`vs+4`$, replacing every entry $`x`$ by $`(x,-x)`$. All the rows are balanced. Their combined Gram is
```math
 (vs I_v-sJ_v)\otimes J_2+(vs+4)I_v\otimes(2I_2-J_2),
```
which is (5) in pair order. Undo the permutation. The sum of Parts I and II is exactly (3) at $`t=2+s`$.

It remains to obtain the rectangular sign array. We show this is possible for every integer $`s\ge9(k-2)+7`$. Start with length $`W=0`$. For $`i=0,\ldots,k-3`$, maintain $`W\equiv4\pmod{2^{i+2}}`$. If the congruence already holds modulo $`2^{i+3}`$, do nothing. Otherwise add to $`W`$ the smallest order of the form
```math
 2^i(3^{2a+1}+1)\ge v,\qquad a\ge0.
```
It has exact 2-adic valuation $`i+2`$, so the stronger congruence now holds. It is less than $`9v`$, since at $`a=0`$ it is below $`v`$ and each increase of $`a`$ multiplies by less than 9. Each such order supplies a Hadamard by the field construction. Now $`W\equiv4\pmod h`$. Add at most four copies of order $`8h`$ to reach $`W\equiv4\pmod{5h}`$, possible because $`8`$ is invertible modulo 5. The first binary step required an addition, so $`W\ge v`$ and $`s_0=(W-4)/v`$ is a nonnegative integer smaller than $`9(k-2)+7`$. Stack the first $`v`$ columns of all these Hadamards and add $`s-s_0`$ copies of order $`v`$. This gives the required length and orthogonality.

For $`k\ge16`$, $`s=2^{k-5}-2\ge9(k-2)+7`$ by induction. Also for every fixed $`0<c<1/25`$ this condition holds eventually for $`s=\lfloor ch\rfloor-2`$. Consequently (2)–(5) prove both the explicit bound and, by letting $`c`$ approach $`1/25`$ from below and using $`n=10h-1`$, the stated limsup. No claim of optimality of any exhibited design is needed.

## A general upper bound

For $`N=4p=n+1\ge8`$ put
```math
 C_n=\left(1+\sqrt{N^2/(8n)+1/4}\right)^n.
```
We prove $`T(n)\le\max\{N^2,8C_n\}`$. The sharper structural conclusion is that for $`t\ge N^2`$, only balanced matrices tying the optimal second moment can give anomalies. The remaining bound is exponential in $`n\log n`$ and leaves a large gap.

### Sign matrices, including unbalanced ones

Given any binary design take $`Y=[{\bf1},J-2X]`$, let $`K=Y^TY`$, $`H=I-J/N`$, and set
```math
 S=K-t(NI-J),\quad g=S{\bf1},\quad a=\tfrac14 {\bf1}^TK{\bf1}.
```
Thus $`S_{ii}=r`$, and if the sign rows have sums $`2w_l`$, then $`a=\sum w_l^2`$ and $`g_i=2\sum_l w_lY_{li}`$. In particular $`a`$ is a nonnegative integer vanishing exactly for balanced rows. The change of basis used in (4) works even without balance, since $`HU=U`$. Thus
```math
 \det X^TX=\frac{N}{4^n}\det\big(Nt I_n+(HSH)|_{{\bf1}^\perp}\big).\qquad\text{(6)}
```
The indicated matrix is positive semidefinite. The first two power sums of its shifts from $`Nt`$ are
```math
 L=Nr-4a/N,\qquad W=\|S\|_F^2-2\|g\|^2/N+(4a/N)^2,\qquad\text{(7)}
```
by expanding the traces with $`H^2=H`$.

There is a partition into two classes, possibly with one empty, such that entries of $`S`$ are $`r\bmod4`$ within classes and $`r+2\bmod4`$ across. Indeed $`S_{ij}=m-2{\rm dist}(Y_i,Y_j)+t`$ off the diagonal for sign columns $`Y_i`$. Take classes according to parity of the number of negatives. Moreover
```math
 |g_i|\le2a,\quad g_i\equiv2a\pmod4,\quad \sum g_i=4a.\qquad\text{(8)}
```
The first uses $`|w_l|\le w_l^2`$ and the second uses $`w_l\equiv w_l^2\bmod2`$. Summing the congruences in a row gives $`g_i\equiv2u\bmod4`$, with $`u`$ the size of either class, so $`u\equiv a\bmod2`$.

### Controlling the eventual polynomial

We give the needed version of the balanced remainder argument of [AFNW, Lemmas 10–14](https://www.csun.edu/~ba70714/publications/Doptimal.pdf#page=11) to make the estimates explicit. Suppose a symmetric integer $`S`$ has diagonal $`r`$, zero row sums and the above mod-4 pattern with even class sizes. Then $`S`$ is a signed integral combination of outer products of balanced sign rows.

Indeed, subtract $`r`$ copies of one such outer product. The residue now has zero diagonal and is congruent mod 4 to twice a cut with even sides. This follows by taking the symmetric difference of the original class with the negative set of the chosen row if $`r`$ is odd. A cut on a pair $`\{i,j\}`$, doubled modulo 4, is obtained by the difference of two balanced outer products with opposite signs at $`i,j`$ interchanged. Pair up the elements on one even side and subtract such differences. The result is divisible by 4. After division it is a symmetric integral zero-diagonal matrix with zero row sums.

Such matrices are generated by the symmetric four-edge switches
```math
 (e_i-e_j)(e_k-e_l)^T+(e_k-e_l)(e_i-e_j)^T
```
on distinct indices. To see this, reserve two vertices and clear all edges disjoint from them, using one switch per edge with the two reserved vertices as auxiliaries. At every unreserved vertex the two remaining weights are opposite. The reserved edge is zero by summing the reserved row sums, so the weights to the first reserved vertex sum to zero. Switches between two unreserved vertices and the reserved pair now clear these weights. Finally four times each switch is an integral combination as required. Take a balanced sign vector with signs $`+,-,+,-`$ on the four indices in order. Form the alternating sum of its outer products before any swap, after either single swap within a pair (negative terms), and after both swaps. The two differences of vectors are twice the two displayed contrasts, giving the claim.

The sum over all balanced sign vectors of their outer products is $`b(NI-J)`$ for some positive integer $`b`$, by symmetry, zero row sums and integrality off the diagonal. Adding sufficiently many copies absorbs all negative coefficients, giving actual designs at arbitrarily large $`t`$ for this fixed remainder. Thus their polynomials from (6) cannot eventually exceed $`P`$.

For a balanced remainder define the variance sum
```math
 V=\|S\|_F^2-(Nr)^2/n
   =\sum_{i\ne j}S_{ij}^2-Nr^2/n.
```
For each $`r`$ there exists such a remainder with $`V\le2N^2`$. Here are explicit choices, writing $`b_1`$ for a sign column split into equal halves.
* For $`r=4d`$ with $`d\le p/2`$, use $`4dI-4A`$ for a $`d`$-regular graph on $`N`$ vertices. The off-diagonal square sum is $`16Nd\le 2N^2`$.
* For $`r=4d+1`$ use $`4dI+b_1 b_1^T-4A`$ with a $`d`$-regular graph inside each half and no cross edges. The off-diagonal square sum is $`Nn+8Nd`$, and $`n+8d-r^2/n=n+2r-2-r^2/n\le2n`$.
* For $`r=4d-1`$, $`1\le d\le p/2`$, use $`4dI-b_1 b_1^T-4A`$ for a $`d`$-regular bipartite graph across halves. The off-diagonal square sum is $`Nn+8Nd\le2N^2`$.
* Use $`NI-J-S`$ for complementary residues $`n-r`$, which preserves the variance by reflection on $`{\bf1}^\perp`$. This covers all remaining residues.

These graphs exist by taking cyclic matchings across equal parts (subdivide each half equally in the second case). The displayed matrices satisfy the required row sums and congruences.

For clarity, the polynomial $`P`$ is itself represented by a fixed balanced remainder $`S_0`$ with minimum variance $`V_0`$. Here is a direct justification. Write $`x=Nt+Nr/n`$, and normalize determinants on the right of (6) by $`x^n`$ after removing the common factor $`N/4^n`$. For positive eigenvalues with mean $`x`$ and variance sum $`V`$, the negative log of the normalized product is at least
```math
 \frac{V}{2x(x+\sqrt V)}
```
and is at most $`V/[2x(x-\sqrt V)]`$ if $`x>\sqrt V`$. Indeed integrate $`s/(1+s)`$ from zero to each relative deviation, whose magnitude is at most $`\sqrt V/x`$, and use the vanishing sum of deviations. The lower bound increases with $`V`$. For unbalanced designs AM–GM and (7) give a negative log at least $`4a/(Nx)`$. A singular design cannot beat a positive product.

For fixed dimension and residue, the constructed remainder gives an eventual lower bound for $`P`$, as polynomial comparison follows from its attainment on an unbounded sequence. The above estimates then force actual maximizers for large $`t`$ to be balanced, with bounded variance (for instance $`V\le 2N^2+1`$ eventually by strict comparison). Only finitely many integral remainders remain. One occurs infinitely often and so represents $`P`$ identically. Its variance is minimum, since any strictly smaller one would win eventually by the same estimates and is realizable along an unbounded sequence.

### Quantitative exclusions

For $`t\ge N^2`$ we have $`x\ge N^3`$, $`V_0\le2N^2`$. Hence $`4/(Nx)>V_0/[2x(x-\sqrt{V_0})]`$, excluding unbalanced anomalies. For balanced matrices any increase in variance is at least 8, since corresponding off-diagonal entries have the same parity, their square differences are divisible by 4, and each is counted twice. Also
```math
 8x>V_0\sqrt{V_0+8}+(V_0+8)\sqrt{V_0}.
```
Indeed the roots are at most $`3N/2`$, and $`(4N^2+8)3N/2<8N^3`$. Thus the log lower bound at $`V_0+8`$ exceeds the upper bound at $`V_0`$.

Finally consider equal variance. Choose an integer $`q`$ nearest $`Nr/(4n)`$ and put $`s=pt+q`$. Write the normalized polynomial in the form
```math
 Q_S(s)=\det(sI_n+S|_{{\bf1}^\perp}/4-qI_n).
```
Its value times $`N`$ is the binary Gram determinant. Its coefficients lie in $`N^{-1}\mathbb Z`$ because $`NQ_S(s)=\det((s-q)U^TU+U^TSU/4)`$, and the mod-4 pattern makes every entry of $`U^TSU`$ divisible by 4. If the shifts from $`s`$ are $`\eta_i`$, then $`\sum\eta_i^2=V_0/16+n(Nr/(4n)-q)^2\le N^2/8+n/4`$. The sum of absolute coefficients is bounded by $`\prod(1+|\eta_i|)\le C_n`$ by AM–GM and Cauchy–Schwarz. Unless identically zero, $`Q_{S_0}-Q_S`$ has positive leading coefficient at least $`1/N`$ by eventual comparison, while all lower coefficients together have absolute sum at most $`2C_n`$. For $`s>2NC_n`$ its leading term therefore prevails. This holds for $`t>8C_n`$, proving the upper bound.

At $`r=0`$, (7) and AM–GM directly exclude anomalies for all $`t`$, since Theorem 1.5 gives the product with all shifts zero. In particular $`n=3`$ is not needed in defining our maxima.

## Exact small dimensions

We prove
```math
 T(7)=2,\qquad T(11)=3.
```
In dimension seven the entire anomaly list $`(t,r)`$ is $`(1,3),(1,4),(1,5),(2,4)`$. In dimension eleven the witness for the last block has $`r=4`$.

### Reference products

In (6) write $`P=(N/4^n)\prod_{i=1}^n(Nt+e_i)`$. For $`n=7`$, $`r`$ shifts are 8 and the others 0 by [AFNW, equation (1) and the following paragraph](https://www.csun.edu/~ba70714/publications/tracemin.pdf#page=3). For $`n=11`$ the following are multiplicities, by [AFNW, Theorems 1.2–1.5](https://www.csun.edu/~ba70714/publications/tracemin.pdf#page=4).

| r | −4 | 0 | 4 | 8 | 12 | 16 |
|---|---|---|---|---|---|---|
|0|0|11|0|0|0|0|
|1|0|10|0|0|1|0|
|2|0|9|0|0|2|0|
|3|1|5|0|5|0|0|
|4|0|5|0|6|0|0|
|5|0|4|0|6|1|0|
|6|0|1|6|0|4|0|
|7|0|0|6|0|5|0|
|8|0|0|5|0|5|1|
|9|0|0|4|0|5|2|
|10|0|1|0|0|10|0|

Here are details for checking the substitution. For $`r=1,5,9`$ take the empty graph, a perfect matching, and the hexagon on six vertices, respectively. For $`r=2,6,10`$ Theorem 1.3 uses $`4t c_D(3t+d)^2/(t-1)^2`$, where $`r=4d+2`$, with $`D`$ respectively $`K_{3,3}`$, the complete graph minus a matching, and the complete graph on six vertices. The hexagon beats two triangles in third trace, and the only triangle-free cubic graph on six vertices is $`K_{3,3}`$ by the shortest-cycle argument above. The other choices are unique. For $`r=4,8`$ use Theorem 1.5 with a matching and its bipartite complement on twelve vertices. For $`r=3`$, Theorem 1.4 gives $`4(3t-1)c_D(3t+1)/(t(3t+2))`$ for a matching on twelve vertices. For $`r=7`$ it gives $`4c_D(3t+1)/(t-3)`$ for the complete graph minus a matching on twelve vertices. All denominators cancel. A matching has eigenvalues $`1,-1`$ equally often. Complementation replaces each nonconstant eigenvalue $`\lambda`$ by $`-1-\lambda`$, and the bipartite complement of a matching on twelve vertices has eigenvalues $`\pm5`$ once each and $`\pm1`$ five times each, using the two parts' constant and sum-zero spaces. The hexagon has spectrum $`2,1,1,-1,-1,-2`$ by the six roots of unity. These give the table including at removable singularities.

### Lower certificates

[binary.json](checks/binary.json) gives the binary rows, and [check_witnesses.py](checks/check_witnesses.py) checks all determinants by a subset expansion, adding one row at a time and counting inversions when appending each unused column. The determinants are lower bounds for $`G`$ that exceed $`P`$. Most of them come from a heuristic search. **They are not claimed to be the maximum**, and nothing below needs that.

| $`n`$ | $`m`$ | $`(t,r)`$ | determinant of our array | $`P(n,r,t)`$ |
|---:|---:|---:|---:|---:|
| 7 | 10 | (1,3) | 8748 | 8192 |
| 7 | 11 | (1,4) | 19683 | 16384 |
| 7 | 12 | (1,5) | 35046 | 32768 |
| 7 | 18 | (2,4) | 684375 | 663552 |
| 11 | 37 | (3,4) | 1259386000000 | 1255306865868 |

The value 684375 for 18 rows is the one reported by AFNW. The first six columns of our array have Gram $`5I+6J`$, with inner products 5 against the last column of squared norm 9. AFNW give only the determinant there, so there is no identification of their particular array.

For the 37-row certificate use twelve sign positions in parts of five and seven. In two rows the positive set is exactly the second part. For each $`i\bmod7`$ use the complement of the triple $`i+\{0,1,3\}`$ on the second part and, successively, the five pairs $`\{j,j+\delta\}\bmod5`$ on the first, where $`\delta=1`$ for $`i=0,1,2`$ and 2 otherwise. Normalize and encode as in (4). In fact $`S=4I-4{\rm diag}(A_{C_5},0_7)`$. Each first-part point occurs in 14 of the 35 balanced rows and a pair occurs 3 or 4 times. Each second-part point occurs in 20 and a pair in 10, since the triple differences cover the six nonzero residues once. A mixed pair occurs 8 times. These counts give the stated $`S`$, including the two extra rows. This example has $`a=2`$.

### Bounding the residual search

For $`n`$ nonnegative eigenvalues with mean $`x`$ and variance sum at least $`n(n-1)y^2`$, $`0\le y\le x`$, the product is bounded above by
```math
 (x+(n-1)y)(x-y)^{n-1}.\qquad\text{(9)}
```
For the actual variance use equality in the variance specification. The corresponding $`y`$ is at most $`x`$ by nonnegativity, and every eigenvalue is at most $`x+(n-1)y`$ by Cauchy–Schwarz applied to the other deviations. If the product vanishes or the variance is zero the result is immediate. Otherwise $`0<y<x`$. Interpolate $`\log u`$ by the quadratic agreeing to first order at $`x-y`$ and in value at $`x+(n-1)y`$. This quadratic majorizes the log up to the latter point, since the Hermite remainder is a positive third derivative divided by six times $`(u-x+y)^2(u-x-(n-1)y)`$. Equivalently the remainder follows by three applications of Rolle's theorem after subtracting a multiple of this cubic to create an additional zero at $`u`$. Summing uses only the first two moments, giving the bound with equality for the displayed two-point distribution. The right side decreases in $`y`$ by differentiation, so any lower bound on the variance suffices.

Use the notation in (6)–(8). The integer
```math
 M=N\|S\|_F^2-2\|g\|^2
```
gives $`W=M/N+16a^2/N^2`$. Each row of [small.json](checks/small.json) records $`N,r,t_0`$, a sequence of integer cutoffs indexed by $`a=0,1,\dots,A-1`$, and two counts. The assertion certified is no anomaly for this residue at any integer $`t\ge t_0`$.

1. At $`a=A`$, the verifier checks that AM–GM with mean $`x=Nt+L/n`$ gives at most the reference product. The mean decreases in $`a`$, so this covers every $`a\ge A`$.
2. For smaller $`a`$ and cutoff $`c_a`$, the verifier substitutes $`M=c_a+1`$ into $`y^2=\max(0,W-L^2/n)/(n(n-1))`$, rounding $`y`$ **down** to a multiple of $`1/(1000Nn)`$ by integer square root. It checks $`x\ge y`$ and (9) against the reference. This covers all larger $`M`$ too.
3. In both steps the difference of the target and the upper product is polynomial of degree at most $`n`$ in $`t`$. After clearing the common positive scale, the verifier checks that all forward differences of orders 0 through $`n`$ at $`t_0`$ are nonnegative. The Newton expansion in $`\binom{t-t_0}{j}`$ proves nonnegativity for every integer $`t\ge t_0`$.
4. It remains to inspect the entries of every possible $`S`$ with $`M\le c_a`$. The verifier [check_small.py](checks/check_small.py) does this. The details below specify the complete pruning rules.

Class size $`u`$ runs from $`a\bmod2`$ to $`N/2`$ by twos. Sort $`g`$ inside each class. Enumerate (8), charging each row $`N`$ times its minimum possible squared norm at this row sum, minus $`2g_i^2`$. The function `cheap` minimizes the remaining total charge for a prescribed remaining sum, relaxing sorting. This is a lower bound even though symmetry couples the rows.

For an individual row with prescribed sum and two types of residues mod 4, start each unspecified entry at its residue in $`0,1,2,3`$. Increase a smallest entry by 4 until the sum is attained if too small, or decrease a largest if too large. This minimizes the sum of squares. The spread remains at most 4, so transferring four from any one entry to another cannot save cost. Any other choice is obtained by such transfers from the entries needing decreases to those needing increases, with subsequent marginal costs only higher. This proves the rule used by `minimum`.

For a surviving $`g`$ set the diagonal, and budget $`\lfloor(c_a+2\|g\|^2)/N\rfloor-Nr^2`$ for the sum of off-diagonal squares. Fill the strict upper triangle in row order, charging twice the square and updating both residual row sums. Try every value in the prescribed congruence class that fits the budget. If two consecutive future columns have the same class, $`g_i`$ value and entries in all completed rows, order their entries in the current row increasingly. This loses no orbit, since one may permute these tied vertices simultaneously in rows and columns, preserving the prefix. After each choice prune only when the sum of the independent minimum costs for still unspecified entries exceeds the remaining budget. An empty unfinished row with a nonzero required sum has infinite cost. All finite budgets are far below the sentinel $`10^{12}`$ by the checked cutoff sizes and (8).

For each completed matrix evaluate
```math
 N\prod_i(Nt+e_i)-\det(U^TKU)
```
with integer fraction-free elimination. This is $`4^n`$ times the desired nonnegative difference by (6). The same forward-difference test proves the sign on the full tail. If the initial difference is negative the check starts one integer later and requires a proof of impossibility at the initial integer by one of the following tests.

* If a set of sign columns has sum of squared norm zero, the sum is zero and its inner product with every column must vanish. This excludes the extra candidates at $`(n,r,t)=(7,2,1)`$ by taking the columns with $`g_i=-4`$.
* If $`a>0`$ and all $`|g_i|=2a`$, both inequalities $`|\sum_l w_lY_{li}|\le\sum_l|w_l|\le a`$ are equalities. Hence exactly $`a`$ rows are unbalanced, all have $`|w_l|=1`$, and up to sign each is $`g/(2a)`$. Delete them. On the odd set $`B=\{i:g_i<0\}`$ in the remaining exceptions the sum of the columns must now have squared norm at least $`m-a`$, one unit per remaining row. But $`\sum_{i,j\in B}(K_{ij}-a)<m-a`$. This covers $`(7,5,2)`$ and $`(11,9,4)`$.

A separate search produced the cutoffs. The verifier takes nothing else from it. The verifier repeats the coverage proof from the cutoffs and checks both counts. With residues in increasing order starting at 1, the counts of completed matrices are $`(0,13,6,8,12,2)`$ for seven objects and $`(0,9,2,2,5,1,1,1,30,1)`$ for eleven. The second counts total five and one exceptional matrices respectively. Counts are after the stated symmetry pruning and need not be isomorphism counts. The starts for seven objects are $`(1,1,2,3,2,1)`$, and for eleven all starts are 4. Together with the witnesses and the residue-zero argument these certify the claims. For seven objects the starts leave only $`(1,3),(1,4),(1,5),(2,4)`$, and each has a witness. For eleven objects they leave only $`t\le3`$, and there is a witness at $`(3,4)`$. The size of a witness beyond $`P`$ plays no part, so larger determinants would not change $`T(7)`$ or $`T(11)`$.

To replay the exact checks with standard Python (3.10 or newer), run from the page folder with assertions enabled:

```sh
python3 -B checks/check_witnesses.py
python3 -B checks/check_small.py
```

The main lower and upper bounds are paper proofs and require no enumeration. The strengthening below uses two explicit primes checked by trial division.

## Persistence at every intermediate integer

The large examples actually have **no missing block counts up to the explicit bound**. For $`h=2^k,\ k\ge16`$, and every $`1\le t\le h/32`$, there is an anomaly for $`n=10h-1`$. We allow the residue to vary. In particular at $`t=2`$ an explicit residue is
```math
 r=8h+4(h/16384)-3.
```
We already have $`t=1`$. The construction below works throughout $`2\le t\le256`$ at that same displayed residue.

### Choice of parameters

For $`t\ge2`$, choose $`H=2^j`$ to be the smallest power of two at least $`\max(16384,64t)`$. Thus $`H\le2h`$. If $`j>14`$, then $`t>2^{j-7}\ge 9(j-1)+7`$ by induction from $`j=15`$. If $`H\ge h`$, use the original matching construction, with $`s=t-2`$ sufficient by this inequality. In (2), $`d/z<1/250`$ because $`t>256`$, and $`5z/h^2<0.4`$ as before. The fourth-trace cost divided by $`h^4`$ is still less than 7.6, which proves this case.

Otherwise write $`q=h/H\ge2`$, and omit the matching between clusters and instead put inside each of the five clusters $`H`$ disjoint copies of $`K_q`$. Put $`c=q-1`$, $`d=2h+c`$, $`r=4d+1`$. Again $`2v/5<d<p`$ and $`r<n`$.

### Realization by duplicating groups

First do Part I on $`10H`$ columns at $`t=2`$. To move to $`t`$ append $`t-2`$ copies of an order-$`10H`$ Hadamard with constant row deleted, possible by doubling order 20. Set $`D=(10t+8)H`$. This gives the desired Gram at group level for two pentagon blow-ups with no internal edges, with coefficient $`D`$ on the identity.

Repeat each column $`q`$ times, then append $`Q\otimes R`$, where $`R`$ is an order-$`q`$ Hadamard minus its all-ones row, and $`Q`$ consists of $`10H`$ orthogonal sign columns of length $`D+4`$. The identity term and the appended contribution combine to
```math
 DI_{10H}\otimes J_q+(D+4)I_{10H}\otimes(qI_q-J_q)
 = (Dq+4c)I_N-4I_{10H}\otimes(J_q-I_q).
```
This is precisely the identity term and the internal edges in (3). The other terms repeat as required. Formula (4) applies.

For $`j=14`$, $`28H+4=164024+294732`$, where 164023 and 294731 are primes congruent to 3 modulo 4. Trial division through 543 suffices for both, as implemented in the exact checker. Both orders exceed $`10H`$. Use these two arrays followed by $`t-2`$ copies of order $`10H`$. For $`j>14`$ use the binary adjustment in Part II with $`v'=10H=5\cdot2^{j+1}`$, obtaining length $`v's'+4`$ with $`s'<9(j-1)+7`$ **before** the final padding. We need to add $`D-v's'=H(10(t-s')+8)`$ rows. Since $`t-s'\ge1`$ we can do this with order $`18H`$ followed by $`t-s'-1`$ copies of order $`10H`$. Order $`18H`$ exists by doubling order 144, the tensor square of order 12, since $`18H/144=H/8`$ is a power of two. This supplies $`Q`$. 

### Comparison for the clique construction

Write $`A_F=B+M`$ with the new internal adjacency $`M`$. We have $`BM=MB=cB`$. The pentagon traces at degrees 5 and 6 are 10 and 100, respectively, by counting steps around the cycle (two ways to wind once at length five and twenty ways to return at length six per start). For $`l\ge2`$,
```math
 {\rm tr}\,M^l\le c^{l-2}{\rm tr}\,M^2=5h c^{l-1}.
```
Put $`a_0=1/H\le1/16384`$, $`b_0=z/h`$, so $`c/h\le a_0`$, $`7\le b_0\le 5H/128+3`$. By binomial expansion, $`U_l={\rm tr}\,A_F^l/h^l`$ satisfies
```math
\begin{aligned}
 U_3&\le30a_0+5a_0^2,\\
 U_4&\le30+60a_0^2+5a_0^3,\\
 U_5&\le10+150a_0+100a_0^3+5a_0^4,\\
 U_6&\le100+60a_0+450a_0^2+150a_0^4+5a_0^5<101.
\end{aligned}
```
For even $`l\ge6`$, $`{\rm tr}\,A_F^l\le d^{l-6}101h^6<2d^l\le{\rm tr}\,A_D^l`$ for the bipartite reference graph (here the graph subscript $`D`$ is as in (2)). Thus discard all even terms from 6 onward in the lower bound. For the odd terms from 7 onward sum a geometric series using the same sixth-trace estimate. By (1),
```math
 \frac{z^4}{h^4}\log\frac{c_F(z)}{c_D(z)}
 \ge 8-\frac{U_4}4-\frac{U_3 b_0}3-\frac{U_5}{5b_0}
 -\frac{101(2+a_0)}{7b_0^3(1-((2+a_0)/b_0)^2)} .
```
This is positive. In detail $`U_4/4<7.501`$. For $`7\le b_0\le27`$ the three other subtractions are less than $`0.017,0.287,0.093`$ respectively. For $`b_0\ge27`$ they are less than $`0.393,0.075,0.002`$ respectively. For the latter third-trace estimate use $`(30+5a_0)(5/128+3a_0)/3`$, and for all other estimates substitute the worst endpoints. This proves the persistence assertion.

## Extra fixed-budget checks in dimension eleven

The residues with anomalies at $`t=2`$ are **exactly** $`3,4,5,8,9`$. At $`t=1`$ we have witnesses at $`4,5,7,8,9`$ and exclusions at $`0,1,2,6,10`$. Residue 3 is undecided here. Here are the additional rows of the lower-certificate table, checked in the same way with [check_witnesses.py](checks/check_witnesses.py). Again these are lower bounds that exceed $`P`$, not claimed maxima. The searches for binary arrays are not used for any negative conclusion.

| $`m`$ | $`(t,r)`$ | determinant of our array | $`P(11,r,t)`$ |
|---:|---:|---:|---:|
| 15 | (1,4) | 52953088 | 45562500 |
| 16 | (1,5) | 100663296 | 91125000 |
| 18 | (1,7) | 390625000 | 382205952 |
| 19 | (1,8) | 738671875 | 668860416 |
| 20 | (1,9) | 1230000000 | 1170505728 |
| 25 | (2,3) | 15299781854 | 15288238080 |
| 26 | (2,4) | 24978882733 | 24461180928 |
| 27 | (2,5) | 37114057750 | 36691771392 |
| 30 | (2,8) | 120952258560 | 119092385160 |
| 31 | (2,9) | 170591256576 | 170131978800 |

The entry for 15 rows needs no search to beat $`P`$. Take a normalized Hadamard matrix of order 16, delete the constant row and column and keep any 11 columns. The Gram matrix is $`4(I+J)`$ of size 11, with determinant $`4^{11}\cdot12=50331648>45562500`$. This is the construction of [One block of weighings](#one-block-of-weighings) for $`p=3`$.

For the exclusions at **one specified** $`t`$, [single.json](checks/single.json) has records $`(r,t,\text{cutoffs},\text{count})`$. Run `python3 -B checks/check_single.py`. It uses the same exact moment and entry verification routines from [check_small.py](checks/check_small.py), with the following additional pruning justified by positive semidefiniteness.

Let $`\lambda`$ be the largest eigenvalue of the compression of $`K`$ to $`{\bf1}^\perp`$. Since $`K=Y^TY`$, the largest eigenvalue of $`K`$ is at most $`\lambda+4a/N`$, by writing $`YY^T=YHY^T+(Y{\bf1})(Y{\bf1})^T/N`$ and adding the two operator norms. Hence
```math
 \|g\|^2={\bf1}^T K^2 {\bf1}\le4a(\lambda+4a/N),\qquad
 \lambda\le Nt+L/n+\sqrt{(n-1)(W-L^2/n)/n}.
```
The last step uses Cauchy–Schwarz on the other eigenvalues as for (9). Substitute the largest allowed $`M`$, namely $`c_a`$, in $`W`$. A negative radicand rules out the branch. Otherwise use this bound on $`\sum g_i^2`$ during the row-sum enumeration. The checker clears denominators and squares only if the left side after moving the rational term is positive. A second suffix minimum for sums of squares, again relaxing the sorting condition, is valid independently of the cost minimum. Each surviving matrix is checked directly at the given $`t`$, except that four candidates at $`(r,t)=(2,1)`$ and three at $`(6,1)`$ exceed $`P`$. They are excluded because $`\bigl(\sum_{i\in I}g_i\bigr)^2\le 4a\,\|\sum_{i\in I}Y_i\|^2`$ fails for some set $`I`$ of columns (for odd $`|I|`$ the last factor may be reduced by $`m-a`$). For $`t=1`$ and $`r=1,2,6,10`$ the counts are 0, 36583, 28764 and 1213. For $`t=2`$ and $`r=1,2,6,7,10`$ they are 0, 385, 121, 1, 7. Together with the $`r=0`$ argument and the explicit rows this proves the fixed-budget statements.
