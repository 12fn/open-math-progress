# The pentagon graph state has complex tensor rank six

**Theorem.** Let $`a,b,c,d,e`$ range over bits. The tensor
```math
T_{abcde}=(-1)^{ab+bc+cd+de+ea}
```
has ordinary CP rank six over $`\mathbb C`$, with the five sites kept separate. In particular the same holds for the pure state $`|R_5\rangle=2^{-5/2}T`$.

This is the $`n=2`$ case of the gap in Schatzki, Ma, Solomonik and Chitambar, [arXiv:2209.06320v2, Theorem II.1](https://arxiv.org/pdf/2209.06320#page=3). Equations (7)–(8) give the coefficients above, since each controlled $`Z`$ changes the sign just when both bits on its edge are one. By (1), the rank is the least number of products of five one-site vectors whose weighted sum is the tensor. Nonzero scalar multiplication preserves it by rescaling the weights in both directions.

## Six products

Write $`Z_i(x)=[x=i]`$ and $`X_i(x)=(-1)^{ix}`$. Write products of vectors in site order, with juxtaposition denoting tensor product. The following is an explicit specialization of the endpoint split in [Proposition II.2](https://arxiv.org/pdf/2209.06320#page=4).
```math
T=\sum_{u,v\in\{0,1\}}
X_u Z_u X_{u\oplus v} Z_v X_{1-v}
+2\sum_{w\in\{0,1\}}Z_0 X_w Z_w X_{1-w} Z_1 .
```
Indeed, put $`P=(-1)^{ab+bc+cd+de}`$. Fixing $`u=b,v=d`$ in the first sum gives $`P(-1)^e`$. On $`a=0,e=1`$, the second sum including its coefficient gives $`2P`$ by setting $`w=c`$, and it vanishes elsewhere. The sum is $`P(-1)^{ea}`$.

## Five products are impossible

Suppose
```math
T_{abcde}=\sum_{i=1}^5 w_i A_i(a)B_i(b)C_i(c)D_i(d)E_i(e).
```
Take all one-site vectors nonzero. This loses nothing, since a zero term may be replaced by any product with weight zero. Shorter expressions can also be padded this way. All entries and weights are arbitrary complex numbers.

### One cut and a one-dimensional kernel

First consider the consecutive triple $`a,b,c`$. Apply the unnormalized Hadamard transform $`H`$ to its middle site, so $`(HB_i)(b)=B_i(0)+(-1)^b B_i(1)`$. For each three-bit string $`x=(a,b,c)`$ form the row
```math
r_x(i)=A_i(a)(HB_i)(b)C_i(c)\qquad (1\le i\le5).
```
Define a linear map $`L:\mathbb C^5\to\mathbb C^4`$ by
```math
(Lr)_{de}=\sum_i r(i)w_iD_i(d)E_i(e).
```
Directly summing over the old middle bit in $`T`$ gives
```math
(Lr_{abc})_{de}=2[b=a\oplus c]\,(-1)^{cd+de+ea}.
```
For the four even strings put $`x_j=(a,a\oplus c,c)`$ with $`j=(a,c)`$. Write $`p_j=r_{x_j}`$ and $`q_j=r_{\overline{x_j}}`$, where the bar flips all three bits. Define the decoder
```math
(Mr)_{a'c'}=\tfrac18\sum_{d,e}(-1)^{c'd+e a'+de}(Lr)_{de}.
```
Then
```math
(Mp_j)_{a'c'}=\tfrac14\sum_d(-1)^{(c+c')d}\sum_e(-1)^{(a+a')e}
=[a=a'][c=c'].
```
Thus $`Mp_j`$ is unit vector $`j`$ and $`Mq_j=0`$.

It follows that $`\dim\ker M=5-4=1`$. Choose a spanning vector $`v`$ and scalars $`\lambda_j`$ such that
```math
q_j=\lambda_j v.
```
This also applies when all $`q_j=0`$. Crucially, for each column $`i`$, the product
```math
p_j(i)q_j(i)=
A_i(0)A_i(1)(HB_i)(0)(HB_i)(1)C_i(0)C_i(1)
```
is independent of $`j`$, since the strings are antipodal.

### How many even rows are covered?

Let $`I=\{i:v(i)=0\}`$ and $`N=|I|`$. Say row $`j`$ is covered if $`p_j(i)\ne0`$ for some $`i\in I`$. Each column in $`I`$ has zero odd entries. The support of the column is the Cartesian product of the three local supports, all nonempty since $`H`$ is invertible. If a bit is free, flipping it produces both parities. Hence each such column consists of a single even vertex in its support and at most $`N`$ rows are covered.

Suppose $`j\ne k`$ are uncovered. On $`I`$ both $`p_j,p_k`$ vanish. Off $`I`$, substituting $`q_j=\lambda_j v`$ in the antipodal product identity and cancelling $`v(i)`$ gives
```math
\lambda_j p_j(i)=\lambda_k p_k(i).
```
This holds on all five columns. Applying $`M`$ gives equality of two distinct unit vectors scaled by $`\lambda_j,\lambda_k`$, forcing both scalars to be zero.

In particular if $`N\le2`$, at least two rows are uncovered, so every uncovered row has $`\lambda_j=0`$. At most $`N`$ of the four scalars are nonzero. Consequently each column outside $`I`$ has **at most $`N`$ nonzero odd entries**. No cancellation was made at a zero coordinate, and no independence of the five products was required.

### Weighted count

For this triple, score a column by adding 1 for each endpoint fixed to a single bit and 2 if the transformed middle factor is fixed to a single bit. A column with no odd entry scores 4. If $`f\ge1`$ bits are free, exactly $`2^{f-1}`$ support points are odd, by pairing along a free coordinate. Thus at most one odd entry forces score at least 2, and at most two force score at least 1.

Each column in $`I`$ scores 4. Use the bound just proved for columns outside $`I`$ when $`N\le2`$, and use only nonnegativity otherwise.

| $`N`$ | lower bound per column outside $`I`$ | lower bound on total |
|---:|---:|---:|
| 0 | 4 | 20 |
| 1 | 2 | 12 |
| 2 | 1 | 11 |
| 3 | 0 | 12 |
| 4 | 0 | 16 |
| 5 | 0 | 20 |

The last line is harmless even if the chosen spanning vector rules it out. The same calculation holds for every cyclic rotation of the sites because the formula for $`T`$ is invariant. Together the five consecutive triples require at least $`5\cdot11=55`$ points.

Now fix a term and a site. Its factor occurs twice as an endpoint and once as a middle factor. A nonzero vector fixed to one computational bit has two nonzero Hadamard coordinates. So it can score at the two endpoints or at the middle, with total contribution at most 2. Over five sites and five terms this gives at most $`5\cdot5\cdot2=50`$ points, a contradiction. This proves the theorem. $`\square`$

The count concerns exact decompositions throughout. It does not exclude limits of lower-rank decompositions.
