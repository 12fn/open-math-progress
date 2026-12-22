# Exact optimization of the four-site full-correlation table

**Theorem.** For the polynomial in §1 the maxima are precisely those in [README.md](README.md). The 39 Werner–Wolf orbits have 14 distinct maxima. Each is attained by the phases constructed below, with a four-qubit GHZ realization. The same bounds hold in the commuting-site model.

This is a paper proof with small exact certificates. The [checker](check.py) uses only the Python standard library. The three data files are [table.json](table.json), [maps.txt](maps.txt) and [grams.json](grams.json). All polynomial coefficient lists are in increasing powers. The proof treats all rows directly, including the four in [the base case](base/proof.md).

## 1. A real form in five interchangeable slots

Let $u=\sum_{j=0}^3 2^j u_j$, and likewise for $s$. Put
$$
 f_N(u)=(-1)^{\mathrm{bit}_u(N)},\qquad
 \beta_s=2^{-4}\sum_{u=0}^{15}f_N(u)(-1)^{s\cdot u},\qquad
 P_N(z)=\sum_{s=0}^{15}\beta_s\prod_{j=0}^3 z_j^{s_j}.
$$
Here $s\cdot u$ is the binary dot product. We maximize $|P_N|$ for four independent unit phases. The classical normalization is one, since $P_N((-1)^{u_j})=f_N(u)$ by Walsh orthogonality.

Take real unit vectors $v_j=(c_j,s_j')$ for $0\le j\le4$, with components indexed by 0 and 1. Write $h_j=c_j+i s_j'$ for each of the five slots and $z_j=h_j^2$ for $j<4$. This covers the full torus. The two Walsh factors $(1+z_j)/2$ and $(1-z_j)/2$ equal $h_j c_j$ and $-i h_j s_j'$. Thus
$$
 P_N(z)\Big/\prod_{j<4}h_j=\sum_u f_N(u)(-i)^{|u|}\prod_{j<4}v_j[u_j]
$$
with $|u|$ the Hamming weight. The absolute value of this quotient is the maximum real part after multiplication by $\bar h_4$. Only strings of even total weight survive. For the set $E$ of even five-bit strings define
$$
 C_N(x)=(-1)^{|x|/2}f_N(x\bmod 16),\qquad
 F_N(v)=\sum_{x\in E} C_N(x)\prod_{j=0}^4 v_j[x_j].
$$
It follows that $M_N=\max |F_N|$. Flipping one vector reverses the sign, and compactness gives existence. In particular, any tuple attaining the real bound in absolute value gives maximizing phases by squaring its first four complex coordinates. This argument includes all zero components.

### Transport between rows

On $E$, projection to the low four bits is bijective. Any permutation of the five bits induces a permutation of the 16 signs, since the weight factor is unchanged. Translation by any $a\in E$ changes the exponent $|x|/2$ modulo 2 by $|a|/2+a\cdot x$. This is an affine sign change, realizable by coordinate signs and an overall sign. In detail, a line $n,N,p,a,k,b$ of [maps.txt](maps.txt) asserts, for all $x\in E$,
$$
 C_N(x)=(-1)^{b+k\cdot x}C_n(y),\qquad y_i=x_{p_i}\mathbin{\mathrm{xor}}a_i.
$$
Read $p$ as a string of five digits in order $p_0,\ldots,p_4$, and $a,k$ as decimal masks with bit 0 first. The column headed c is $b$. If $w$ is a maximizing tuple for seed $n$, set
$$
 v_{p_i}[d]=(-1)^{k_{p_i} d} w_i[d\mathbin{\mathrm{xor}}a_i],\qquad d=0,1.
$$
Substitution gives $F_N(v)=(-1)^b F_n(w)$. The change is bijective on unit vectors, proving equality of the two global maxima. For $n=N$ use the identity. The checker verifies every map at all 16 strings. For example, seed 4110 yields 360 by just the permutation 01342, and yields 287 by $p=01234,a=20,k=3,b=0$.

The original group acts on $f_N$ by translation on four bits, multiplication by any character, overall sign and site permutations, as in [Werner and Wolf, Eq. (13)](https://arxiv.org/pdf/quant-ph/0102024). These are the operations just described with permutations fixing bit 4. The checker starts at the least unseen word and closes under each one-bit translation, one-bit character, negation and adjacent site interchange until no new word appears. These involutions generate the original group. The resulting 39 disjoint sets exhaust all 65,536 words. Their minima are the row numbers in the result.

The subgroup of translations and affine signs on $E$ is normalized by all five-slot permutations. Every character on $E$ can be represented with zero fifth bit in its mask by adding the all-ones mask if necessary. Thus for each seed the enlarged orbit decomposes into original orbits obtained by trying the five choices of the bit to forget, since the other four may be permuted freely. The checker moves each possible bit into position 4 and looks up the original minimum. It checks this set against each family in table.json, and checks disjoint coverage. There are 21 families. We use seeds convenient for the proof, some larger than the minimum.

### Quantum interpretation

The phase reduction and GHZ realization are due to [Werner and Wolf, §§IV–V](https://arxiv.org/pdf/quant-ph/0102024). For clarity, put
$$
 D(z)=\begin{pmatrix}0&\bar z\\z&0\end{pmatrix},\quad
 X_j(0)=D(1),\quad X_j(1)=D(z_j),\quad
 \tau=P_N(z)/|P_N(z)|.
$$
The Bell operator $\sum_s\beta_s\prod_j X_j(s_j)$ maps $|0000\rangle$ to $P_N(z)|1111\rangle$ and back with conjugate coefficient. The state $(|0000\rangle+\tau|1111\rangle)/\sqrt2$ attains $|P_N(z)|$. At our maxima the denominator is at least one.

Conversely, for self-adjoint contractions commuting across sites, replace each $X_j(t)$ by $X_j(t)\pm i\sqrt{1-X_j(t)^2}$. Each replacement is unitary by functional calculus and the replacements commute across sites. Averaging the two signs independently by site, using the same sign for both choices there, recovers the original Bell operator by multilinearity. Its norm is at most the largest unitary branch norm. In each branch right multiplication by $\prod_j X_j(0)^*$ gives $P_N$ evaluated at the commuting unitaries $X_j(1)X_j(0)^*$. They commute with each other's inverses. The commutative continuous functional calculus bounds this norm by $M_N$. This also covers arbitrary local dimensions.

## 2. Rational squared values

Here and below $T=M_N^2$. The following table gives unnormalized pairs $(1,t_i)$ in slot order 0 through 4. Divide each by its Euclidean norm. Write $h=\sqrt2$, $a=(\sqrt{11}-\sqrt3)/2$, $b=(-\sqrt{11}-\sqrt3)/2$. The last column records the two verified Gram ranks, with two elementary exceptions proved below.

| Seed | Rows | $T$ | $(t_0,t_1,t_2,t_3,t_4)$ | Ranks |
|---:|---|---:|---|---|
|0|0|1|$(0,0,0,0,0)$|elementary|
|3|3, 6|$25/9$|$(0,1/h,1/h,1/h,1/h)$|6, 6|
|15|15, 105|2|$(0,0,1,1,1)$|4, 4|
|23|23, 278|5|$(1,1,1,1/2,-1)$|7, 7|
|25|25, 367|3|$(a,a,b,1/\sqrt3,b)$|6, 6|
|27|27, 30, 363|3|$(1,h-1,h+1,1/h,-1)$|5, 5|
|60|60, 1632|2|$(0,0,1,-1,1)$|2, 2|
|129|24, 383|4|$(1,1,1,0,1)$|elementary|
|300|300, 317, 318|4|$(1,0,1,-1,-1)$|7, 7|
|301|301|$25/9$|$(0,h,1/h,h,-1/h)$|4, 4|
|831|831, 1647|4|$(0,1,1,1,-1)$|6, 6|
|854|854, 874|4|$(1,-1,-1,1,0)$|6, 6|
|857|857|2|$(0,0,1,1,-1)$|1, 1|
|6014|6014|8|$(1,1,1,1,1)$|7, 7|

For each seed $n$ the checker expands the identity
$$
 \left(\sum_{x\in E} C_n(x)\prod_{i:x_i=1}t_i\right)^2
 = T\prod_i(1+t_i^2).
$$
For seed 25 divide each $t_i$ by $\sqrt3$ to work with $\sqrt{33}$ and account for the common factor by even degree. The other rows need at most $\sqrt2$. The check is a zero polynomial remainder modulo $X^2-33$ or $X^2-2$.

### Global upper bounds by two small matrices

For $j=0,1$ let $L_j$ be the increasing list of $0\le u<16$ with $|u|\equiv j\pmod 2$. Define the column $m_j$ with entries $\prod_{i<4}v_i[u_i]$ for $u\in L_j$, and $q_j$ with entries $C_n(u+16j)$ in the same order. Maximizing over the last vector gives squared norm $\sum_j(q_j^t m_j)^2$. The certificate for seed $n$ is the exact polynomial identity
$$
 T\prod_{i<4}\|v_i\|^2-\sum_j(q_j^t m_j)^2
 =\frac{1}{d}\sum_j m_j^t G_j m_j,\qquad G_j\succeq0.\qquad\text{(1)}
$$
[grams.json](grams.json) gives $[d,\text{rows}]$ with $d>0$ and the eight rows of $G_0$ followed by the eight of $G_1$. The denominators are 9 for 3, 25 and 301 and 1 otherwise. The checker performs the following finite tests for every matrix.

1. Check symmetry. For each ordered pair $(u,v)$ in each parity block add the corresponding entry of $G_j/d+q_jq_j^t-TI$ to the bin indexed by the four ordinary sums $u_i+v_i$. These are the exponents of second components, with complementary first-component exponents. All bins vanish. Indeed $\sum_j m_j^t m_j=\prod_{i<4}\|v_i\|^2$, so this verifies every coefficient of (1).
2. If the top left entry is $r>0$, write the quadratic form as $r(x+w^ty/r)^2+y^t(H-ww^t/r)y$ where $w$ and $H$ are the remaining column and block. Recurse on the indicated Schur complement. For $r=0$ require the entire first row to vanish and drop that row and column. Reject $r<0$. These rational operations finish with empty blocks. The number of positive pivots gives each rank.

This proves the upper bounds everywhere, including contacts of positive dimension if present. For example, the two matrices for 857 are outer products of $(1,1,1,1,1,1,-1,-1)$ and $(1,-1,-1,1,1,-1,1,-1)$ with themselves respectively. The certificates for 27, 300 and 301 use the same test. For seed 0 the original polynomial is identically one. We handle 129 in §3.

## 3. Symmetric blocks and one-variable objectives

We first justify equal vectors within a symmetric block. This is a real version of the common-phase reduction used in [the base proof, §2](base/proof.md). At an absolute maximum of a real multilinear form, choose among all maximizers one maximizing
$$
 \sum_{B}\left\|\sum_{i\in B} v_i v_i^t\right\|_F^2,
$$
where the specified disjoint blocks $B$ are each symmetric and the norm is Frobenius. Both choices exist by compactness. Suppose $v,w$ in one block are not parallel. Put $e=(v+w)/\|v+w\|$, $d=(v-w)/\|v-w\|$, $p=\|v+w\|^2/4$. Then $e,d$ are orthogonal and $0<p<1$. The symmetric bilinear slice $H$ obeys
$$
 H(v,w)=p H(e,e)-(1-p)H(d,d).
$$
The triangle inequality at the global maximum forces both replacements $(e,e)$ and $(d,d)$ to maximize absolute value too. But $vv^t+ww^t=2pee^t+2(1-p)dd^t$. Strict convexity of squared norm gives a strict increase in the weighted average of the secondary objective, a contradiction. Thus vectors within each block are parallel, and individual sign flips make them equal while preserving absolute value.

In the rest of the proof a string such as 014 names the slots 0, 1 and 4. For each indicated block structure the checker verifies that $C_n(x)$ depends only on the count of ones in each block. After identification the corresponding monomial coefficient is the sum of those entries. The checker uses these sums to verify the squared expressions for five or four equal slots, the squared eigenvalue terms for a triple and a pair, and the singleton coefficients for two pairs. Write $(c,s)$ for a repeated unit vector.

### Five equal slots and four equal slots

For 1 and 59520 all five slots can be equal. Seed 59520 represents 279. Put $y=c^2$ in $[0,1]$. The forms are respectively $-c^5-10c^3s^2+5cs^4$ and $c^5-10c^3s^2-5cs^4$. Their squares are
$$
 A_1(y)=y(5-20y+14y^2)^2,\qquad A_{59520}(y)=y(6y^2-5)^2.
$$
At the chosen root of §4 take $c=\sqrt y,s=\sqrt{1-y}$.

For 129 the block is 0124. With $u=2cs$ and $x=c^2-s^2$, the coefficients of the remaining vector are $-1-u^2$ and $-2ux$. Their squared norm equals $4-3(1-u^2)^2\le4$, with equality as in §2.

### A triple and a pair

For these three seeds the blocks are 014 and 23. Write $y=s^2$ on the triple. The pair gives the quadratic form of a real symmetric two by two matrix with entries $a,b,d$ (off-diagonal $b$).

| Seed | Rows | $a$ | $b$ | $d$ |
|---:|---|---|---|---|
|14|7, 22|$c(1+2y)$|$s(4y-3)$|$c(4y-1)$|
|2177|280, 319|$-c(1+2y)$|$-s(3-2y)$|$c(4y-1)$|
|4110|287, 360|$c(1+2y)$|$s(4y-3)$|$c(1+2y)$|

The largest absolute eigenvalue is $\sqrt{U}+\sqrt{V}$, where $U=((a+d)/2)^2$ and $V=((a-d)/2)^2+b^2$. This value depends only on $y\in[0,1]$.

| Seed | $U$ | $V$ |
|---:|---|---|
|14|$9(1-y)y^2$|$(1-y)^3+y(4y-3)^2$|
|2177|$(1-y)^3$|$9(1-y)y^2+y(3-2y)^2$|
|4110|$(1-y)(1+2y)^2$|$y(4y-3)^2$|

At the winning parameter take $c=\sqrt{1-y}$ and $s=\sqrt y$. Put $m=(a+d)/2$ and take $\lambda=m+\sqrt V$ for $m\ge0$, $m-\sqrt V$ otherwise. Use $(b,\lambda-a)$ normalized for each member of the pair. This is an eigenvector by the characteristic equation and $b\ne0$ on the winning intervals.

### Two pairs and a singleton

For a unit vector $(c,s)$ repeated in the first pair let $(x,u)=(c^2-s^2,2cs)$, and similarly write $(z,v)$ for the second pair. These range independently over two full circles. Write $(A,B)$ for the coefficients of the singleton, which therefore contributes the maximum $\sqrt{A^2+B^2}$. In computing a witness always set the singleton to $(A,B)$ normalized. The chosen doubled angles have nonnegative sines, so a pair with first doubled coordinate $x$ is realized by repeating $(\sqrt{(1+x)/2},\sqrt{(1-x)/2})$, and similarly for $z$.

**Seed 281, rows 281, 282, 303.** The pairs are 01 and 23. Direct summation gives
$$
 (A,B)=(-x-uv,v-uz),\qquad A^2+B^2=1+v^2+2uv(x-z).
$$
For fixed $t=|x|, b=|z|$, the largest value uses $x=t,z=-b$ and $u,v\ge0$, since $|x-z|\le t+b$. Thus the squared objective is
$$
 1+(1-b^2)+2\sqrt{1-b^2}\sqrt{1-t^2}(t+b).
$$
For each $b\in[0,1]$ we may maximize $\sqrt{1-t^2}(t+b)$ on $[0,1]$. Its derivative in the interior has the sign of $1-2t^2-bt$, strictly decreasing from positive to negative. This prescription still works when the prefactor vanishes at $b=1$. Hence $b=(1-2t^2)/t$ and $1/2\le t\le1/\sqrt2$, parametrizing the entire range of $b$. Put $y=\sqrt{4t^2-1}\in[0,1]$. Using $1-b^2=(1-t^2)y^2/t^2$ and $t+b=(1-t^2)/t$, the squared objective becomes
$$
 W_{281}(y)=1+\frac{(3-y^2)(2y^2+(3-y^2)y)}{2(1+y^2)}.
$$
For attainment use $t=\sqrt{1+y^2}/2$ and the signs above. In particular the winning $y$ is $(\sqrt{10}-1)/3$.

**Seed 1102, rows 283, 286.** The pairs are 04 and 23. Here
$$
 (A,B)=(K-uv,u+v),\qquad K=1-(1+x)(1-z)/2.
$$
For fixed $x,z$ the only sign-dependent term of $A^2+B^2$ is $2(1-K)uv$. Hence take $u,v\ge0$. Write $(x,u)=(\cos\alpha,\sin\alpha)$ and $(-z,v)=(\cos\beta,\sin\beta)$ with $0\le\alpha,\beta\le\pi$. Set
$$
 y=\cos((\alpha+\beta)/2),\qquad d=\cos((\alpha-\beta)/2).
$$
Then $-1\le y\le1$ and $|y|\le d\le1$, since the absolute half-difference is at most the half-sum and its supplement. We have $(1+x)(1-z)=(y+d)^2$, $uv=d^2-y^2$ and $u+v=2d\sqrt{1-y^2}$. The squared objective is
$$
 H(y,d)=(1+y^2/2-yd-3d^2/2)^2+4(1-y^2)d^2.
$$
At fixed $y$ its second derivative in $d$ equals $2+9(3d-y)(d+y)>0$. The maximum on the allowed interval occurs at an endpoint. At $d=|y|$ we have $uv=0$ and $|K|\le1$, so the value is at most 2. Equivalently the endpoint is realized by taking one of the angles to be 0 or $\pi$. At $d=1$ we may take $\alpha=\beta$ for every $y$, yielding
$$
 W_{1102}(y)=(y^2-2y-1)^2/4+4(1-y^2).
$$
It already exceeds 2 at zero. Thus only this function needs maximization. At its winning root use $x=y,z=-y$, with both sines nonnegative.

## 4. Exact comparison of the remaining candidates

This section gives the complete finite calculus check for the seven seeds with irrational squared maximum. Write $I_j=(j/1000,(j+1)/1000)$. In the table, the winning parameter for the construction in §3 is the unique root of $f$ in the **bold** interval. The domain is $[L,1]$, with $L=-1$ for 1102 and 0 otherwise.

| Seed | $f(y)$ | All interior root intervals $j$ | Sign variations |
|---:|---|---|---:|
|1|$14y^2-12y+1$|93, **763**|2|
|59520|$6y^2-1$|**408**|1|
|281|$3y^2+2y-3$|**720**|1|
|1102|$y^3-3y^2-7y+1$|**135**|1|
|14|$90y^3-186y^2+121y-24$|**376**, 766, 923|3|
|2177|$20y^4+22y^3-14y^2-21y+9$|**417**, 710|2|
|4110|$20y^3-28y^2+10y-1$|175, **313**, 911|3|

For the first four rows let $A/B$ be the squared objective from §3. Use $B=1$ except $B=1+y^2$ for 281. The polynomial $A'B-AB'$ is $f$ times the following respective factors,
$$
 5(5-20y+14y^2),\quad 5(6y^2-5),\quad
 (y^2-2y-1)(y^2+3)/2,\quad 1.
$$
In the first two cases the extra roots give value zero. The third extra factor has no root in $[0,1]$. The denominators are strictly positive.

For the last three rows of the table the objective before squaring is $\sqrt U+\sqrt V$. By the expressions in §3, zeros of either radicand can only occur among $0,3/4,1$. Elsewhere an interior maximum satisfies $U'\sqrt V+V'\sqrt U=0$. The polynomial
$$
 U'^2 V - V'^2 U
$$
is $f$ times, respectively,
$$
 81 y^3(4y-3),\quad 9(y-1)^3,\quad
 9(4y-3)^2(1+2y)^2.
$$
Thus endpoints, $3/4$ and all the listed roots suffice, even if squaring added candidates. Each bold interval has $U,V>0$ and $U'V'<0$, so its root satisfies the unsquared equation. There the exact squared value is $A/B$ with
$$
 A=U(U'-V')^2,\qquad B=U'^2.
$$
Indeed $\sqrt V=-V'\sqrt U/U'$ there. We only use this formula for the winning root.

### Arithmetic details

The following checks in [check.py](check.py) certify the root counts, strict comparisons and rounding. Here $g$ is from the result table, $l,h$ are the printed center minus and plus $5\cdot10^{-13}$, and $d=\deg g$.

1. For each $f$ form $(1+X)^{\deg f} f((L+X)/(1+X))$. Count sign changes ignoring zeros. The last column is the result. Descartes' rule gives that upper bound on the number of roots in $(L,1)$ counting multiplicity. Opposite signs at the endpoints of every listed interval give the matching lower bound. The checker also excludes derivative zero on each interval and checks $f(L)f(1)\ne0$.
2. All interval evaluations use rational Horner arithmetic on closed boxes. For a product use the minimum and maximum of the four endpoint products. Bilinearity gives enclosure on the rectangular product, so induction proves enclosure for the whole evaluation. For the first four seeds the endpoint values and every nonwinning interval satisfy $A<l^2 B$ using the upper bound for $A$ and lower bound for $B$. For the last three seeds use the **original** $U,V$ on every nonwinning box and at $0,3/4,1$. If $u,v$ are the resulting upper bounds, the tests are $l^2>u+v$ and $(l^2-u-v)^2>4uv$, proving $\sqrt u+\sqrt v<l$. The endpoint bound 2 for the other branch of 1102 is also below $l^2$.
3. Bisect the winning interval 80 times by signs, stopping at an exact midpoint root if encountered. With $[a,b]$ and $[c,e]$ enclosing $A$ and $B$ on this smaller box, the checker verifies $c>0$ and
$$
 l^2 e<a\le b<h^2 c.
$$
This gives an attained value exceeding every other candidate. The derivative factorizations and compactness now give the claimed global maxima.
4. For each winning parameter the checker takes the polynomial remainder
$$
 \sum_{i=0}^d g_i A^i B^{d-i} \pmod{f}
$$
and obtains zero. Hence $g(T)=0$. For the rational cases $T=-g_0/g_1$ is used directly in (1) and the witness check. For every result row, $g(l^2)g(h^2)<0$ and the interval for $g'$ on $[l^2,h^2]$ excludes zero. All $l$ are positive, so each box isolates exactly one positive maximum solving the equation. The boxes are pairwise disjoint. The maps and the shared rational bounds give every equality within a row of README.md, and separation excludes any further equalities.

For completeness the primitive polynomials are minimal up to scalar. For the seven seeds in the order of the root table, use the primes $5,7,7,3,7,17,3$ respectively. Each leading coefficient stays nonzero, and division modulo the indicated prime by every monic polynomial of degree 1 through $\lfloor d/2\rfloor$ gives a nonzero remainder. This proves irreducibility by reduction and Gauss's lemma. Moreover the field norm $(-1)^d g_0/g_d$ of $T$ is negative or a rational nonsquare in each of these cases, as checked by integer square roots on the reduced fraction. Since norms preserve squares, $T$ is not a square in $\mathbb Q(T)$, so $M_N$ has degree $2d$. The rational $T$ cases give $M_N=1,\sqrt2,5/3,\sqrt3,2,\sqrt5,2\sqrt2$ directly.

## 5. Reproduction and scope

From this directory run the following offline commands.

~~~sh
./run.sh python -B check.py
./run.sh python -B strategy.py
./run.sh python -B strategy.py 27 300 301 857
~~~

The first command is the certificate verification. The second evaluates the constructed phases numerically in the original complex double sum for every row. With row arguments it prints the four $z_j$ and $\tau$ as real and imaginary pairs. This decimal replay is a separate consistency test. The preceding exact formulas and checks establish attainment.

The proof uses the elementary reductions in §§1–3 and the finite calculations above. It needs no assertion about the uniqueness of the phases, the dimension of any stationary set or the accuracy of numerical optimization. The [search notes](NOTES.md) separate the optional discovery code from the verifier.
