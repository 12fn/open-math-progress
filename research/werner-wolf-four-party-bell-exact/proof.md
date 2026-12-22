# Four exact full-correlation Bell maxima

## Statement

In the normalization of [R. F. Werner and M. M. Wolf, §§III–V and Appendix 2](https://arxiv.org/pdf/quant-ph/0102024#page=10), let $M_N$ be the supremum of the Bell expectation for row $N$, allowing any state and local dimension. In the following table $g$ is written in **ascending** powers of $T$. The theorem is that $M_N$ is the unique positive solution of $g(M_N^2)=0$ within $5\cdot10^{-13}$ of the indicated decimal, and is attained with four qubits.

| $N$ | $g(T)$ | $M_N$ rounded | degree of $M_N$ over $\mathbb Q$ |
|---|---|---|---|
| 22 | $-119072+167528T-74133T^2+10125T^3$ | 1.932428587168 | 6 |
| 279p | $-128+3T^2$ | 2.555772416985 | 4 |
| 319 | $238144-156144T+28586T^2-1847T^3+125T^4$ | 2.138892862171 | 8 |
| 360 | $-4+60T-38T^2+5T^3$ | 2.325660809285 | 6 |

In particular $M_{279}=(128/3)^{1/4}$. We also prove the upper bounds for operators commuting across sites. The finite arithmetic below is independently replayable with **check.py**, using only the Python standard library and **certificates.json**. The proof of the extrema in terms of the real parameters $r$ also has a separate Lean formalization.

## 1. Which inequalities and which optimization?

Write $s=\sum_{i=0}^3 2^i s_i$ and similarly for $j$, with digits in $`\{0,1\}`$. Define
```math
f(j)=(-1)^{\operatorname{bit}_j(N)},\qquad
\beta_s=\tfrac1{16}\sum_{j=0}^{15} f(j)(-1)^{\sum_i j_i s_i},
\qquad P_N(z)=\sum_s\beta_s\prod_i z_i^{s_i}.
```
This is the binary numbering after Eq. (9). Reversing digit order replaces $j$ by $15-j$, complementing all four index bits and hence changing signs of the associated variables. Reversing site order permutes variables. The opposite convention for the signs of binary digits negates the score. All preserve the maxima below. A deterministic assignment evaluates to $\pm f(j)$ by Walsh orthogonality, with $(-1)^{j_i}$ the ratio of its two outputs at site $i$. The classical bound is one. For an additional identification check, the smallest numbers and orbit sizes under Eq. (13), overall sign and site permutations are $(22,2048),(279,512),(319,2048),(360,1024)$, respectively. The checker forms all such images and takes the minimum and cardinality of each set. The p flag in the source refers to an orbit containing a fully permutation-invariant element. Only 279 among these four is so marked.

Here is a proof of the phase prescription of Werner and Wolf, Eqs. (20)–(23), that also treats infinite dimension without assuming eigenvectors exist. Let $X_i(j)$ be self-adjoint contractions in a unital complex C*-algebra, commuting whenever the sites differ. The Bell operator is
```math
B=\sum_s\beta_s X_0(s_0)X_1(s_1)X_2(s_2)X_3(s_3).
```
It is self-adjoint and the absolute expectation in any state is bounded by its norm. At a given site replace both choices $T$ by $T+i\sqrt{1-T^2}$ in one branch and $T-i\sqrt{1-T^2}$ in another. Positivity of $1-T^2$ and continuous functional calculus give unitaries. They commute with every element commuting with $T$, by uniform polynomial approximation. The two resulting operators average to the original by separate linearity in each site. The triangle inequality bounds the original norm by the larger branch norm. Repeating at all sites reduces the upper bound to unitary choices $X_i(j)$, which may now be non-Hermitian.

Right multiply by the unitary $`\prod_i X_i(0)^*`$. The result is $P_N(Y)$ with $`Y_i=X_i(1)X_i(0)^*`$. These commuting unitaries commute also with one another's inverses, so their closed unital star algebra is commutative. The isometric Gelfand transform sends each $Y_i$ to a function of modulus one. Thus
```math
\|B\|\le \max_{|z_i|=1}|P_N(z)|.
```
For the reverse direction take $`D(z)=\left(\begin{smallmatrix}0&\bar z\\z&0\end{smallmatrix}\right)`$ and set $X_i(0)=D(1)$, $X_i(1)=D(z_i)$ on the respective qubits. They are Hermitian involutions. The product for $s$ maps $|0000\rangle$ to $\prod z_i^{s_i}|1111\rangle$ and maps back with the conjugate coefficient. Therefore
```math
|\psi\rangle=(|0000\rangle+\tau|1111\rangle)/\sqrt2,\qquad
\tau=P_N(z)/|P_N(z)|
```
gives expectation $\operatorname{Re}(\bar\tau P_N(z))=|P_N(z)|$ (use $\tau=1$ at zero). This is the GHZ construction of Werner and Wolf up to local phase conventions. It attains the upper bound at a maximizing tuple. We specify one such tuple below.

## 2. Reducing a symmetric block

The common-phase reduction is established prior work. See [Ambainis, Kravchenko, Nahimovs and Rivosh, §3.2, Lemma 1](https://www.lu.lv/fileadmin/user_upload/lu_portal/projekti/datorzinatnes_pielietojumi/publikacijas/publ-1.pdf). We give the argument with complex coefficients since one phase is held fixed.

For a separately affine polynomial symmetric in three variables, choose a triple on the unit circles maximizing the squared modulus. Among those choose one maximizing the squared modulus of their sum. Both choices exist by compactness. If two phases $u,v$ differ, choose a unit $t$ with $t^2=uv$. Then $k=(u+v)/t$ is real since $u/t$ and $v/t$ are conjugate, and $`|k|<2`$. With third phase $w$ fixed the expression has the form $a+b(u+v)+cuv$, hence is $A+kB$ for $A=a+cuv,\ B=bt$. Replacing the pair by $(t,t)$ or $(-t,-t)$ amounts to $k=2$ or $-2$. The weighted average of the endpoint squared moduli with weights $(2+k)/4,(2-k)/4$ equals
```math
|A+kB|^2+(4-k^2)|B|^2.
```
Both weights are positive, so both replacements must also maximize the primary quantity. Using the same identity on $w+kt$ shows that their average secondary quantity strictly increases. This contradicts the tie-breaking choice. Consequently all three phases can be taken equal.

For 22, 279 and 360 put $F(u,v,w,t)=8P_N(u,v,w,t)$. For 319 use
```math
F(u,v,w,t)=8wt\,P_{319}(-1/t,u,v,-1/w).
```
This is polynomial, the change of variables bijects the tori and the factor $wt$ is unimodular. It swaps settings and flips signs at the sites of mask 9. The table below gives $F(z,z,z,t)=A(z)+tB(z)$, with coefficient vectors of the cubics in ascending powers. Before identification, the coefficient for a monomial in $k$ of the first three variables, with or without $t$, is the corresponding entry of $B$ or $A$, respectively, divided by $\binom3k$. This also verifies the required symmetry. Here $A,B$ include the scale eight.

| row | $A$ | $B$ | $a(x)$ | $b(x)$ |
|---|---|---|---|---|
|22| $(5,-3,3,3)$ | $(-3,-3,3,3)$ | $5-15x+3x^2+15x^3$ | $9+9x-9x^2-9x^3$ |
|279| $(3,-9,-3,1)$ | $(-3,-3,3,3)$ | $17-3x-9x^2+3x^3$ | $9+9x-9x^2-9x^3$ |
|319| $(1,3,3,1)$ | $(5,3,-9,1)$ | $1+3x+3x^2+x^3$ | $25-9x-21x^2+5x^3$ |
|360| $(4,0,0,-4)$ | $(-2,6,6,-2)$ | $4+12x-16x^3$ | $16-12x^2+4x^3$ |

For $|z|=1,\ x=\operatorname{Re}z$, the last two columns satisfy $|A(z)|^2=8a(x)$ and $|B(z)|^2=8b(x)$. For instance, for real coefficients $C_j$ expand
```math
|C(z)|^2=\sum_j C_j^2+2\sum_{k=1}^3 \operatorname{Re}(z^k)\sum_{j=0}^{3-k} C_j C_{j+k}.
```
The three real parts are $x,2x^2-1,4x^3-3x$. The checker instead interpolates at the four distinct real parts of $(1+im)/(1-im)$ for $m=0,1,2,3$. The coefficients of $F$ are checked directly from the binary Walsh transform. Maximizing over $t$ aligns the two summands. Since every $x\in[-1,1]$ occurs, the exact problem is now to maximize
```math
S(x)=(\sqrt{8a(x)}+\sqrt{8b(x)})/8.
```

## 3. A supporting cubic and a separate right interval

Take the root $r$ of $`f_*(r)=0`$ in the closed interval $I$ in this table. Here $p,q$ are polynomials evaluated at $r$.

| row | $`f_*(r)`$ | $I$ | $p$ | $q$ |
|---|---|---|---|---|
|22| $-5-5r+51r^2-45r^3$ | $[-.24637,-.24635]$ | $15-6r-45r^2$ | $9-18r-27r^2$ |
|279| $1-6r+3r^2$ | $[.18349,.18351]$ | $3+18r-9r^2$ | $9-18r-27r^2$ |
|319| $4-17r-49r^2+31r^3-5r^4$ | $[.16488,.16490]$ | $3+6r+3r^2$ | $9+42r-15r^2$ |
|360| $1-3r-r^2+5r^3$ | $[.37380,.37382]$ | $12-48r^2$ | $24r-12r^2$ |

All interval endpoints denote exact rationals. Opposite endpoint signs and a derivative interval excluding zero certify exactly one such root. Throughout $I$ the quantities $p,q,a(r),b(r)$ are positive. These tests use Horner evaluation on intervals with exact rational operations. Each multiplication takes the minimum and maximum of the four endpoint products, so induction proves enclosure. At the indicated root
```math
q^2a(r)=p^2b(r),\qquad q a'(r)+p b'(r)=0 .
```
The first equality follows by zero remainder modulo $`f_*`$, the second by inspection. This explains the choice of weights. We never infer global optimality merely from stationarity.

Write $y=\sqrt{8a(x)},\ z'=\sqrt{8b(x)},\ U=\sqrt{8a(r)},\ V=\sqrt{8b(r)}$. In particular $qU=pV$. For all real $y,z'$,
```math
pq(y+z')^2+(qy-pz')^2=(p+q)(qy^2+p{z'}^2).
```
Thus it suffices to maximize $C(x)=qa(x)+pb(x)$ at $r$. If $C_j$ denotes the coefficient of $x^j$, expansion around the stationary point gives
```math
C(r)-C(x)=(r-x)^2 L(r,x),\qquad L=-C_2-C_3(x+2r).
```
On $J=[-1,e]$ with $e=1$ except $e=1/2$ for 319, $L$ is strictly positive. Section 4 gives rational certificate details. One may also check $L$ at $x=-1,e$ by expanding in $r$ and bounding powers up to degree three on $I$, as in Lean. Affinity interpolates between the endpoints.

For 319, $1/2\le x\le1$, use instead
```math
6a(x)+3b(x)=81-9x-45x^2+21x^3
\le81-9x-24x^2\le72 .
```
The square identity with $(p,q)=(1,2)$ gives $(y+z')^2\le288$. At $r$, $a(r)\ge1.58$ and $b(r)\ge22.96$ by the box in the table, giving $U\ge3.5,\ V\ge13.5$ and $(U+V)^2\ge289$. This proves the remaining interval. Hence $M_N=S(r)$ for every row.

**Explicit strategies.** Use $\zeta=r+i\sqrt{1-r^2}$ and $`t=A(\zeta)\overline{B(\zeta)}/(|A(\zeta)|\,|B(\zeta)|)`$. Positivity ensures both denominators are nonzero. Use the phases $(\zeta,\zeta,\zeta,t)$ for 22, 279 and 360. Use $(-1/t,\zeta,\zeta,-1/\zeta)$ for 319. Then $tB$ has the direction of $A$. Use the original $P_N$ at these phases to form $\tau$ in §1, including for 319. This supplies all state amplitudes and local matrices as algebraic numbers.

## 4. The rational SDP duals

The irrational optimum is encoded through the comparison with a feasible point. The SDPs bound a **scaled difference** with rational objective bound zero. They operate after the analytic symmetry reduction. No rational scalar is being claimed equal to an irrational maximum.

Use six real variables $r,x,y,z',U,V$. Write
```math
D=pq\big((U+V)^2-(y+z')^2\big).
```
Impose the root equation, $qU-pV=0$ and the four square equations of §3. Work on $I\times J$ and, for the second problem for 319, on $I\times[1/2,1]$. Every phase comparison needed above is feasible, and $pq>0$. The following identities are modulo the four square equations only. Put
```math
W=(p+q)L,\qquad
H=(p+q)(qa(r)+pb(r))-36pq,\qquad G=72-6a(x)-3b(x).
```
For the main intervals the certificate is
```math
D+(qU-pV)^2=(qy-pz')^2+8(r-x)^2 W(r,x).
```
For the extra interval of 319 it is
```math
D+(qU-pV)^2=8H+(pq/2)\big((2y-z')^2+8G\big).
```
Both follow from the square identity. In the extra interval all terms on the right are nonnegative by the certificate below.

For $v\in[l,h]$ let $B_i^m(v)=\binom mi(v-l)^i(h-v)^{m-i}/(h-l)^m$, nonnegative with sum one. The JSON records the following exact dual data.

* **left** and **right** are the degree-five Bernstein coefficients in $r$ of $W(r,-1)$ and $W(r,e)$ on $I$. Interpolate in $x$ with weights $(e-x)/(1+e)$ and $(x+1)/(1+e)$. Every coefficient is positive.
* **square** is the row for $qy-pz'$ in the basis $y,ry,r^2y,z',rz',r^2z'$. Its outer product is a rational positive semidefinite Gram matrix.
* For 319 **excess**, **scale** and **tail** are positive Bernstein coefficients of $H$ (degree seven on $I$), $pq/2$ (degree four on $I$) and $G$ (degree three on the right interval), respectively.

For precision, one primal SDP per interval maximizes $\Lambda(-D)$ over real linear functionals on polynomials of total degree at most 12. Require $\Lambda(1)=1$ and $\Lambda(mh)=0$ for each equality polynomial $h$ above and monomial $m$ with $\deg(mh)\le12$. For weight $w=1$ and the Bernstein weights below impose the matrices
```math
[\Lambda(w m_i m_j)]_{i,j}\succeq0
```
using all monomials through degree $\lfloor(12-\deg w)/2\rfloor$. On the main interval take the products of degree-five $r$ and degree-one $x$ Bernstein basis elements. On the extra interval take degree-seven and degree-four $r$ basis elements and products of degree-four $r$ and degree-three $x$ basis elements. Point evaluations satisfy these conditions. The displayed identities are dual feasible at bound zero. Each term $c w h_0^2$ on the right gives a Gram block $`c\,\mathrm{coeff}(h_0)\mathrm{coeff}(h_0)^T`$ padded by zeros in the prescribed basis, including constants $h_0=1$. Equality multipliers come from subtracting $(qU-pV)^2$ and replacing the four squares by their right sides, all within the degree limit. The coefficient on the root equation can be zero. In particular the main relaxation attains zero at $x=r$. The tail only needs an upper bound of zero.

The checker expands the basis polynomials and the dual identities in the six-variable rational polynomial ring. For each monomial it removes pairs of powers of the last four variables by their square equations, then tests all remaining coefficients for zero. This verifies the dual by exact arithmetic without solving a floating-point SDP. Neither the optimizer search nor a numerical SDP solver is part of the trust base.

## 5. Identifying the numbers

Since $V=qU/p$ we have
```math
M_N^2=\frac{(p+q)^2a(r)}{8p^2}.
```
For $g$ in the first table with $d=\deg g$, the checker verifies
```math
\sum_{i=0}^d g_i \big((p+q)^2a(r)\big)^i (8p^2)^{d-i}
\equiv0\pmod{f_*(r)}.
```
It uses a narrower rational sign-change interval inside $I$ to enclose this quotient between the squares of the stated decimal endpoints, with strict margins. It verifies sign change and a nonzero derivative interval for $g$ between these squared endpoints. This also proves uniqueness there. The same intervals lie strictly inside the appropriate three-decimal rounding bins.

For the degree claim, $g$ is primitive and irreducible modulo $7,7,17,3$, respectively, with unchanged degree. The checker verifies primality, leading coefficient, and that no monic polynomial of degree one through $\lfloor d/2\rfloor$ divides the reduction, by testing all coefficient tuples. Any reducible polynomial over the finite field would have such a factor. Gauss's lemma gives irreducibility over $\mathbb Q$. Put $\alpha=M_N^2$. Its field norm in $\mathbb Q(\alpha)$ equals $(-1)^d g_0/g_d$ by the minimal polynomial. In each case this is negative or in lowest terms has a nonsquare numerator or denominator, as checked by integer square roots. A square in the field would have square norm. Thus $X^2-\alpha$ is irreducible over $\mathbb Q(\alpha)$ and $M_N$ has degree $2d$. In particular the primitive polynomials $g(X^2)$ specify the maxima without extraneous lower-degree factors.
