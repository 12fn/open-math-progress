# A proof of the 7-adic congruence for restricted overpartitions

[Alanazi and Saikia, arXiv:2612.27900v1, p. 24](https://arxiv.org/pdf/2612.27900v1#page=24) state

> **Conjecture 7.2.** For all $k\geq 1$ and all $n\geq 0$, we have
> ```math
> \overline{P}_{7,4}\bigl(4\cdot7^k(n+1)-1\bigr)
> \equiv 0\pmod{7^{1+\lfloor k/2\rfloor}}.
> ```

We prove this statement. The main point is a basis arranged in blocks of six. At infinity, reduction modulo 7 forces $U_7$ to lower the block index. At the cusp zero, the principal part of $U_7$ is especially simple. It gives a second bound on transitions between blocks, including the extra factor of 7 needed when the block index increases by two.

We use $\mathbb Z_{(7)}$ for the rationals integral at 7 and $v$ for $v_7$, with $v(0)=+\infty$. Reduction of series is coefficientwise. All finite calculations below can be checked by running `python3 check.py` with `certificate.json`. Section 7 gives the full numerical witness and a short recipe for verifying it.

## 1. The input and its cusps

Put $q=e^{2\pi i z}$, $f_d=\prod_{j\ge1}(1-q^{dj})$, $\eta_d=\eta(dz)=q^{d/24}f_d$. Use the ordered list
```math
\mathcal D=(1,2,4,8,7,14,28,56),\qquad [r]=\prod_{d\in\mathcal D}\eta_d^{r_d}.
```
With four entries use just the first four indices. Each part size $j$ prime to 7 contributes $(1-q^j)^{-1}$ and, if $4\nmid j$, the additional factor $1+q^j$. Part sizes divisible by 7 are excluded. Thus, as in (1.1) of the paper,
```math
F=q\sum_{n\ge0}\overline P_{7,4}(n)q^n
=q\frac{f_2 f_7^2 f_4 f_{56}}{f_1^2 f_{14} f_8 f_{28}}
=[-2,1,1,-1,2,-1,-1,1].
```
Write $U_m f=m^{-1}\sum_{j=0}^{m-1}f((z+j)/m)$, extracting the coefficients with indices divisible by $m$ and dividing those indices by $m$. Put
```math
G=U_4 F,\qquad U=U_7,\qquad
U^k G=\sum_{s\ge1}\overline P_{7,4}(4\cdot7^ks-1)q^s. \tag{1}
```

### Modular facts and conventions

We recall the standard [eta quotient theorem (Savitt, Theorem 1.1)](https://arxiv.org/pdf/2507.16225#page=2) and [Ligozat cusp order formula (as in Rouse and Webb, p. 2)](https://arxiv.org/pdf/1311.1460#page=2). For indices dividing $N$, if $w=\frac12\sum r_d$ is integral and $\sum d r_d$ and $\sum (N/d)r_d$ are both multiples of 24, the quotient has weight $w$ on $\Gamma_0(N)$ and character given by the Kronecker symbol with numerator $(-1)^w\prod d^{r_d}$ up to squares. The quotient is meromorphic at cusps and has no interior zeros or poles. At a reduced cusp $a/c$ its order in the parameter of width $w_N(c)=N/\gcd(N,c^2)$ is
```math
\frac1{24}\sum_d r_d\,s_N(c,d),\qquad
s_N(c,d)=w_N(c)\frac{\gcd(c,d)^2}{d}.                         \tag{2}
```
Moreover the exponents beyond the leading one differ from it by nonnegative integral combinations of the $s_N(c,d)$. Indeed, after a matrix taking infinity to $a/c$, the matrix giving $dz$ in the eta argument has determinant $d$ and first column of gcd $\gcd(c,d)$. Factoring off an integral unimodular matrix on the left gives upper triangular diagonal entries $\gcd(c,d),d/\gcd(c,d)$. The eta transformation law now gives the stated steps from the Euler factors, with roots of unity in the coefficients. The weight factor cancels in the slash operation.

We use the standard cusp classification and [genus formula for $X_0(N)$](https://arxiv.org/pdf/math/0006096#page=2). At levels 8 and 56 each divisor $c$ of $N$ labels just one cusp, represented by $1/c$, since $\gcd(c,N/c)\le2$. A general reduced denominator $d$ gives label $\gcd(d,N)$. The labels 1 and $N$ represent zero and infinity. Neither curve has elliptic points, by the obstructions modulo 4 and 2 to roots of $x^2+1$ and $x^2+x+1$, respectively. The indices $N\prod_{p\mid N}(1+1/p)$ are 12 and 96. Thus $`1+\mathrm{index}/12-\#\mathrm{cusps}/2`$ gives genera 0 and 5.

Formula (2) and the eta criterion give $F$ weight zero at level 224 with character $\chi(d)=(\frac7d)$ of conductor 28. At level 56 this character is trivial on cusp stabilizers, since $28\mid c w_{56}(c)$ at each cusp and $\chi(-1)=1$. The exponents there are integral. Likewise the character $(\frac{-1}{d})$ at level 8 is trivial on the positive parabolic generators since $4\mid c w_8(c)$.

Both $U_4$ from level 224 and $U_7$ from level 56 give weight-zero functions at level 56 with the same character. To see this, let $`\gamma=\left(\begin{smallmatrix}a&b\\ c&d\end{smallmatrix}\right)\in\Gamma_0(56)`$ and $`M_j=\left(\begin{smallmatrix}1&j\\0&m\end{smallmatrix}\right)`$ for $m=4,7$. Choose $j'$ modulo $m$ by $(a+jc)j'\equiv b+jd\pmod m$. This permutes the residues since $m\mid c$ and $a,d$ are units modulo $m$. Then $M_j\gamma M_{j'}^{-1}$ is integral of determinant 1 with lower row $(mc,d-cj')$, giving exactly the required level and character. Meromorphy at cusps also follows from the next calculation.

### Pole bounds

The orders of $F$ at level 224 are
```math
\begin{array}{c|rrrrrr|rrrrrr}
c&1&2&4&8&16&32&7&14&28&56&112&224\\ \hline
\mathrm{ord}_c F&-11&1&1&-1&-1&-1&11&-1&-1&1&1&1 .
\end{array}
```
When computing $U_m$ at $1/c$, the $j$-term uses denominator $d=mc/g$, $g=\gcd(1+jc,m)$. Its exponents at level $N$ in the input are scaled by
```math
\frac{g^2 w_{56}(c)}{m w_N(d)}.                                \tag{3}
```
This follows by the same triangular factorization, now with determinant $m$ and first-column gcd $g$. For $U_4$ the resulting minimum bounds, before using integrality, are
```math
\begin{array}{c|rrrr|rrrr}
c&1&2&4&8&7&14&28&56\\ \hline
G&-11&-1/2&-1/4&-1/4&-1&1/2&1/4&1/4 .
\end{array}
```
At label 7 the constant term is zero. Indeed the terms using denominator 7 have positive order, and those using 14 or 28 start at order $-1$ in the source with all steps in (2) at least 2. No scaling introduces an exponent zero. This holds at every representative of label 7, since a change of representative acts on the expansion by a nonzero scalar and a translation of the local argument.

For $U$ at any $7\mid c$ all terms have label $c$ and scale $1/7$. At $7\nmid c$ one term has label $c$ and scale 7, and the other six have label $7c$ and scale 1. In particular $UG$ vanishes at all four labels $7,14,28,56$, including label 7 by the constant-term observation and integrality.

Let $V(M)$ be the space of weight-zero functions of level 56 and character $\chi$, holomorphic in the upper half-plane, vanishing at these four labels, with no poles except possibly one of order at most $M$ at label 1. Constants at labels $2,4,8$ are allowed. We have proved
```math
UG\in V(77),\qquad UV(M)\subseteq V(7M)\quad(M\ge0).           \tag{4}
```

Write $W_N f(z)=f(-1/(Nz))$ and $W=W_{56}$, and use $\operatorname{pp}$ for the strictly negative powers of $q$. For $f\in V(M)$,
```math
\operatorname{pp} WUf=\tfrac17 \operatorname{pp} (Wf)(7z).     \tag{5}
```
The $j=0$ summand gives the displayed expression and the rest approach $j/7$, where $f$ is holomorphic. With $f=G$ the same equality holds for pole orders $\ge2$ since those other terms have at most a simple pole by (3) at $0/1$ (replace $1+jc$ there by $0+jc$ in the gcd). Similarly $\operatorname{pp} WG=\tfrac14\operatorname{pp} W_{224}F$, since the other terms approach cusps of denominator 2 or 4 where $F$ vanishes.


## 2. A coordinate at level 8

Use the four weight-one forms $T_j$ given by the rows
```math
\begin{array}{c|rrrr}
&1&2&4&8\\ \hline
T_1&4&-2&0&0\\
T_2&-4&10&-4&0\\
T_4&0&-4&10&-4\\
T_8&0&0&-2&4
\end{array}
```
in eta notation. By (2) and the eta criterion they all have character $(\frac{-1}{\cdot})$, and $T_j$ has a simple zero at label $j$ and no other zeros or poles. Put
```math
T=T_1,\quad L=T_8,\quad x=L/T=q+O(q^2),\quad y=1/x.
```
Since $x$ has a unique pole, of order one, it gives a coordinate on $X_0(8)$. A function with only a pole at label 1 of order at most $r$ is a polynomial in $x$ of degree at most $r$. Comparing constant and linear terms therefore gives
```math
T_2/T=1+8x,\qquad T_4/T=1+4x.
```
Writing $`D=q\,d/dq`$ and $S(X)=X(1+8X)(1+4X)$, we have
```math
Dx=T^2 S(x).                                                    \tag{6}
```
Indeed $Dx$ has weight two and trivial character. In a cusp parameter its weight-two transform is $`w^{-1}u\,d(x\circ\sigma)/du`$, where $\sigma$ takes infinity to the cusp, $w$ is the width, and $u=e^{2\pi iz/w}$. This follows by the chain rule. It vanishes at the three cusps where $x$ is finite and has a simple pole at the fourth. Consequently $(Dx)/T^2$ is a polynomial of degree at most three vanishing at the roots of $S$. Their linear coefficients agree at $x=0$.

The normalized Eisenstein series $E_6=1-504\sum_{n\ge1}\sigma_5(n)q^n$ gives a polynomial $E_6/T^6$ of degree at most six in $x$. Its coefficients are integral by successively comparing $q^0,\ldots,q^6$, as $T=1+O(q)$ and $x=q+\cdots$. Reducing the same comparison modulo 7 gives
```math
T^{-6}=E(x),\qquad E(X)=1+3X+6X^2+4X^4+X^5+6X^6
\quad\text{in characteristic }7.                               \tag{7}
```
In particular $E$ has degree six. With $R(Y)=Y^6 E(1/Y)$ we also have $L^{-6}=R(y)$, and $R$ is monic of degree six.

## 3. The blocks

Let $Z=T(7z)/T(z)=[-4,2,0,0,4,-2,0,0]$. This weight-zero function has trivial character, with orders $-6$ and $6$ at labels 1 and 7 respectively and zero orders elsewhere. Use the following rows $r_i$ and normalizing exponents $e_i$.
```math
\begin{array}{c|rrrr|rrrr|r}
i&1&2&4&8&7&14&28&56&e_i\\ \hline
1&-5&2&0&0&-1&4&0&0&3\\
2&-7&4&1&-1&1&0&-1&3&5\\
3&-7&5&-2&1&1&-3&8&-3&4\\
4&-9&8&-2&0&3&-2&2&0&3\\
5&-8&3&4&-2&0&3&-2&2&5\\
6&-10&8&-1&0&2&-2&3&0&5
\end{array}
```
Put
```math
B_{a,i}=2^{e_i}[r_i]Z^a\qquad (a\ge0,\ 1\le i\le6).
```
These functions have weight zero and character $\chi$. The orders of $[r_i]$ at the first and last four labels in $\mathcal D$ are respectively $C_i,A_i$ in the following table, with each quadruple indexed by $1,2,4,8$.
```math
\begin{array}{c|rrrr|rrrr}
& C_1'&C_2'&C_4'&C_8'& A_1'&A_2'&A_4'&A_8'\\ \hline
1&-9&0&0&0&1&4&2&2\\
2&-11&1&1&0&1&1&1&6\\
3&-11&1&0&1&1&1&6&1\\
4&-12&3&0&0&4&1&2&2\\
5&-13&1&3&0&1&3&1&4\\
6&-14&3&1&1&2&1&3&3
\end{array}
```
Here primes indicate entries within the given row. All assertions follow by (2) and the eta criterion. Thus $B_{a,i}\in V(14+6a)$.

For the other cusp set
```math
J_{a,i}=7^{3/2+a} W B_{a,i}.
```
This is exactly the eta quotient for $[r_i] Z^a$ with its eight exponents reversed, with no scalar multiplier. In fact $`\eta(-1/z)=\sqrt{-iz}\,\eta(z)`$ gives in weight zero the scalar $\prod_d d^{-r_d/2}$ and replaces $d$ by $56/d$. The sums of the exponents weighted by $\operatorname{ord}_2(d),\operatorname{ord}_7(d)$ for $[r_i]Z^a$ are $2e_i,3+2a$. Both $J_{a,i}$ and $B_{a,i}$ have integral Laurent expansions, the latter with only positive powers.

### The two reductions

For each row form polynomials
```math
\begin{aligned}
P_i(X)&=(1+8X)^{A'_2-1}(1+4X)^{A'_4-1} X^{A'_8-1},\\
Q_i(Y)&=(Y+4)^{C'_2}(Y+8)^{C'_4}Y^{C'_8}.
\end{aligned}
```
Their integer coefficient matrices, in rows in ascending powers 0 through 5, have determinants $640$ and $8$ respectively. In particular both lists are bases for the polynomials of degree at most 5 over $\mathbb F_7$.

Modulo 7 the expansions are
```math
\begin{aligned}
B_{a,i} &\equiv 2^{e_i} T^9 S(x) P_i(x) E(x)^{-a},\\
J_{a,i} &\equiv L^{-9} Q_i(y) R(y)^a.                         \tag{8}
\end{aligned}
```
Here $\eta_{7d}\equiv\eta_d^7$ follows by Frobenius with the same initial fractional power. For an eight-vector $r$ this replaces the exponents by $(r_d+7r_{7d})_{d=1,2,4,8}$. For $r_i$ the new vector is the combination of the four rows in Section 2 with coefficients $A_i$. For the reversed $r_i$ the combination has coefficients $C_i$ in reverse order. These equalities can also be checked by multiplying out the rows. The sums of the coefficients are $9$ and $-9$ respectively. Divide the four level-8 forms by $T$ in the first case and by $L$ in the second, then use (7) for $Z\equiv T^6$ and its reversal $\equiv L^{-6}$. This proves (8).

Each family in (8) is linearly independent modulo 7. For the $J$ family even its principal parts are linearly independent. Indeed, in a finite relation for the first family, clear $E$ denominators using the highest block index. The resulting groups of polynomials $E^j P_i$ are independent by their consecutive degree ranges, since a nonzero polynomial of degree at most 5 times $E^j$ has degree in $[6j,6j+5]$. Substitution of $x$ is injective by its leading term. For the second family use the same argument with $R^j Q_i$. Here a nonzero polynomial of degree $d$ in $y$ times $L^{-9}$ starts at $q^{-9-d}$. In particular the principal coefficients of orders 9 through $14+6h$ already separate blocks $0,\ldots,h$ modulo 7.

### Spanning in characteristic zero

For $M=14+6h$ with $h\ge0$, $V(M)$ has dimension $M-8$. Indeed divide by $B_{0,1}$ to obtain ordinary meromorphic functions on $X_0(56)$ with divisor plus
```math
M[1]-\sum_{c=7,14,28,56}[c]+\operatorname{div}(B_{0,1})
```
nonnegative, where $[c]$ denotes a cusp. The order table gives $\deg\operatorname{div}(B_{0,1})=0$, and all orders are integral. Conversely multiplication by $B_{0,1}$ recovers $V(M)$. The displayed divisor has degree $M-4>2\cdot5-2$, so the dimension follows by Riemann–Roch.

There are exactly $M-8=6(h+1)$ functions $B_{a,i}$ with $0\le a\le h$. Their $J$ principal coefficient matrix of orders 9 through $M$ is integral and invertible modulo 7 by (8), hence invertible over $\mathbb Z_{(7)}$. Rescaling columns proves independence over $\mathbb C$ for the $B$'s. Thus these functions form a basis, and matching these principal coefficients of the Fricke transform suffices for equality in $V(M)$. This dimension argument justifies the finite comparison including its lower cutoff at order 9.


## 4. The transition at infinity

Fix $a,i$. Write the finite expansion
```math
UB_{a,i}=\sum_{b,j} u_{b,j} B_{b,j}.                            \tag{9}
```
It exists by (4) and Section 3, taking the pole cutoff sufficiently large. The coefficients are rational and in $\mathbb Z_{(7)}$. Indeed independence modulo 7 of the finitely many $B$ expansions at infinity gives a square minor with determinant a 7-unit among their coefficient rows. (The rows span the full dual space over $\mathbb F_7$ since their common kernel is zero.) The left side has integral $q$-expansion. Solving on this minor proves the assertion.

We claim
```math
u_{b,j}\equiv0\pmod7 \qquad(b\ge a).                           \tag{10}
```
We give the details of the coefficient extraction over $\mathbb F_7$. For power series over this field, $U(H^7 K)=H U(K)$ and $U(DK)=0$. For $m\ge0$,
```math
U(x^m Dx)=
\begin{cases}
x^d Dx&m=7d+6,\\
0&\text{otherwise}.
\end{cases}                                                     \tag{11}
```
If $7\nmid m+1$, take the derivative of $x^{m+1}/(m+1)$. For the other case, $U(Dx/x)=Dx/x$. To verify this lift $x=q\prod_{n\ge1}(1-q^n)^{h_n}$ using the integer exponents from $L/T$. Then
```math
Dx/x=1-\sum_{n\ge1} n h_n \sum_{r\ge1} q^{nr}.
```
Terms with $7\mid n$ disappear modulo 7 and for each other $n$ the inner sum is fixed by $U$. Now apply the seventh-power rule to $(x^{d+1})^7 Dx/x$.

By (6) and (8) the input modulo 7, apart from $2^{e_i}$, is $T^{7+6a} P_i(x) Dx$. At $a=0$ its image is zero by (11), since $\deg P_i\le5$. At $a\ge1$, set $s=\lceil a/7\rceil$, so $1\le s\le a$. Rewrite the input as
```math
(T^{1+6s})^7 E(x)^{7s-a} P_i(x) Dx.
```
The polynomial before $Dx$ after factoring out the seventh power has degree at most $6(7s-a)+5$. Formula (11) gives an output
```math
T^{1+6s} Dx\,H(x),\qquad
\deg H\le\left\lfloor(42s-6a-1)/7\right\rfloor\le 6s-1,
```
allowing $H=0$. The polynomials $E^rP_i$ with $`0\le r<s`$ form a basis through degree $6s-1$ by the degree argument of Section 3. Consequently the output lies in the span of blocks $0,\ldots,s-1$ by (8) and (6), since $T^{1+6s}E^r=T^{7+6(s-1-r)}$. Independence proves (10).

## 5. The transition at zero

Applying (5) to (9) and clearing the normalizations gives
```math
\sum_{b,j} 7^{a+1-b}u_{b,j}\operatorname{pp} J_{b,j}
=\operatorname{pp} J_{a,i}(7z).                                \tag{12}
```
The right side is integral. The invertibility of the $J$ principal coefficient matrix in Section 3 implies
```math
v(u_{b,j})\ge b-a-1.                                           \tag{13}
```
We need a one-unit improvement in (13) when $b=a+2$. Reduce (12) modulo 7. As Laurent series, (8) gives
```math
J_{a,i}(7z)\equiv J_{a,i}(z)^7
\equiv L^{-9} R(y)^{9+7a} Q_i(y)^7.                            \tag{14}
```
Here $L^{-63}=L^{-9}(L^{-6})^9$. Any polynomial in $y$, in particular $Q_i(y)^7$, is a finite linear combination of $R^r Q_j$ with $r\ge0$. Thus (14) is a combination of reduced $J$ expansions with indices at least $9+7a$. Taking principal parts preserves their independence, and one may enlarge the finite set of blocks to contain both expressions. It follows that
```math
7^{a+1-b}u_{b,j}\equiv0\pmod7\quad\text{if }b<9+7a.
```
In particular $v(u_{a+2,j})\ge2$.

Together these bounds give the key inequality
```math
\boxed{\quad 2v(u_{b,j})\ \ge\ b-a+1.\quad}                    \tag{15}
```
For $`b<a`$ use integrality. For $b=a,a+1$ use (10), for $b=a+2$ use (14), and for $b\ge a+3$ use (13). This argument controls every block regardless of the growing pole orders.

## 6. The first extraction and induction

Use the integers $c_{a,i}$ of Section 7, with $0\le a\le11$. We have the exact identity
```math
UG=\frac18\sum_{a=0}^{11}\sum_{i=1}^6 7^a c_{a,i} B_{a,i}.     \tag{16}
```
Indeed both sides lie in $V(80)$ by (4) and the order table. Apply $8\cdot7^{3/2}W$. The right side becomes $\sum c_{a,i} J_{a,i}$. For the left side, Section 1 shows that at pole orders $\ge9$ the result is given by
```math
\frac{8\cdot7^{3/2}}{28} (W_{224} F)(7z).
```
In $W_{224}F$ the eta indices $d$ are replaced by $224/d$ and the scalar is $7^{-1/2}$. Thus the required series for comparison is
```math
2 q^{-77}\prod_{d\in\mathcal D} f_{7\cdot224/d}^{\,r_d(F)} ,
```
where $r(F)$ is the input vector in Section 1. At pole orders from 9 to 80 this gives just $2q^{-77}-2q^{-49}$. Indeed the product to degree 68 reduces to $f_{28}/f_{56}=1-q^{28}+O(q^{84})$. In particular the reversed indices here are four times those for level 56. Section 7 checks these 72 coefficients for the right side. By the basis test of Section 3 this proves (16).

Every entry for $a=0,1$ is divisible by 7. For $a\ge2$ one has $a\ge1+\lceil a/2\rceil$. Thus the coefficients of block $a$ in (16) have valuation at least $1+\lceil a/2\rceil$. More generally, in the expansion of $U^kG$ every coefficient $d_{a,i}^{(k)}$ satisfies
```math
2v(d_{a,i}^{(k)})\ \ge\ k+1+a\qquad (k\ge1).                  \tag{17}
```
We have proved the base case. Multiplying by a transition coefficient in (9) gives at least $k+1+a+(b-a+1)=k+2+b$ for twice the valuation. The same bound survives the finite sum at each output index. This proves (17) by induction.

All $B_{a,i}$ have integral coefficients at infinity, so $U^kG$ is coefficientwise divisible by $7^{\lceil(k+1)/2\rceil}=7^{1+\lfloor k/2\rfloor}$. Here divisibility in $\mathbb Z_{(7)}$ implies ordinary divisibility since (1) has integer coefficients. Taking $s=n+1$ in (1) proves Conjecture 7.2 for every $k,n$ in its stated range. $\square$

## 7. Integer witness for (16)

The rows in `certificate.json` under `twice` are the $c_{a,i}$, in increasing order of $a$ starting at 0. The name reflects the factor 2 on the source side of the comparison.

```text
     -42    -10458      3486     13944     6972   0
  -27580     13790     13790         0        0   0
   73794    849711   -283237  -1132948  -566474   0
  314010   -157005   -157005         0        0   0
 -519744  -1974519    658173   2632692  1316346   0
 -144618     72309     72309         0        0   0
  356022    589353   -196451   -785804  -392902   0
  -16184      8092      8092         0        0   0
  -37632    -25935      8645     34580    17290   0
    1552      -776      -776         0        0   0
     422        72       -24       -96      -48   0
      -2         1         1         0        0   0
```

For a reproducible short check, for each pair $a,i$ form $`r=r_i+a\,r(Z)`$ and $m=-C'_1+6a$. Put $h_d=56/d$ and calculate $b_0=1$ and
```math
b_n=-\frac1n\sum_{\ell=1}^n b_{n-\ell}
\sum_{d:\ h_d\mid\ell} r_d h_d\,\sigma_1(\ell/h_d)
\qquad (1\le n\le m-9).
```
This is the logarithmic derivative recurrence for $q^m J_{a,i}=\prod f_{h_d}^{r_d}$. Start an array at zero and for $0\le n\le m-9$ add $c_{a,i} b_n$ to position $m-n$. The nonzero positions of the resulting array are $(49,-2)$ and $(77,2)$, giving the comparison used above. The standalone checker computes this with integers and exact divisions. Its additional direct overpartition-count comparison is a cross-check of normalization only. The proof uses no extrapolation of partition values.

