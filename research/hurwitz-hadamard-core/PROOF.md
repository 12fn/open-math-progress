# A single core test for a quintic Hurwitz block

This is a short note on a remark in the source paper. Much of it follows from earlier work. The [README](README.md) says which parts.

**Claim (hand proof).** Write the monic polynomial in descending order as
$p(s)=s^5+a s^4+b s^3+c s^2+d s+e$, with positive coefficients.
If it is Hurwitz, its leading block of order four belongs to the Hadamard core exactly when
```math
(ab-c)(cd-be)\ \ge\ a^2d^2.                     \tag{1}
```
Failure first occurs in degree five and can already occur at order three.

**Source (citation).** F. Alsaafin, D. Al-Saafin and J. Garloff,
[A Study of the Validity of Oppenheim’s Inequality for Hurwitz Matrices Associated with Hurwitz Polynomials](https://www-home.fh-konstanz.de/~garloff/ELA_2024_vol40_pp574-584.pdf#page=10),
*ELA* **40** (2024), 574–584, §3.2, p. 583, unnumbered last sentence before §3.3.

> However, we have not yet found an example in which H[1, 2, 3, 4] is not in the Hadamard core.

In (1.1) the coefficients are positive and indexed by ascending powers. Hurwitz means all zeros have strictly negative real parts. Dividing by the leading coefficient only scales the matrix by a positive number. In (2.1), writing $p=\sum a_k s^k$, the entry in row $i$, column $j$ is $a_{n+i-2j}$ with zero padding, indices starting at one. Lemma 2.3 tests strict positivity of the leading determinants. The matrix of a stable polynomial is totally nonnegative (TN). This is a theorem of Asner, with another proof by Kemperman, and the paper recalls it on p. 576. TN means all minors are nonnegative. The core in §3.2 requires $A\circ B$ to be TN for every TN multiplier $B$ of the same size, with entrywise product.

## The example (hand)

For $p=s^5+s^4+5s^3+4s^2+5s+2$ the leading determinants are $1,1,1,1,2$. Take
```math
T=\begin{pmatrix}1&4&2&0\\1&5&5&0\\0&1&4&2\\0&1&5&5\end{pmatrix},
\qquad V_1=\begin{pmatrix}1&1&0&0\\1&1&1&1\\1&1&1&1\\1&1&1&1\end{pmatrix}.
```
Here $T$ is the leading four by four block. The two-row minors of $V_1$ are 0 or 1 and larger minors vanish by repeated rows. The leading three-row determinant of $T\circ V_1$ is $20-5-16=-1$. Even the full determinant is negative, at $-5$. Restricting both factors gives the order-three failure. The multiplier is unrestricted TN as required in §3.2. This leaves the paper's inequality for pairs of Hurwitz matrices intact.

## The criterion (hand)

For a general quintic put
```math
T=\begin{pmatrix}a&c&e&0\\1&b&d&0\\0&a&c&e\\0&1&b&d\end{pmatrix},
\quad x=\frac{c}{ab},\quad y=\frac{ad}{bc},\quad z=\frac{be}{cd}.
```
Expansion gives
```math
\Delta_1=a,\quad \Delta_2=ab-c,\quad \Delta_3=c(ab-c)-a(ad-e),
\quad \Delta_4=(ab-c)(cd-be)-(ad-e)^2,\quad \Delta_5=e\Delta_4 .
```
Consequently stability is equivalent to
```math
0<x,z<1,\qquad 0<y<U:=\frac{(1-x)(1-z)}{(1-xz)^2}.             \tag{2}
```
Indeed $e/(ad)=xz$, and division of $\Delta_4$ by $abcd$ gives the upper bound once $\Delta_2>0$ and $\Delta_4>0$ give $`x,z<1`$. Conversely (2) gives $`y(1-xz)<1-x`$, hence $\Delta_3>0$, and all the other signs.

The test
```math
V_5=\begin{pmatrix}1&1&0&0\\1&1&1&1\\1&1&1&1\\0&0&1&1\end{pmatrix}
```
is TN by inspection of the pairs of rows and rank two. It deletes the two entries outside the tridiagonal band. Thus $\det(T\circ V_5)=(ab-c)(cd-be)-a^2d^2$, proving necessity. Both masks are classical (Crans, Fallat and Johnson), see the [README](README.md). The criterion can also be obtained from the finite test of Crans, Fallat and Johnson as proved by Wu ([Zenodo 25370232](https://doi.org/10.5281/zenodo.25370232), Theorem 1(c) and Corollary 2), after a short simplification. The argument here is direct and does not use it.

For sufficiency suppose $y\le(1-x)(1-z)$, exactly (1), and put $M=T\circ B$ for arbitrary TN $B$. Minors of sizes one and two are nonnegative by multiplication of the corresponding inequalities. In any square submatrix a zero on its own diagonal forces determinant zero. Indeed a nonzero permutation product could be sorted to a positive diagonal product by uncrossing inversions using the two-row inequalities. Otherwise define the adjacent ratios
```math
r_i=\frac{m_{i,i+1}m_{i+1,i}}{m_{ii}m_{i+1,i+1}}
```
using local indices. Each ratio lies between zero and its value before multiplication by $B$.

For size three, divide the determinant by its diagonal product. It is at least $1-r_1-r_2$, since the negative reverse-permutation term is covered by a positive cycle term via
$m_{12}m_{23}\ge m_{13}m_{22}$, multiplied by $m_{31}$.
Whenever either ratio vanishes this suffices. The only row and column triples in $T$ with both ratios nonzero are

| rows | columns | ratios before multiplication |
|---|---|---|
| 123 | 123 | $x,y$ |
| 124 | 123 | $x,xy$ |
| 134 | 234 | $yz,z$ |
| 234 | 234 | $y,z$ |

Indeed, using column 1 requires two of rows 1,2 for the first ratio and column 4 requires both rows 3,4 for the last. The sums are at most one. The same argument for the leading triple alone, with $V_1$ for necessity, gives the exact order-three criterion $y\le1-x$.

For size four write $M$ in two-by-two blocks $`\left(\begin{smallmatrix}A&E\\F&D\end{smallmatrix}\right)`$. Expanding across the first two rows, since $E$ has only its first column and $F$ only its last,
```math
\det M=\det A\det D-
M[12\mid13] M[34\mid24],
```
where brackets denote minors. The subtracted product lies between zero and $m_{11}m_{23}m_{32}m_{44}$. Thus after division by the diagonal product the determinant is at least
$(1-r_1)(1-r_3)-r_2\ge(1-x)(1-z)-y\ge0$. This proves (1), including equality.

## Minimality and frequency (hand)

Every TN matrix of order at most two is in the core by the two-row argument. Through degree three the full Hurwitz matrix is tridiagonal. For order three the bound $1-r_1-r_2$ is exact on tridiagonal input and is nonnegative by TN, so it remains nonnegative after multiplication. In degree four the monic matrix is
```math
\begin{pmatrix}a&c&0&0\\1&b&d&0\\0&a&c&0\\0&1&b&d\end{pmatrix}.
```
After multiplication, minors using the last column expand along it or vanish. Of the remaining triples, those missing row 1 or 2 have at most one entry in the first column, in the first selected row. Both other triples are tridiagonal. This proves core membership even for the full matrix. It passes to submatrices by padding TN multipliers with zero rows and columns. Thus the minimum degree is five and the minimum block order is three. For the specific leading block of order $n-1$ they are five and four. Multiplying the example by $(s+\epsilon)^{n-5}$ also gives both failures in every higher degree for sufficiently small positive $\epsilon$, by continuity of the leading entries and the strict negative minor.

Fix arbitrary $a,b>0$. Positive $x,z,y$ recover $c=abx,d=bcy/a,e=cdz/b$. At each $`0<x,z<1`$, the fraction of the stable **interval in $`y`$** that fails (1) is
```math
1-(1-xz)^2.
```
It can approach either zero or one. Both outcomes have nonempty interior. If $x$, $z$ and $y/U$ are drawn independently and uniformly from the unit interval, the failure probability is $2/4-1/9=7/18$. The number depends on this sampling law. We do not claim that it is a natural distribution on polynomials.

**Exact computation, supplementary.** [check.py](check.py) evaluates permutation sums, exhausts binary TN multipliers at orders three and four on selected examples, and counts stable monic quintics in the coefficient box $`\{1,\ldots,8\}^5`$. Of the 1,364 stable ones in this box, 594 fail (1), including 37 that fail at order three. Another 42 attain equality in (1). These counts belong to this box only. [witnesses.py](witnesses.py) checks the example above and the earlier quintic of Kudra. No finite test is assumed sufficient in the proof.
