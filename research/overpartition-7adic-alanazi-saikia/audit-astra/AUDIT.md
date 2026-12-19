# Referee audit of Alanazi–Saikia Conjecture 7.2

**Verdict — SOUND.** I found no fatal error or gap requiring a repair in [the proof](../proof.md). It proves the stated congruence for every integer $k\ge1$ and $n\ge0$. The dimension calculation and the two reductions work for arbitrarily many blocks. The most delicate step, the extra factor of 7 at $b=a+2$, survives both the proof check and exact computation.

I recovered all 72 starting coefficients from the expansion at infinity, checked the transitions on all 72 starting basis elements, and counted every value through $N=8232$ from the part restrictions. The required exponent is sharp at $n=0$ for $k=1,2,3$. The final mathematical section below gives an additional argument for sharpness at every level. That strengthening is my deduction from the audited proof and finite counts.

## Issues and severity

| Location | Severity | Finding and reason |
|---|---|---|
| [README.md](../README.md) line 19, compare [proof.md](../proof.md) lines 77–81 and 259–267 | exposition | Qualify the principal-part dilation rule with $f\in V(M)$. Extending the summary to $G$ would miss a simple pole. In the normalization of §6 the omitted term is $-42q^{-1}$, computed below. The proof itself explicitly restricts the rule for $G$ to orders at least 2 and uses only 9 through 80. |
| proof.md lines 42, 50–56 and 70 | exposition | Mark the level-224 table as grouped by denominator, and take $c\mid56$ in the label rule on line 70. Level 224 has 16 cusps for 12 denominator labels. The labels $4,8,28,56$ each occur twice. Formula (2) gives the same order at both, and level 56 has no such multiplicities. No bounds change. |

I found no further issues. The conditional scope of the Lean theorem is accurately disclosed. This review concerns the mathematics and witness, without a priority search.

## 1. Source, product and direct counts

I checked the original [definition on pp. 1–2 and (1.1)](https://arxiv.org/pdf/2612.27900v1#page=2) and [Conjecture 7.2 on p. 24](https://arxiv.org/pdf/2612.27900v1#page=24). The first occurrence of each size may carry an overline. For $\overline P_{7,4}$, multiples of 7 are absent, and a multiple of 4 may occur only without an overline. The companion function $B_{\ell,\mu}$ restricts the other type of part.

For each $7\nmid j$ the choice of positive multiplicity has $1+\mathbf1_{4\nmid j}$ markings. The unrestricted multiplicities contribute $f_7/f_1$. The product of $1+q^j$ over the sizes eligible for an overline is
$$
\frac{f_2}{f_1}\frac{f_7}{f_{14}}\frac{f_4}{f_8}\frac{f_{56}}{f_{28}}.
$$
The last factor restores the intersection of the excluded sets. Multiplying by $f_7/f_1$ gives $F/q=f_2f_7^2f_4f_{56}/(f_1^2f_{14}f_8f_{28})$, as in proof.md lines 21–25. The eta exponent sum weighted by the indices is 24, so $F$ begins with $q$. Averaging over the translations kills exactly the indices outside $m\mathbb Z$. Thus $U_7^k U_4 F$ selects $N+1=4\cdot 7^k s$, $s\ge1$. There is no contribution at $s=0$. Taking $s=n+1$ gives the exact progression on p. 24.

[Counts](counts.py) uses integer dynamic programming. For an allowed size $j$, with $A$ the counts before this size, the new count is
$$
A(t)+(1+\mathbf1_{4\nmid j})\sum_{r\ge1,\ rj\le t}A(t-rj).
$$
Running sums in each residue class implement the positive multiplicities. Independently, sparse multiplication and triangular division by Euler's pentagonal series expand the displayed product. All **8,233** integers agree, including the empty overpartition and both endpoints. See [all counts](counts.csv) and the [summary](counts.txt).

| $k$ | Tested $n$ inclusive | Required $v_7$ | Number with $v=1,2,3,4$ respectively | $N$ at $n=0$ | Residue at $n=0$ modulo the next power |
|---|---|---|---|---|---|
| 1 | 0–293 | 1 | 214, 72, 7, 1 | 27 | $14\bmod49$ |
| 2 | 0–41 | 2 | 0, 38, 3, 1 | 195 | $49\bmod343$ |
| 3 | 0–5 | 2 | 0, 5, 1, 0 | 1371 | $196\bmod343$ |

The last entry also reproduces the source paper's counterexample to modulus $7^k$ at $k=3$.

## 2. Levels, characters and all cusps

**Proof §1, lines 33–46, and the eta data in §§2–3.** I checked [Savitt, Theorem 1.1](https://arxiv.org/pdf/2507.16225#page=2), [Ligozat's formula as given by Rouse–Webb](https://arxiv.org/pdf/1311.1460#page=2), and the [genus formula in Csirik–Wetherell–Zieve, §2](https://arxiv.org/pdf/math/0006096#page=2). The hypotheses of the eta theorem include integral weight and both congruences. Here are my sums $A=\sum d r_d$, $B=\sum (N/d)r_d$ and unsigned product $p=\prod d^{r_d}$. The character uses the square class of $(-1)^w p$. The basis entries below omit the constant $2^{e_i}$.

| Function | $N$ | $w$ | $A$ | $B$ | $p$ |
|---|---|---|---|---|---|
| $F$ | 224 | 0 | 24 | $-264$ | 7 |
| $T_1,T_2,T_4,T_8$ | 8 | 1 | $0,0,0,24$ | $24,0,0,0$ | $1/4,4,16,256$ |
| $Z$ | 56 | 0 | 0 | $-144$ | 49 |
| $[r_1],\ldots,[r_6]$ | 56 | 0 | $48,144,24,48,96,72$ | $-216,-264,-264,-288,-312,-336$ | $2^{2e_i}7^3$ |

This gives $\chi=(7/\cdot)$ of conductor 28 for $F$ and every $B_{a,i}$, trivial character for $Z$, and $(-1/\cdot)$ for the weight-one forms. Reversing indices at level 56 exchanges the two sums and inverts $p$ in weight zero, preserving the square class. The $J$'s have the same level, weight and character. Eta is nonzero in the upper half-plane. The first congruence for $F$ holds at 56 but the second sum there would be $-66$. The use of 224 before extraction matters.

The independent [table computation](tables.py) enumerates primitive bottom rows modulo unit scaling and takes cycles under translation. The indices at $8,56,224$ are $12,96,384$ and the cusp counts $4,8,16$. There are no fixed points for the order-two or order-three generators, giving genera $0,5,25$. Widths agree with $w_N(c)=N/\gcd(N,c^2)$. The lower-right entry of a conjugated positive translation is $1+acw_N(c)$. At 56, $28\mid cw_N(c)$, and at 8, $4\mid cw_N(c)$. The sign at $-I$ agrees with the weight in each case. Hence there are no hidden fractional shifts from cusp characters at these levels.

For $\gamma\in\Gamma_0(56)$ the residue permutation in line 46 is invertible modulo $m=4,7$. The matrix $M_j\gamma M_{j\prime}^{-1}$ has lower row $(mc,d-cj')$ and determinant one. Thus $224\mid mc$ for $m=4$, $56\mid mc$ for $m=7$, and $d-cj'\equiv d\bmod28$ in both cases. This proves modularity of $G$ and every subsequent extraction at 56 with $\chi$.

**Proof lines 48–81.** Factoring the transformed eta argument into a unimodular matrix and an upper triangular one gives diagonal entries $g,d/g$ for $g=\gcd(c,d)$. The slope $g^2/d$ times the width gives the Euler steps in (2), including for negative eta exponents by formal inversion. The same argument with determinant $m$ gives (3) after dividing by the source width. For $1/c$ the first-column gcd is $\gcd(1+jc,mc)=\gcd(1+jc,m)$. These expansions also prove meromorphy of the averages.

The orders at 224, in the printed order of denominators, are
$$
(-11,1,1,-1,-1,-1,\ 11,-1,-1,1,1,1).
$$
The minima for $U_4$ in the proof's order $\mathcal D$ are
$$
(-11,-1/2,-1/4,-1/4,\ -1,1/2,1/4,1/4).
$$
At label 7 the individual bounds are $-1,11,-1,-1$. At denominators 14 and 28 the smallest Euler steps are 4 and 2 respectively. Thus none of the branches with initial order $-1$ can have a constant term. Changing representatives multiplies by a constant and translates the parameter, preserving this absence. At the other labels integrality rounds each lower bound upwards.

For a label $c\mid56$ with $7\mid c$, all seven $U_7$ branches have the same label $c$ and scale $1/7$. The lower bound $-1/7$ at label 7 rounds to zero and the missing constant forces vanishing. The other three such labels already have positive lower bounds. For $7\nmid c$ the scales are 7 at $c$ once and 1 at $7c$ six times. This leaves at most a pole of order 77 at label 1, none elsewhere. The same reasoning for arbitrary $f\in V(M)$ proves $UV(M)\subset V(7M)$. See [branch and order data](tables.txt).

At zero the $j=0$ term of $WU_7 f$ is $(Wf)(7z)/7$. All others approach label 7 at scale 1. They contribute no poles for $f\in V(M)$ and at worst order 1 for $G$. For $WU_4F$ the three other terms approach denominators $4,2,4$, all of positive order, and the zero term is $W_{224}F/4$. This proves precisely the scope of (5).

## 3. Coordinate, reductions and spanning at all heights

**Proof §2, lines 84–115.** The four vectors of orders at level 8 are the four standard unit vectors. The ratios have trivial character. The simple pole of $x=L/T$ at label 1 is its only pole, so $x$ has degree one. The constant and linear Taylor coefficients determine $T_2/T=1+8x$ and $T_4/T=1+4x$ in this coordinate. Differentiating an invariant function gives weight two by the chain rule. With local parameter $u$ and width $w$, the transformed derivative is $(u/w)d/du$. It vanishes wherever $x$ is finite at a cusp. Dividing by $T^2$ gives pole order at most three at label 1, with roots $0,-1/8,-1/4$. The coefficient at $q$ fixes the constant in (6).

Similarly $E_6/T^6$ has trivial character and pole order at most six. I expanded $E_6$ in the triangular list $T^{6-j}L^j$ and obtained, in ascending order,
$$
(1,-480,-26496,-458752,-3538944,-12582912,-16777216).
$$
The first seven terms suffice by the pole bound. I checked through $q^{40}$ as well. As $7\mid504$, reduction gives $E=(1,3,6,0,4,1,6)$ in coefficient notation. Thus $\deg E=6$, $E(0)=1$, and $L^{-6}=y^6 E(1/y)$ with $R$ monic of degree six.

**Proof §3, lines 117–175.** The computed order vector of $Z$ is $(-6,0,0,0,6,0,0,0)$. Each of the 48 orders for the base rows agrees with lines 139–144. Hence only label 1 can be a pole, of order at most $14+6a$, and all four required vanishing conditions persist. The constants $2^{e_i}$ are units at 7. The eta inversion law at level 56 contributes the positive factor $(2^{2e_i}7^{3+2a})^{-1/2}$ before those constants. The common $\sqrt{-iz}$ factors cancel in weight zero. This gives exactly the reversed quotient for $J_{a,i}$, with leading coefficient one. All Euler products after their initial shifts have integral coefficients, also with negative exponents.

Working first in Laurent series in $q^{1/24}$ justifies Frobenius and inversion. In the four remaining eta exponents my checks gave
$$
r_d+7r_{7d}=\sum_j A'_j (T_j)_d
$$
for each row, where $(T_j)_d$ denotes an eta exponent. The reversed row uses reversed $C$ instead of $A$. The sums are 9 and $-9$. In particular $T_4/L=y+4$ and $T_2/L=y+8$, accounting for the order of the shifts in $Q_i$. The step row collapses to $6T_1$ in exponent notation and its reversal to $-6T_8$. This proves both identities (8). Evaluating at $0,\ldots,5$ and dividing the evaluation determinants by the Vandermonde determinant gives $640,8$, both units modulo 7.

For a finite relation through block $h$ on the $B$ side, divide out the common factor and multiply by $E^h$. The highest surviving group $E^j p$, $0\ne p$ of degree at most five, has degree at least $6j$ and all smaller groups have degree below $6j$. The polynomial cannot cancel. Substitution of $x=q+\cdots$ is injective by lowest exponent. For $J$ use $R^j p$ and the highest exponent of $y=q^{-1}+\cdots$. A polynomial of degree $d$ contributes first at $q^{-9-d}$ after multiplication by $L^{-9}$. Thus orders 9 through $14+6h$ separate the principal parts even after discarding orders 1 through 8.

An independent check at zero works over the integers for **every** $h$. With rows indexed by increasing pole order and columns by $(a,i)$, the matrix on orders 9 through $14+6h$ is block upper triangular. In each diagonal block the leading orders relative to $6a$ are $9,11,11,12,13,14$. At relative orders $10,11$ the two columns with order 11 have submatrix
$$
\begin{pmatrix}-3&3\\1&1\end{pmatrix}.
$$
Indeed the reversed step has no $f_1$ factor, so these next coefficients do not change with $a$. The other four pivots are one. The exact determinant is $(-6)^{h+1}$.

**Proof lines 177–194.** For the character issue in Riemann–Roch, the ratio with $B_{0,1}$ is invariant. Its allowed divisor is explicitly
$$
D_M=(M-9)[1]+3[14]+[28]+[56].
$$
Here $[1]$ is cusp zero, and the coefficients follow from subtracting the four required zeros and adding the orders of $B_{0,1}$. This calculation only uses integral local orders of the character form. Multiplication by that form recovers the original space. For $M=14+6h$, $h\ge0$, the degree $M-4$ is at least 10, above $2g-2=8$. Riemann–Roch gives dimension $M-8=6(h+1)$. Rescaling the independent principal columns by the nonzero Fricke constants proves independence over $\mathbb C$, hence a basis.

There is no assumption of a fixed finite space. The first cutoff is $80$ with $h=11$, and
$$
7(14+6h)=14+6(14+7h).
$$
Thus each step admits the next cutoff with $h'=14+7h$, also when the actual pole bound is smaller. The nested bases make the coefficients independent of padding. For any such finite expansion, reduction of the $B$ columns at infinity has trivial kernel. In fact the first $M-8$ positive powers suffice, since after clearing $E^h$ the degree is at most $M-9$ and the common series starts at $q$. This gives a unit minor. Solving on it puts each coefficient in $\mathbb Z_{(7)}$ for an integral input.

## 4. Valuations and induction

Write $u_{a i,b j}$ for the coefficient from $(a,i)$ to $(b,j)$, and $v=v_7$ with $v(0)=+\infty$.

**Infinity, proof lines 196–223.** Apply reduction to the extracted coefficients. No division by 7 is performed in the residue field. The exponent rule gives $U(H^7 K)=H U(K)$ and $U(DK)=0$. The derivative of $x^{m+1}/(m+1)$ handles $7\nmid m+1$. Otherwise the logarithmic derivative of the Euler product for $x$ has constant 1 and a sum of multiples of $n\sum_{r\ge1}q^{nr}$. If $7\mid n$ these vanish in the field. If $7\nmid n$ the inner series is invariant under extraction. Thus $U(Dx/x)=Dx/x$, proving (11) by pulling out $(x^{d+1})^7$.

After removing $2^{e_i}$ the input is $T^{7+6a}P_i(x)Dx$. For $a=0$ every degree is below 6 so the image vanishes. For $a>0$, $s=\lceil a/7\rceil$ makes $7s-a\ge0$. Factoring out $(T^{1+6s})^7$ leaves $E^{7s-a}P_i$ times $Dx$. Selecting degrees $7d+6$ gives degree at most $\lfloor(42s-6a-1)/7\rfloor\le6s-1$, allowing the zero polynomial. The $E^rP_i$ for $0\le r<s$ span this range. Since $T^{1+6s}E^r=T^{7+6(s-1-r)}$, independence implies
$$
v(u_{a i,b j})\ge1\quad\text{if } b\ge\lceil a/7\rceil .
$$
This includes (10) and is stronger for some inputs.

**Zero, proof lines 225–251.** Multiplying the transformed transition by $7^{a+5/2}$ leaves $w_{b,j}=7^{a+1-b}u_{a i,b j}$ on the principal columns and the dilated $J_{a,i}$ on the right. The unit determinant on orders 9 through the chosen cutoff proves $w_{b,j}\in\mathbb Z_{(7)}$ **before** reduction. This is (13). Frobenius on the full Laurent series gives
$$
J_{a,i}(7z)\equiv L^{-63}R^{7a}Q_i^7=L^{-9}R^{9+7a}Q_i^7\pmod7 .
$$
The polynomial $Q_i^7$ has degree at most 35, hence uses $R^r Q_j$ for $0\le r\le5$. After multiplying by the displayed power of $R$ only blocks $9+7a$ through $14+7a$ occur. These fit the cutoff just proved. Principal-part independence forces $7\mid w_{b,j}$ for $b<9+7a$. In particular $b=a+2$ lies strictly below this threshold and $w=u/7$ there. This forces $v(u)\ge2$.

| $t=b-a$ | Lower bound on $v(u)$ | Why $2v(u)\ge t+1$ |
|---|---|---|
| $t<0$ | 0 | $t+1\le0$ |
| $t=0,1$ | 1 | (10) gives $2v\ge2$ |
| $t=2$ | 2 | The extra factor gives $2v\ge4$ |
| $t\ge3$ | $t-1$ | $2t-2\ge t+1$ |

The $t=2$ case genuinely needs more than (13) and (10) alone.

**Induction, proof lines 269–275.** With (16) checked below, $d^{(1)}_{a,i}=7^a c_{a,i}/8$. Blocks 0 and 1 have $7\mid c_{a,i}$ throughout. For $a\ge2$, $2a\ge2+a$. Thus $2v(d^{(1)}_{a,i})\ge2+a$. At each step a summand in the output has
$$
2v(d^{(k)}_{a,i}u_{a i,b j})\ge k+1+a+b-a+1=k+2+b.
$$
The sum is finite and cannot reduce this lower bound. This proves (17). The $B$ series are integral and the extracted coefficients are integers, so the bound in $\mathbb Z_{(7)}$ gives ordinary divisibility. For $k=2r$ and for $k=2r+1$, $\lceil(k+1)/2\rceil=r+1=1+\lfloor k/2\rfloor$. No parity or indexing case is lost.

## 5. Starting identity and independent transition computations

**Proof lines 253–267 and 277–302.** Both sides of (16) are in $V(80)$. After applying $8\cdot7^{3/2}W$ the proposed right side is $\sum c_{a,i}J_{a,i}$. At pole orders at least 2 the source is given by the $j=0$ branches. Inversion sends $d$ to $224/d$ and contributes $7^{-1/2}$, so the net constant is $8\cdot7^{3/2}7^{-1/2}/28=2$. The leading power after dilation is $q^{-77}$. Up to shift 68 only $f_{28}/f_{56}$ matters. Its even multiples cancel, leaving $1-q^{28}+O(q^{84})$. Thus at orders 9 through 80 the only nonzero coefficients are 2 at 77 and $-2$ at 49. The §7 recurrence also has the correct sign and scaling since
$$
D\log f_h=-h\sum_{m\ge1}\sigma_1(m)q^{hm}.
$$
The proven dimension and unit determinant justify this finite test.

I additionally expanded **all 28 branches** of $8\cdot7^{3/2}W U_{28}F$, using $U_7U_4=U_{28}$. For an eta index $d$ in branch $j$, reduce $dj/28=A/C$ and take $Ae\equiv1\bmod C$. Its argument is $A/C-d/(1568z)$, the transform of $t=1568z/(dC^2)-e/C$ by the matrix with first column $(A,C)$ and lower right entry $e$. By the [Dedekind multiplier formula, DLMF 23.18.5–7](https://dlmf.nist.gov/23.18#E5), the leading phase in units of $\pi$ is $A/(12C)+s(-e,C)$, the Euler step is $1568/(dC^2)$ and the amplitude factor after removing the common square root is $\sqrt{1568/(dC)}$.

For $j\ne0$ I get six orders 11, three orders 7 and eighteen orders $-1$. Each of the eighteen simple poles has normalized amplitude $2\sqrt7$ and phase $\zeta_{28}^m$ with $m=\pm5,\pm11,\pm13$, each three times. The sum of the six distinct phases has square 7 by reduction modulo $\Phi_{28}$ and is negative by pairing cosines ($\cos(5\pi/14)<\cos(3\pi/14)$). Thus the full normalized principal part is
$$
2q^{-77}-2q^{-49}-42q^{-1}.
$$
This explains the scope warning above. [Branch script](branches.py) and [output](branches.txt) give the exact calculation.

### Two ways of solving for coefficients

1. [Infinity solve](infinity.py). Using the first 174 positive coefficients of blocks 0 through 28, I solved 19 right sides by exact fraction-free elimination. The determinant is $6\bmod7$. The first right side uses the direct counts at $28s-1$. The remaining 18 take every seventh coefficient of $B_{a,i}$ for $0\le a\le2$. No witness or principal-part formula enters that solve. The starting answer vanishes beyond block 11. Multiplying by $8/7^a$ recovers all 72 entries of both §7 and [certificate.json](../certificate.json). Every solution agrees through $q^{294}$, including 120 extra equations. I then tested (12) on every pole order through 182. See the [log](infinity.txt) and [all 2,376 sample entries](sample.csv).
2. [Cusp-zero solve](second.py). I solved six principal rows at a time in descending blocks. This recovers the witness again from the full source including the simple pole. I then computed the transitions for all six rows of every $a=0,\ldots,11$. After undoing the scaling of (12), I compared the first 18 columns with the infinity solve and all 72 with direct extraction through $q^{560}$, using input through $q^{3920}$. The checks include the low poles 1 through 8. Of 23,112 transition entries in the respective cutoffs, 18,032 are nonzero, with reduced denominators $1,2,3,6$. Exactly 40 attain equality in (15), and 27 with $b=a+2$ have valuation exactly 2. All satisfy the bounds. Combining with the starting weights gives a second extraction satisfying (17) with highest occupied block 88 and all 42 available direct coefficients correct. See the [log](second.txt).

The checks at infinity for (16) and for each individual transition (9) exceed a divisor bound. A nonzero difference in $V(M)$ has total order zero, by division by $B_{0,1}$. It must vanish at three other cusps besides infinity. Vanishing through $q^M$ at infinity is impossible for such a difference. In particular, the two computations test the proposed identities beyond the rows used to solve them.

| Input $(a,i)$ | Output $(b,j)$ | Exact $u$ | $v_7(u)$ |
|---|---|---|---|
| $(0,1)$ | $(0,1)$ | $-28$ | 1 |
| $(0,1)$ | $(1,1)$ | $896$ | 1 |
| $(0,1)$ | $(2,1)$ | $55272$ | 2 |
| $(0,1)$ | $(3,2)$ | $-5067825/2$ | 3 |
| $(0,1)$ | $(9,1)$ | $5764801$ | 8 |
| $(1,1)$ | $(0,1)$ | $1$ | 0 |

## 6. Additional result from the audit — sharpness for every $k$

The exponent is optimal among powers of 7 that divide every term at a given level. Here is a short proof using only the audited bounds, the slightly stronger support conclusion of §4 of the submitted proof, and the counts for $k=1,3$.

Use row vectors $d_a^{(k)}$ of length six, and write $U_{ab}$ for the six-by-six transition from block $a$ to block $b$. Over $\mathbb F_7$ put
$$
X_r=7^{-(r+1)}d_0^{(2r+1)}\bmod7,\qquad
Y_r=7^{-(r+2)}d_1^{(2r+2)}\bmod7,\qquad r\ge0.
$$
These are defined by (17). In the odd-to-even step, input blocks 1 and 2 already have valuation at least $r+2$ and their transitions to block 1 vanish modulo 7. For block 2 this uses $\lceil 2/7\rceil=1$ in the stronger support bound. Input blocks $a\ge3$ have valuation at least $r+3$. Only block 0 can contribute to $Y_r$. In the even-to-odd step block 0 has valuation at least $r+2$ and its transition to block 0 vanishes modulo 7. Blocks $a\ge2$ have valuation at least $r+3$. Hence
$$
Y_r=X_r(U_{01}/7),\qquad X_{r+1}=Y_r U_{10}\qquad\text{over }\mathbb F_7 .
$$
In particular $X_{r+1}$ is a fixed linear function of $X_r$.

At odd levels all blocks above zero disappear after dividing by the target power and reducing modulo 7. The matrix of $q^1,\ldots,q^6$ for block 0 has determinant $-134217728=-2^{27}$, a unit. The first six normalized coefficients at $k=1$ and $k=3$, directly counted, are respectively
$$
(2,5,3,0,4,4),\qquad (4,3,6,0,1,1).
$$
The second equals twice the first modulo 7, so $X_1=2X_0$. Linearity proves $X_r=2^r X_0$ for all $r$. In particular
$$
\frac{\overline P_{7,4}(4\cdot 7^{2r+1}-1)}{7^{r+1}}\equiv 2^{r+1}\pmod7 .
$$
This gives exact valuation at $n=0$ for every odd $k$. For every even $k\ge2$, take $n=6$. The argument then equals that at level $k+1$ with $n=0$, and the two target exponents coincide. This proves sharpness at each $k$, without asserting equality of valuations for all $n$. [Finite checks](sharp.py) also reproduce the vector relation from the independently solved transitions, as shown in the [output](sharp.txt). As an extra test beyond the counts used here, the pentagonal series at $k=5$ gives $\overline P_{7,4}(67227)\equiv343\pmod{2401}$, as predicted.

## 7. Checker scope and reproduction

I inspected [check.py](../check.py), [mutate.py](../mutate.py) and the [Lean correspondence](../lean/faithfulness.md). The arithmetic checker implements the stated logarithmic derivative and order window. The perturbations exercise rejection paths. My Python computations use no code from these programs or the exploration files. I transcribed the input eta rows from the proof and used the JSON for comparison. The first solve derives the witness before reading its entries.

I re-elaborated [Tower.lean](../lean/Tower.lean), [Bounds.lean](../lean/Bounds.lean) and [Witness.lean](../lean/Witness.lean) with Lean 4.33.1. The finite part-count definition, shifts, reversed exponents after clearing, and the relative scaling $7^{a+1}u=7^b w$ agree with the paper. The coefficient bound and base-$2^{1024}$ argument support unpacking 72 coefficients. The clearing factor has constant term 1. The final theorem assumes the two independent families, their support properties, compatible transitions after clearing denominators, and the initial identity. The modular arguments establishing those assumptions remain on paper. The [Lean log](lean_review.txt) lists the axioms. I did not run the submitted mutation harnesses.

Run the independent computations from the directory containing the proof with

~~~sh
bash audit-astra/run.sh
~~~

The scripts need Python 3.9 or later with its standard library and were tested with 3.12.3. The run is sequential. It writes the CSV files and logs beside the scripts. The local Lean check is separate and optional, using an installed toolchain and existing Mathlib objects. Run it with

~~~sh
bash audit-astra/lean_review.sh
~~~

The [Lean wrapper](lean_review.sh) allows `LEAN_BIN` and `FC` overrides and places temporary files under this audit directory. Peak resident memory was about 59 MiB for the Python checks and 1.6 GiB for Lean. I pinned each run to one core.
