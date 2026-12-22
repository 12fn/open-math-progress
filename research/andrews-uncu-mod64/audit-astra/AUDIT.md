# Referee report on the Andrews–Uncu congruences

**Verdict — SOUND for the claims actually made in [README.md, lines 3–49](../README.md).**

Both proofs of 6.1–6.3 work for the coefficients defined by equation (1.3). The partition description in the same paper gives a different sequence and **all three conjectures are false for that sequence**. The directory correctly distinguishes them. I found a defect in the source used for the optional argument in §8 and verified the seven needed congruences independently below. Neither main proof depends on §8.

## Findings by location

| Location | Severity | Finding and consequence |
|---|---|---|
| [Baruah, Das, Saikia and Sarma (BDSS), abstract and p. 2 after (1.3)](https://arxiv.org/pdf/2609.37920v1#page=2) | **Fatal for the literal interpretation** | The stated conditions give 1 at 1 and 21 at 12. Equation (1.3) gives 0 and 22. Even restricting the description to even totals fails. [proof.md, lines 5–11 and 201–221](../proof.md) handles this correctly. |
| [proof.md, lines 223–242](../proof.md) and [README.md, line 50](../README.md), citing [Tang, Lemma 4.5 and Theorem 1.6](https://cdm.ucalgary.ca/article/download/77692/58513/271796#page=20) | **Material to the optional citation only** | Tang applies a theorem outside its range for five of the seven primes. The modularity assertion fails already at 19. The deductions from the printed (1.18) are valid. A replacement proof below certifies those instances at the full quoted moduli. The earlier result at 11 has no such range defect. |
| [lean/Main.lean, lines 8–12 and 40–56](../lean/Main.lean), [README.md, line 48](../README.md) | **Scope limitation, disclosed** | The Lean theorem for the product takes `ExactBound` as an argument. The argument is justified on paper. A successful axiom check alone cannot establish a theorem's hypotheses. |
| [lean/verify, lines 13–26](../lean/verify) | **Low, verification robustness** | The parser checks that each file reports something and that the listed axiom names are allowed. It does not require specific declaration names. For example, the report for `from_exactBound` alone would satisfy the parser for `Main`. I verified that the actual run includes `all_three` and the three literal refutations. A check for the expected declarations would catch future omissions. |

## 1. Which function?

[Andrews, §1, pp. 1 and 3 of the author's PDF](https://georgeandrews1.github.io/pdf/323.pdf#page=3) defines the ambient class by placing all evens below all odds. Andrews separately considers a restriction on multiplicities involving the largest even part. For Uncu's class the paper records the series $1/(q^2;q^4)_\infty^2$. Its reference [18] describes a forthcoming work. [BDSS, p. 17, reference Unc18](https://arxiv.org/pdf/2609.37920v1#page=17) identifies *Counting on 4-decorated Ferrers diagrams* as a **private communication**. I could not obtain that communication. [Uncu's own list](https://akuncu.com/talks-conferences/) has a 2018 talk with that title. I found no public text of the communication from which to attribute the disputed counting rule to Uncu. [Ray and Barman, (1.3)](https://arxiv.org/pdf/1812.08702#page=3) also record the same series as Andrews.

Write $L(N)$ for the printed partition rule, and $E(N)$ for the coefficient of $q^N$ in [BDSS (1.3)](https://arxiv.org/pdf/2609.37920v1#page=2). The [first equality of (3.2)](https://arxiv.org/pdf/2609.37920v1#page=7) confirms the series used for the congruences. Both conventions include one empty partition at zero.

* **Counting rule.** In an ordinary partition, the even parts must be distinct, every even must be smaller than every odd, and odd parts can repeat. Either class can be empty. The all-ones partition shows $L(2t+1)>0$ for every $t\ge0$. Its first odd-index counts are $1,2,4,6,10,16,23$.
* **Series convention.** Andrews's series counts ordered pairs of partitions into odd parts with each part doubled. Hence $E(2t+1)=0$. Before doubling, write the multiplicity of each odd part $u$ in binary in each partition separately. Bit $i$ selects the distinct part $2^i u$. Unique odd part and power of two in each positive integer give the inverse map. Thus $E(2t)$ counts ordered pairs of distinct-part partitions of total $t$. Two independent choices per size give $A(t)=[x^t]\prod_{s\ge1}(1+x^s)^2$. Algebraically $(q^2;q^4)_\infty=f_2/f_4$, as required.

I filtered **all** ordinary partitions of each $N\le42$ after generating them, counted ordinary odd-part and distinct-part partitions separately, and paired them by total weight. [audit.py](audit.py) and [audit.log](audit.log) give the enumeration. For $N=12$, grouping by maximum even part $0,2,4,6,8,10,12$ gives $15,2,0,1,1,1,1$. For $t=6$, the distinct counts from weight 0 to 6 are $1,1,1,2,2,3,4$, so the ordered-pair count is $2(4+3+2)+2^2=22$. This is the first even disagreement.

| Conjecture | Valid parameters | Literal evaluation | Series evaluation |
|---|---|---|---|
| 6.1 | $n=k=0,\ r=1$ | $L(42)=1768\equiv8\pmod{16}$ | $E(42)=2048\equiv0\pmod{16}$ |
| 6.2 | $p=7,\ n=k=0,\ r=1$ | $L(22)=118\equiv54\pmod{64}$ | $E(22)=128\equiv0\pmod{64}$ |
| 6.3 | $p=11,\ n=0,\ k=1$ | $L(20)=87\equiv23$, but $157L(0)\equiv29\pmod{64}$ | $E(20)=93\equiv29\equiv157E(0)\pmod{64}$ |

The classification in §7 is also exact. A fixed positive maximum even part occurs once, smaller evens are optional, and only larger odds can occur with arbitrary multiplicity. The maximum-zero class consists of all odd-part partitions. My grouping agrees with each entry of [literal.txt](../checks/literal.txt).

## 2. Audit of the proof for $E$

Line references below refer to [proof.md](../proof.md). I checked the exponents, moduli and quantifiers against [BDSS, pp. 15–16](https://arxiv.org/pdf/2609.37920v1#page=15). No stronger condition on $n,k,r$ or extra congruence class of $p$ is assumed.

### Lines 34–59. Indexing and the lift

Use $q=e^{2\pi iz}$ and $f_d=\prod_{s\ge1}(1-q^{ds})$. The series for $a$ is supported on $s=12t+1$, where $a(s)=A(t)$. For $m,n\ge1$ set

$$
C(m,n)=\sum_{d\mid\gcd(m,n)}d^{15}a(mn/d^2).
$$

For $(m,6)=1$ every divisor of $m$ squares to 1 modulo 12. Thus $mn/d^2\equiv1$ forces $n\equiv m\bmod12$ even before summation. Symmetry of $C$ is exact.

Set $W(z)=\eta(2z)^2/\eta(z)^2$ and $H(z)=\eta(z)^{62}/\eta(2z)^{30}$. Their coefficients at $q^{s/12}$ are $a(s)$ and $b(s)$ respectively. Write $D$ for the same divisor sum with $b$ in place of $a$. Both series start at $q^{1/12}$ and $H/W=(f_1^2/f_2)^{32}$. Each factor $(1-q^s)/(1+q^s)$ is $1$ modulo 2 in integral formal series. In squaring $1+2^jV$, the two correction terms have factors $2^{j+1}$ and $2^{2j}$. Five squarings starting at $j=1$ suffice. All denominators after removing leading powers have constant term 1. This proves $b\equiv a\bmod64$ coefficientwise, including the zero positions.

### Lines 61–77 and 182–187. Groups, weights, characters and cusps

I used the [eta-quotient criterion and Ligozat order formula in Rouse–Webb, p. 2](https://arxiv.org/pdf/1311.1460#page=2), also [BDSS, Lemmas 2.2–2.3](https://arxiv.org/pdf/2609.37920v1#page=5). For $\prod_{\delta\mid N}\eta(\delta z)^{r_\delta}$ the order at denominator $c\mid N$ is

$$
\frac{N}{24c\gcd(c,N/c)}
\sum_{\delta\mid N}\frac{r_\delta\gcd(c,\delta)^2}{\delta}.
$$

| Form | Group level | Weight | Two criterion sums | Orders at $\infty,0$ |
|---|---:|---:|---:|---:|
| $H^{12}$ | 2 | 192 | $24,1128$ | $1,47$ |
| $F(z)=H(12z)$ | 288 | 16 | $24,1128$ | $1,47$ |
| $P_j^{12}$ | 2 | 192 | $24j,24(48-j)$ | $j,48-j$ |
| $B=\eta(2z)^{16}/\eta(z)^8$ | 2 | 4 | $24,0$ | $1,0$ |

These four rows have even weights and square products of arguments, hence trivial character. In particular $12^{62}/24^{30}=2^{34}3^{32}$. For $F$ the ratio of the two gcds $\gcd(c,24)/\gcd(c,12)$ is 1 or 2. The sum in the order formula is at least $(4/24)\gcd(c,12)^2$. The orders are 1 when $8\mid c$ and 47 otherwise. All cusps are covered. Even minimality can be checked. By [eta inversion](https://dlmf.nist.gov/23.18#E5), $F|_{16}S$ starts at $q^{47/288}$, so a period $N$ at zero for a $\Gamma_0(N)$ form with Dirichlet character requires $288\mid N$.

$H$ itself has a nontrivial multiplier on $\Gamma_0(2)$. Since $H^{12}=\Delta(z)^{31}/\Delta(2z)^{15}$ is invariant under the weight-192 action, the ratio $(H|_{16}\gamma)/H$ takes values in twelfth roots of unity. The denominator never vanishes on the upper half-plane. By connectedness the ratio is a constant $\nu(\gamma)$. The right action implies multiplicativity, and the leading power gives $\nu(T)=e^{2\pi i/12}$ for translation by 1. The positive cusp orders of the twelfth power give decay for $H$. For $\gamma\in K$ (upper right divisible by 12, lower left by 24), conjugation by $\operatorname{diag}(1,12)$ gives entries $a,b/12,12c,d$ and lower left divisible by 288. Evaluating the transformation of $F$ at $z/12$ proves $\nu(\gamma)=1$.

### Lines 79–110. The nonstandard Hecke sum

Let $T=\left(\begin{smallmatrix}1&1\\0&1\end{smallmatrix}\right)$, $U=\left(\begin{smallmatrix}1&0\\2&1\end{smallmatrix}\right)$ and $M=\left(\begin{smallmatrix}a&12b\\0&d\end{smallmatrix}\right)$ with $ad=m$, $a,d>0$ and $0\le b<d$. In $G_m=m^7\sum_M H|_{16}M$, the sum over translations kills $s$ unless $d\mid s$ and contributes $d$ otherwise. The scalar is $m^7m^8d^{-16}d=a^{15}$. On putting $s=d\ell$ the output index is $n=a\ell$, so $s=mn/a^2$. This yields exactly $D(m,n)$, with no missing divisor or change of normalization for composite $m$.

I checked the multiplier term by term. The reductions by $T,U$ decrease the absolute value of the lower coordinate of a primitive first column with odd upper and even lower coordinate. The upper coordinate remains odd, so the second division is legitimate. The zero-lower-coordinate case gives $\pm T^b$. For the determinant-$m$ matrices, reducing the first column to its positive gcd leaves precisely translation by multiples of $d$ in the upper right. Since $12$ is invertible modulo $d$, the representatives are unique. Right multiplication by a generator permutes the left classes, even for nonsquarefree $m$.

* For $T$, in $MT=\gamma'M'$ the first column forces $a'=a$, and the upper triangular integral $\gamma'$ has diagonal $(1,1)$. Its translation is $a/d\equiv m\bmod12$ in residue notation.
* For $U$, write the lower row of $\gamma'$ as $(c',e')$. Then $c'a'=2d$ and $12b'c'+e'd'=d$. Hence $c'$ is even and $c'/2\equiv d/a'\equiv a'd\equiv me'\bmod12$. Comparison of the upper right entries gives $12\mid\gamma'_{12}$. Thus $24\mid c'-2me'$, which is the stronger divisibility needed for $\gamma'U^{-m}\in K$.

In each case $\nu(\gamma')=\nu(\gamma)^m$. The central sign acts trivially. For cusp decay one can factor $M\sigma$ for any integral cusp representative $\sigma$ as a unimodular matrix followed by a positive upper triangular matrix. Decay of the first slash follows by taking twelfth powers, and a positive rescaling of imaginary part preserves it. This argument does not require the individual summands to be modular on $\Gamma_0(2)$.

### Lines 112–133. Exact determination from 48 indices

For $m\equiv7\bmod12$ the leading indices are $7,19,31,43$, and for $m\equiv11\bmod12$ they are $11,23,35,47$. All are strictly below 48. Put $P_j=\eta(z)^{64-2j}\eta(2z)^{2j-32}$. For $P_j/H^m$ the sums are $2(j-m)$ and $96(1-m)-2(j-m)$, multiples of 24. The weight is even and the argument product a rational square. Only the transformation of this quotient is needed, so possible poles at the cusps are harmless. This gives $P_j$ the same weight 16 and multiplier $\nu^m$ as $G_m$.

The $P_j$ have integral series with unit leading coefficient and the prescribed support. Increasing-index elimination uses no division, and preserves multiples of 64. If the remainder $R$ is nonzero, $R^{12}$ has order at least 49 at infinity, weight 192, trivial character and decay at every cusp. The two cusps of $\Gamma_0(2)$ are distinguished by parity of a reduced denominator. $B^{48}$ has order 48 at infinity, 0 at the other cusp and no interior zeros. Consequently $R^{12}/B^{48}$ is a holomorphic function on the compact curve $X_0(2)$ with a zero. This forces $R=0$. The exact expansion for arbitrary initial coefficients follows before reduction. For the extension to all 48 basis indices, distinct unit leading terms force uniqueness even though the other basis elements need not have the same multiplier. This proves precisely the `ExactBound` used by Lean.

### Lines 135–178. Finite square, propagation and parameter ranges

I recomputed $A$ by counting pairs of odd-part partitions. I recovered all 193 exact coefficients, all 32 recorded sums and all 384 residues, including the unsupported positions. Distinct indices in either class are coprime. The one composite diagonal is a useful check. At $m=35$, $d=5,7$ give $5^{15}A(4)+7^{15}A(2)\equiv26\bmod64$. Including $d=1,35$ gives $27+26+11=64$. All other diagonal triples match the printed table. As a negative control $C(7,7)\equiv64\bmod128$.

There is no circular extension. First (4) proves each of the eight **small** rows for every column. For an arbitrary relevant $m$, each of the first 48 columns vanishes by support or is the transpose of an entry already proved. Only then does (4) apply to that $m$.

For every prime $p>3$ with $p\equiv3\bmod4$, the two possible classes are exactly 7 and 11 modulo 12. The prime row gives $a(pt)\equiv0\bmod64$ when $p\nmid t$, and at column $pt$ gives $a(p^2t)\equiv-p^{15}a(t)\bmod64$ **even when $p\mid t$**. Since $p^2\equiv1\bmod8$, three squarings give $p^{16}\equiv1\bmod64$. For $\lambda_p=p^2+3p+3$ we have $p\lambda_p+1=(p+1)^3$ and $4\mid p+1$. Cancellation by the unit $p$ gives $-p^{15}\equiv\lambda_p\bmod64$.

* **6.3.** Iterate $k$ times starting from $t=12n+1$. Then $s=p^{2k}t\equiv1\bmod12$ and $a(s)=E((s-1)/6)$ with argument $2p^{2k}n+(p^{2k}-1)/6$. The right side is $\lambda_p^k E(2n)$. This includes $n=0$ and the identity at $k=0$.
* **6.2.** Put $u=p(12n+1)+12r$. For every integer $1\le r\le p-1$, including the two endpoints, $u>0$ and $p\nmid u$. Begin at $a(pu)\equiv0$ and iterate $k$ times. For $s=p^{2k+1}u\equiv1\bmod12$ the argument is exactly $2p^{2k+2}n+2p^{2k+1}r+(p^{2k+2}-1)/6$. This also works at $n=k=0$.
* **6.1.** Set $p=11$ and reduce modulo 16. The full range is $1\le r\le10$.

In each translation the argument is an even integer since $p^2\equiv1\bmod12$. The primality and residue restrictions matter. For example $p=5$, $k=n=0$, $r=1$ would give $E(14)=32$ in 6.2.

### Lines 180–199. The level-288 alternative

For $(m,6)=1$, every common divisor in [Stein's formula, Proposition 1.1](https://wstein.org/papers/generating_hecke/generating_hecke/node2.html) is a unit at level 288. Thus the coefficients of $T_m F$ are exactly $D(m,n)$ for every such $m$. Its constant term is zero. The index is $288(1+1/2)(1+1/3)=576$. [Sturm's theorem as stated in Stein, Theorem 9.18](https://www.wstein.org/msri06/refs/stein-book-on-modular-forms.pdf#page=182) applies to integral coefficients at infinity, including the prime 2 dividing the level. Testing **through** $16\cdot576/12=768$ makes the first possible nonzero reduced coefficient strictly later than the bound. Applying the theorem to $T_mF/2^i$ for $i=0,\ldots,5$ is legitimate by induction on global coefficient divisibility. Each scalar quotient is still a holomorphic modular form.

The large checker uses [Jacobi's triple product](https://dlmf.nist.gov/20.5#E9) at alternating sign and [Euler's pentagonal theorem](https://dlmf.nist.gov/27.14#E4) at $x^2$. Multiplication by $1+2\sum_{i\ge1}(-1)^i x^{i^2}$ leaves $\prod_{s\ge1}(1-x^{2s})$. Its exponents satisfy $12j+1=(6\ell-1)^2$. Exactly one sign of the square root is $-1\bmod6$, also for $j=0$. The convolution uniquely determines the coefficients modulo 64.

I independently compared **every byte** of [large.bin](../checks/large.bin) to two-color odd-part counts. Then I checked all $128\times768$ entries using $T_pT_t=T_{pt}+[p\mid t]p^{15}T_{t/p}$ and the prime formula. All vanish. This proof uses the same symmetry argument and needs no small-group interpolation.

### Additional attempts to falsify the small bound

[audit.py](audit.py) reconstructs the triangular representatives with Bézout coefficients and verifies the permutations and membership in $K$ for **215,542** generator actions, covering all positive $m\le768$ coprime to 6. It computes eta coefficients by logarithmic differentiation, checks the lift for 4,301 coefficients and fits $D$ on columns 1–48 over the integers. The fitted series match through column 240 for every one of the 36 relevant rows $m\le215$. These are finite stress tests. The argument on $X_0(2)$ establishes the general statement.

## 3. The issue in the optional fixed-prime argument

The use of [Tang, (1.6), Theorem 1.6 and (1.18), pp. 177–179](https://cdm.ucalgary.ca/article/download/77692/58513/271796#page=3) in §8 is logically correct **given (1.18)**. Tang's $Q_2=A$. Taking coefficients at $pn+r$ in (1.18) covers all nonzero residues, despite the shorter range in (1.20). Iterating the coefficient relation at $pn$ multiplies the shifted index by $p^2$ each time. All seven triples are transcribed correctly. The restriction $n\ge p$ when using $v=(n-p)/12$ is respected by choosing the smaller prime in each pair. For the composite row the split according to $5\mid d$ gives exactly $C(7,5n)+[5\mid n]5^{15}C(7,n/5)$, with the second term used only at $n=35$ in the small square.

### The problem in the cited proof

[Tang, Theorems 4.2–4.3, p. 193](https://cdm.ucalgary.ca/article/download/77692/58513/271796#page=19) require $0\le t\le m-1$. [The proof of Lemma 4.5, p. 195](https://cdm.ucalgary.ca/article/download/77692/58513/271796#page=21) sets $m=p$ and $t=u=(p^2-1)/12$. For $p\ge13$ this drops initial terms of the extracted progression. A modularity claim in characteristic zero cannot discard terms because their coefficients vanish modulo a power of two.

Here is an explicit check that the lemma's modularity assertion fails. Take $p=19$, $u=30$. Write $W=\eta(2z)^2/\eta(z)^2$ as above. The full extraction gives

$$
J(z)=\frac{\sum_{b=0}^{p-1}W((z+12b)/p)}{p\,W(pz)}
=\frac{q^{p/12}}{W(pz)}
  \sum_{v\ge-1} A(pv+30)q^v.
$$

The displayed $F$ of Tang's proof starts at $v=0$. Its difference from $J$ is the omission of $128q^{7/12}/W(19z)$ since $A(11)=128$.

To check invariance directly, $H/W=\eta(z)^{64}/\eta(2z)^{32}$ has trivial character on $\Gamma_0(2)$ by the criterion. Thus $W$ has weight zero and multiplier $\nu$. For $M_b=\left(\begin{smallmatrix}1&12b\\0&p\end{smallmatrix}\right)$, direct multiplication gives

$$
M_b U^p M_b^{-1}
=\begin{pmatrix}1+24bp&-288b^2\\2p^2&1-24bp\end{pmatrix}
=\gamma_b.
$$

Here $\gamma_b U^{-1}\in K$, since the lower left entry is $2(p^2-1)+48bp$. Therefore every summand in the numerator transforms under $U^p$ by $\nu(U)$. The denominator does too, since $\operatorname{diag}(p,1)U^p=U\operatorname{diag}(p,1)$. Hence $J$ is invariant under $U^p\in\Gamma_0(2p)$. The omitted term cannot be invariant. This would require $|q^{7/12}|$ to be unchanged, yet as $z=iy$ tends to $i\infty$ this modulus tends to 0 at $z$ and to 1 at $U^p z$. Tang's prefactor is a product of powers of $\Delta(z)$ and $B(pz)$, modular and nonvanishing on the upper half-plane. Multiplying by it cannot restore the lost transformation law.

### Independent repair for every triple used in §8

One can certify the needed statements without Tang's lemma. Use the single lift

$$
F_*(z)=\eta(12z)^{2046}/\eta(24z)^{1022}
       =W(12z)\left(f_{12}^2/f_{24}\right)^{1024}.
$$

It has weight 512, level 288, trivial character, criterion sums $24,36840$ and positive orders at every cusp (1 or 1535 by the same formula). Ten squarings give the required coefficient congruence modulo 2048. For each quoted $(p,c,e)$, [fixed.cpp](fixed.cpp) verifies $p^{511}\equiv-c\bmod 2^e$ and checks

$$
a(pn)+[p\mid n]p^{511}a(n/p)\equiv0\pmod{2^e}
\qquad(1\le n\le24576).
$$

Here and above a bracketed term is omitted if its condition fails. The bound is $512\cdot576/12=24576$ and $47\cdot24576/12=96256$ suffices for the counts. The same repeated mod-2 Sturm argument proves vanishing for every $n\ge1$. Taking $n=p+12v$ for $v\ge0$ yields $A(pv+u)\equiv cA(v/p)$ if $p\mid v$ and zero otherwise. This is (1.18) for the seven triples, independently of the results in §§4–5 of the submitted proof. The failed lemma therefore does not invalidate any claimed congruence here.

| $p$ | $c$ | $2^e$ | Indices of omitted $A$ terms |
|---:|---:|---:|---|
| 7 | 9 | 64 | none |
| 11 | 93 | 1024 | none |
| 19 | 101 | 128 | 11 |
| 23 | 89 | 2048 | 21 |
| 31 | 33 | 64 | 49, 18 |
| 43 | 125 | 128 | 111, 68, 25 |
| 47 | 305 | 2048 | 137, 90, 43 |

The omitted coefficients are all zero at their respective moduli, as [fixed.log](fixed.log) records. I make no assessment of Tang's other triples.

## 4. Numerical tests directly from the partition conditions

[sweep.py](sweep.py) constructs the original arguments in BDSS without using the Hecke identities. The tests use $p=7,11,19,23,31$, restricted to 11 for 6.1. For each $k=0,1$ I took both $n=0,1$ and **all** allowed $r$ in 6.1 and 6.2. For 6.3 I took $0\le n\le15$. The largest argument is $3,788,422$ at $(p,k,n,r)=(31,1,1,30)$.

| Conjecture | $k$ | Tests | Failures for $L$ | Failures for $E$ |
|---|---:|---:|---:|---:|
| 6.1 | 0 | 20 | 20 | 0 |
| 6.1 | 1 | 20 | 19 | 0 |
| 6.2 | 0 | 172 | 170 | 0 |
| 6.2 | 1 | 172 | 168 | 0 |
| 6.3 | 0 | 80 | 0 | 0 |
| 6.3 | 1 | 80 | 79 | 0 |
| **Total** | | **544** | **456** | **0** |

The totals count each conjecture separately. The 40 evaluations in 6.1 also occur in 6.2 at the stronger modulus. All 80 cases of 6.3 at $k=0$ are identities. [tests.csv](tests.csv) gives both sides reduced at the stated modulus, [sweep.log](sweep.log) the per-prime totals, and [counts.txt](counts.txt) the three columns $t,L(2t)\bmod64,A(t)\bmod64$ including a cross-check prefix.

1. **Count by length.** [count.cpp](count.cpp) uses increasing order. For an even sum $2t$, write $m=e+o$ for the number of parts with $e$ even parts and $o$ odd parts. Necessarily $o$ is even. Subtract the ordered list $2,4,\ldots,2e$ followed by $o$ copies of $2e+1$, then halve. The result is a weakly increasing nonnegative $m$-tuple of sum $t-T_m+o^2/2$, with $T_m=m(m+1)/2$. The strict gaps between the evens are at least 2 and the transition gap is at least 1. Adding the base list back after doubling proves bijectivity, including $e=0$ or $o=0$. The tuples are counted by partitions into at most $m$ parts, equivalently with parts at most $m$ by conjugation. Inserting any number of parts $m$ gives the recurrence in the code. For distinct partitions subtract $1,\ldots,m$ and pair the counts by weight.
2. **Count by part size.** [raw.cpp](raw.cpp) directly processes $1,\ldots,3{,}788{,}422$. Before any odd has appeared, the only parts are distinct evens. A new even extends only this state and is used at most once. A new odd extends either state with arbitrary multiplicity. This gives an independent count at the full argument sizes. A separate two-color count permits arbitrary multiplicities of each odd size for Andrews's series. Both large implementations use unsigned bytes, so wrapping modulo 256 preserves the two target moduli. The two methods agree on both sequences at all 604 sampled arguments, as recorded in [raw.log](raw.log).
3. **Exact control.** [audit.py](audit.py) compares exhaustive generation through 42 with the uncompressed two-state recurrence and independently enumerates the ordered pairs. It compares both large-sweep columns at every even $N\le512$ with exact integer counts and checks the product separately. No conjecture or modular lift supplies the partition values.

## 5. Supplied verification and reproducibility

I inspected the Python generators and verifiers, [Lean definition map](../lean/faithfulness.md), seven Lean files and the runners. The polynomial in [Product.lean](../lean/Product.lean) stabilizes in degree $t$ once the part bound reaches $t$. Integer packing is safe since $4^{192}=2^{384}<2^{400}$. The divisor scan covers all common divisors for positive inputs. The series in [Eta.lean](../lean/Eta.lean) agree with the eta units by $f_2=f_1\prod_s(1+q^s)$. The cancellations use units with constant coefficient 1. When $s\equiv1\bmod12$, Lean’s natural quotient $s/12$ is exactly $(s-1)/12$ in ordinary arithmetic. All shifts divided by 6 are exact and even. [Partitions.lean, lines 11–15 and 71–169](../lean/Partitions.lean) requires every part after an even to be strictly smaller and even. In descending order this is precisely the literal rule. Fuel $2N$ suffices since sum plus cap decreases at each step. The three refutations are unconditional.

The successful [replay](replay.sh) used local Lean 4.33.1 with two Lean threads. It rebuilt in a disposable copy, reproduced the submitted [verification.log](../verification.log), rejected all eight mutations, regenerated all three certificates and compared them byte for byte. [replay.log](replay.log) includes the axiom reports. Only `propext`, `Classical.choice` and `Quot.sound` appear as dependencies.

**Access and execution limits.** The private Uncu text was unavailable. The source comparison above is limited to the public records. During my first replay, isolating the home directory caused the Lean toolchain manager to start a download from the Lean release server, outside the requested web scope. I stopped it and removed the partial download. The successful run used the preinstalled compiler directly with socket creation and connections blocked by [offline.py](offline.py). The full second count took [11 min 56 s](raw-time.log) on one core. The [replay](replay-time.log) peaked at about 2.1 GiB of resident memory. All writes were confined to `audit-astra/`. No repository history tools were used.

### Reproduction

Run from `audit-astra/` with Python 3, a C++17 compiler and assertions enabled. The Lean replay additionally uses Bash, Linux libseccomp, the installed version of Lean and the existing Mathlib build at `$FC` (default `$HOME/lean/formal-conjectures`). The second large count can take more than ten minutes. To check the small evidence alone, `python3 -B audit.py` uses the saved `counts.txt`.

~~~sh
set -e
export TMPDIR="$PWD" PYTHONDONTWRITEBYTECODE=1
for name in count fixed raw; do
    g++ -O3 -std=c++17 -Wall -Wextra "$name.cpp" -o "$name"
done
python3 -B sweep.py > sweep.log
python3 -B audit.py > audit.log
./fixed > fixed.log
./raw > raw.log
python3 -B offline.py ./replay.sh > replay.log
~~~
