# A two-variable Hecke argument for the Andrews–Uncu congruences

## Statement and convention

Let $f_d=\prod_{s\ge1}(1-q^{ds})$ and take $\mathcal{EO}_u$ from (1.3) of [Baruah, Das, Saikia and Sarma, arXiv:2609.37920v1, p. 2](https://arxiv.org/pdf/2609.37920v1#page=2). In particular
```math
\sum_{t\ge0}\mathcal{EO}_u(t)q^t=f_4^2/f_2^2,\qquad
\sum_{t\ge0} A(t)x^t=\prod_{s\ge1}(1+x^s)^2,\quad
A(t)=\mathcal{EO}_u(2t).
```
This is also the series used in (3.2). The prose on p. 2 gives a different function, treated at the end.

Here is the exact main statement, with mathematical typesetting normalized, from [p. 15](https://arxiv.org/pdf/2609.37920v1#page=15).

> **Conjecture 6.2.** For all $n,k\geq 0$, prime $p>3$ with $p\equiv 3\pmod 4$ and $1\leq r\leq p-1$, we have
> ```math
> \mathcal{EO}_u\left(2p^{2k+2}n+2p^{2k+1}r+
> \frac{p^{2k+2}-1}{6}\right)\equiv0\pmod{64}.
> ```

We prove this and the following two statements, giving the exact formulas and quantifiers of the companion conjectures in the same version. All parameters other than the prime are integers.

* **6.1** (p. 15). For $n,k\ge0$ and $1\le r\le10$,
```math
\mathcal{EO}_u\left(2\times11^{2k+2}n+2\times11^{2k+1}r+
\frac{11^{2k+2}-1}{6}\right)\equiv0\pmod{16}.
```
* **6.3** ([p. 16](https://arxiv.org/pdf/2609.37920v1#page=16)). For primes $p>3$ with $p\equiv3\pmod4$, put $\lambda_p=p^2+3p+3$. For $n,k\ge0$,
```math
\mathcal{EO}_u\left(2p^{2k}n+\frac{p^{2k}-1}{6}\right)
\equiv\lambda_p^k\mathcal{EO}_u(2n)\pmod{64}.
```

## 1. A symmetric array

Write $q=e^{2\pi i z}$ for $\Im z>0$ and $\eta(z)=q^{1/24}f_1$. Use the index shift
```math
a(s)=\begin{cases}A((s-1)/12)&s\equiv1\pmod{12},\\0&\text{otherwise}.\end{cases}
```
For $m,n\ge1$ define
```math
C(m,n)=\sum_{d\mid (m,n)}d^{15}a(mn/d^2).
\qquad\text{(1)}
```
This is symmetric. For $m$ prime to 6, every $d\mid m$ has $d^2\equiv1\pmod{12}$, since an odd square is 1 mod 4 and a nonzero square is 1 mod 3. Thus $C(m,n)=0$ unless $n\equiv m\pmod{12}$.

We will prove that for $m\equiv7,11\pmod{12}$ the row $C(m,\cdot)$ vanishes modulo 64 if it vanishes through column 48. This gives an infinite result from a square of side 48. A separate proof with side 768 is given in §6.

Define
```math
H(z)=\frac{\eta(z)^{62}}{\eta(2z)^{30}}
=\sum_{s\ge1}b(s)q^{s/12}.
```
Factoring out $q^{1/12}f_2^2/f_1^2$ leaves $(f_1^2/f_2)^{32}$. The series $f_1^2/f_2$ is 1 mod 2 by reducing each factor. Squaring a series $1+2^j V$ gives a series congruent to 1 mod $2^{j+1}$ for $j\ge1$. Five squarings therefore give
```math
b(s)\equiv a(s)\pmod{64}.
\qquad\text{(2)}
```
All coefficients are integral by the product expansions.

## 2. Transformation on the smaller group

We use the standard eta-quotient criterion and cusp order formula as in [the source, Lemmas 2.2–2.3](https://arxiv.org/pdf/2609.37920v1#page=5), also given in [Rouse–Webb, §1](https://arxiv.org/pdf/1311.1460). For integral weight, if both $\sum_{\delta\mid N}\delta r_\delta$ and $\sum_{\delta\mid N}(N/\delta)r_\delta$ are multiples of 24, the eta quotient transforms on $\Gamma_0(N)$ with trivial character in the even-weight, square-product cases here. For a rational square product one may first multiply by powers of $\eta(\delta z)^{24}$ to remove negative exponents and then divide back. At level 2 the orders at $\infty,0$ of $\eta(z)^u\eta(2z)^v$ are $(u+2v)/24,(2u+v)/24$ when the character is trivial and the criterion applies. These are the two cusps, represented by fractions with even and odd denominator respectively. The classification also follows by completing a primitive column to a unimodular matrix, choosing the other column to have even bottom entry in the odd-denominator case.

Use the right action
```math
(h|_w M)(z)=(\det M)^{w/2}(cz+d)^{-w}h(Mz),
\quad M=\begin{pmatrix}a&b\\c&d\end{pmatrix},\quad\det M>0.
```
Let $\Gamma=\Gamma_0(2)$. The twelfth power $H^{12}=\Delta(z)^{31}/\Delta(2z)^{15}$, with $\Delta=\eta^{24}$, has weight 192 on $\Gamma$, trivial character and orders $1,47$. It is holomorphic without zeros on the upper half-plane. Consequently $H|_{16}\gamma=\nu(\gamma)H$ for $\gamma\in\Gamma$, where the ratio is constant by connectedness and $\nu^{12}=1$. The slash action makes $\nu$ a character. The twelfth power also shows that $H$ decays at all cusps.

We need that $\nu$ is trivial on
```math
K=\left\{\begin{pmatrix}a&b\\c&d\end{pmatrix}\in\Gamma:
12\mid b,\ 24\mid c\right\}.
```
Indeed $F(z)=H(12z)$ satisfies the criterion at level 288 with sums $12\cdot62-24\cdot30=24$ and $24\cdot62-12\cdot30=1128$. The product $12^{62}/24^{30}$ is a square and the weight is 16. For $\gamma\in K$ the matrix with entries $a,b/12,12c,d$ belongs to $\Gamma_0(288)$, proving the assertion on substituting $z/12$ into the transformation of $F$.

For $m$ prime to 6, put
```math
G_m=m^7\sum_{\substack{ad=m\\a,d>0}}\ \sum_{0\le b<d}
H|_{16} M_{a,b,d},\qquad M_{a,b,d}=\begin{pmatrix}a&12b\\0&d\end{pmatrix}.
```
In each inner sum, summing $e^{2\pi i sb/d}$ retains just the terms with $d\mid s$ and contributes $d$. Including the normalization, the factor is $m^{15}d^{-15}=a^{15}$. Hence
```math
G_m=\sum_{n\ge1}D(m,n)q^{n/12},\qquad
D(m,n)=\sum_{t\mid(m,n)}t^{15} b(mn/t^2)
\equiv C(m,n)\pmod{64}.
\qquad\text{(3)}
```
In particular $D$ is integral and is supported on $n\equiv m\pmod{12}$ by the same argument as for $C$, since $b$ is supported on $1\bmod12$.

**Transformation claim.** $G_m|_{16}\gamma=\nu(\gamma)^mG_m$ for $\gamma\in\Gamma$.

It suffices to check
```math
T=\begin{pmatrix}1&1\\0&1\end{pmatrix},\qquad
U=\begin{pmatrix}1&0\\2&1\end{pmatrix}
```
and $-I$, the last acting trivially. Indeed, on a primitive first column $(x,y)^t$ with $x$ odd and $y$ even, left powers of $T$ can make $|x|\le |y|/2$ if $y\ne0$. Powers of $U$ then make $|y|\le |x|$, strictly reducing the original nonzero $|y|$. When $y=0$ the remaining matrix is a signed power of $T$.

Our matrices $M$ are representatives for left $\mathrm{SL}_2(\mathbb Z)$-classes of integral matrices of determinant $m$. Unimodular row operations first make the first column $(a,0)^t$ with $a>0$ its gcd. Then $d=m/a$, and the upper right entry can be changed by multiples of $d$, with $12b$ running once through all residues since $(d,12)=1$. This also proves uniqueness. Thus for fixed $\gamma=T$ or $U$ we have $M\gamma=\gamma'M'$ with $\gamma'\in\mathrm{SL}_2(\mathbb Z)$ and $M\mapsto M'$ a permutation. Write the entries of $M'$ as $a',12b',0,d'$.

For $\gamma=T$, $\gamma'$ is upper triangular with positive diagonal and hence has diagonal $1,1$, so $a'=a,d'=d$. Its upper right entry is congruent to $a/d\equiv ad=m\bmod12$, using the inverse of $d$ modulo 12. Thus $\gamma'T^{-m}\in K$. For $\gamma=U$, write $(c',e')$ for the bottom row of $\gamma'$. Comparing bottom rows gives
```math
c'a'=2d,\qquad 12b'c'+e'd'=d.
```
In particular $c'$ is even, $e'\equiv d/d'\bmod12$ and $c'/2\equiv d/a'\equiv m e'\bmod12$, since $a'^2\equiv1\bmod12$. The upper right entry of $\gamma'$ is divisible by 12 by comparison of the second columns modulo 12. Hence $\gamma'U^{-m}\in K$. In both cases $\nu(\gamma')=\nu(\gamma)^m$. Summing proves the claim.

Every term of $G_m$ decays at each cusp. Indeed upon slashing further by an integral cusp representative, factor the resulting matrix as an element of $\mathrm{SL}_2(\mathbb Z)$ times an upper triangular matrix with positive diagonal as above. The first factor gives a cusp expansion of $H$ with decay, and the second replaces $z$ by a positive rational multiple plus a real translation, with a constant slash factor. This argument uses only the cusp behavior of $H^{12}$ and also applies to rational combinations of the summands.

## 3. Why 48 columns suffice

Fix $m\equiv7$ or $11\bmod12$. For $1\le j\le48$ with $j\equiv m\bmod12$ define
```math
P_j(z)=\eta(z)^{64-2j}\eta(2z)^{2j-32}
=q^{j/12}(1+\text{higher integral powers of }q).
```
The series in parentheses has integer coefficients. The two criterion sums for $P_j$ at level 2 are $2j,96-2j$. In particular $P_j^{12}$ has trivial character and orders $j,48-j$, so $P_j$ decays at both cusps. Also $P_j/H^m$ has weight $16(1-m)$ and criterion sums $2(j-m),96(1-m)-2(j-m)$ divisible by 24. Its product of arguments to their exponents is a square since the exponents are even. Thus $P_j$ has the same transformation as $G_m$.

In order of increasing $j$, subtract integer multiples of these four $P_j$ from $G_m$ to clear the four possible coefficients through index 48. The leading coefficients are 1. If the initial coefficients are all multiples of 64, so are the four multipliers by induction. Call the remainder $R$. Then $R^{12}$ transforms with trivial character and weight 192 and is holomorphic at all cusps. Its order at $\infty$ is at least 49 if it is nonzero. But
```math
B=\eta(2z)^{16}/\eta(z)^8
```
has weight 4, trivial character, orders $1,0$ at $\infty,0$ by the same criterion, and no zeros on the upper half-plane. Thus $R^{12}/B^{48}$ is holomorphic on the compact modular curve $X_0(2)$ and vanishes at $\infty$. It is identically zero by the maximum principle. This proves the exact expansion of $G_m$ in the four $P_j$, including when the initial coefficients are arbitrary integers. By (3) we have established
```math
\big(64\mid C(m,n)\text{ for }1\le n\le48\big)
\quad\Longrightarrow\quad
\big(64\mid C(m,n)\text{ for every }n\ge1\big).
\qquad\text{(4)}
```

Here is the exact uniqueness statement used in the Lean files. Extend the product definition of $P_j$ to all $1\le j\le48$. If $G_m$ and $\sum_{j=1}^{48}c_jP_j$ agree through index 48, they agree everywhere. Indeed the four-term expansion just proved supplies one such vector with the unused entries zero. It is the unique matching vector since the leading terms are $q^{j/12}$ with coefficient 1. Equivalently, at a first index where two vectors differ their expansions must differ.

## 4. The finite calculation and symmetry

For $m,n\le48$ in the same one of the classes $7,11\bmod12$, all off-diagonal $a(mn)$ vanish mod 64 and the distinct indices in each class are pairwise coprime. Here is the diagonal calculation modulo 64. The middle column of contributions omits $d=1,m$.

| $m$ | $a(m^2)$ | $`\sum_{1<d<m,\ d\mid m}d^{15}a((m/d)^2)`$ | $m^{15}a(1)$ |
|---:|---:|---:|---:|
|7|9|0|55|
|11|29|0|35|
|19|37|0|27|
|23|25|0|39|
|31|33|0|31|
|35|27|26|11|
|43|61|0|3|
|47|49|0|15|

Here is a complete algorithm to reproduce the arithmetic. Start with $v_0=1$, $v_1=\cdots=v_{192}=0$. For $s=1,\ldots,192$, twice perform $v_t\gets v_t+v_{t-s}$ for $t=192,\ldots,s$ in descending order. Each pass multiplies by $1+x^s$ truncated after degree 192, so the result is exactly $A(t)$ for every required $t$ ($48^2/12=192$). For each listed $m$ and $1\le n\le48$, loop over $1\le d\le\min(m,n)$ dividing both. If $u=(m/d)(n/d)\equiv1\bmod12$, add $d^{15}v_{\lfloor u/12\rfloor}$ to the sum starting at zero. All sums are multiples of 64. The [exact certificate](checks/small.txt) records $v$ and all 32 sums on the possible support. [The independent checker](checks/check_small.py) performs this algorithm, including the other columns. The Lean calculation uses integer evaluation with a sufficiently large base.

By (4), each of the eight rows vanishes modulo 64 everywhere. Now take **any** $m\equiv7,11\bmod12$. For $1\le n\le48$, either the support condition gives zero, or $n$ is one of the eight indices and symmetry gives $C(m,n)=C(n,m)\equiv0$. A second application of (4) proves
```math
C(m,n)\equiv0\pmod{64}
\quad(m\equiv7,11\bmod12,\ n\ge1).
\qquad\text{(5)}
```
In particular this is uniform in the prime.

## 5. Return to the conjectures

Let $p>3$ be prime, $p\equiv3\bmod4$. Its class is 7 or 11 mod 12. Equation (5) at $m=p$ yields
```math
a(pt)\equiv0\quad(p\nmid t),\qquad
a(p^2t)\equiv-p^{15}a(t)\qquad(t\ge1)
\pmod{64},
```
where the second formula takes column $pt$. Since $p^2\equiv1\bmod8$, three squarings give $p^{16}\equiv1\bmod64$. Also $p\lambda_p+1=(p+1)^3$ is divisible by 64. Cancelling the odd unit $p$ gives $-p^{15}\equiv\lambda_p\bmod64$. Induction gives
```math
a(p^{2k}t)\equiv\lambda_p^k a(t)\pmod{64}\quad(k\ge0).
```
Take $t=12n+1$. The shifted subscript $s=p^{2k}t$ is 1 mod 12 and $(s-1)/6=2p^{2k}n+(p^{2k}-1)/6$, proving 6.3.

For 6.2 put $u=p(12n+1)+12r$. This is positive and prime to $p$ since $`1\le r<p`$ and $p\nmid12$. Hence $a(p^{2k+1}u)\equiv\lambda_p^k a(pu)\equiv0$. Now $s=p^{2k+1}u$ is 1 mod 12 and
```math
(s-1)/6=2p^{2k+2}n+2p^{2k+1}r+(p^{2k+2}-1)/6.
```
Thus the indicated even argument has the claimed congruence. Taking $p=11$ and reducing modulo 16 gives 6.1.

## 6. Alternative verification by ordinary Hecke operators

This route to (5) uses neither the transformation claim for $G_m$ nor the four-term expansion. The criterion in §2 gives $F=H(12z)$ weight 16 and trivial character at level 288. At each cusp of denominator $c\mid288$, the sign of the order is that of
```math
\frac{62}{12}\gcd(c,12)^2-\frac{30}{24}\gcd(c,24)^2
\ \ge\ \frac{4}{24}\gcd(c,12)^2>0.
```
Hence $F$ is a cusp form. For $(m,6)=1$, the ordinary weight-16 Hecke operator $T_m$ preserves this space and its coefficients are precisely $D(m,n)$ from (3), by the standard Hecke formula, including for composite $m$. Its constant term vanishes. The prime-modulus Sturm theorem, in the form recalled in [§2.2 of the source](https://arxiv.org/pdf/2609.37920v1#page=6), has bound
```math
\frac{16}{12}\cdot288(1+1/2)(1+1/3)=768.
```
If the coefficients through 768 are divisible by 64, apply Sturm mod 2 to $2^{-i}T_m F$ successively for $i=0,1,\ldots,5$. At each step all coefficients are integral by the previous step, and the first 768 positive ones are even. Division by a constant preserves holomorphic modularity. The theorem for integral Fourier coefficients at infinity permits primes dividing the level. This gives (4) with 768 in place of 48, using (2).

The [second certificate](checks/large.bin) gives $A(j)\bmod64$ as consecutive bytes for $0\le j\le49152=768^2/12$. To verify it, write $E(x)=\prod_{s\ge1}(1-x^s)$. By the Jacobi triple product and Euler pentagonal number theorem,
```math
\left(1+2\sum_{i\ge1}(-1)^i x^{i^2}\right)\sum_{j\ge0} A(j)x^j
=\frac{E(x)^2}{E(x^2)}\frac{E(x^2)^2}{E(x)^2}
=E(x^2)=\sum_{\ell\in\mathbb Z}(-1)^\ell x^{\ell(3\ell-1)}.
```
The first factor has constant term 1, so checking all coefficients in range proves their residues uniquely. The right-hand exponents satisfy $12j+1=(6\ell-1)^2$, with a unique choice of sign giving $6\ell-1$. [The checker](checks/check_large.py) verifies this identity and accumulates (1) for each of the 128 relevant $m\le768$ by adding the contribution from each $d\mid m$ in columns $dh$ for $1\le h\le768/d$. Every entry is zero mod 64. Applying the symmetry argument of §4 with 768 proves (5) again.

## 7. The partition description in the introduction

Let $L(N)$ count ordinary partitions of $N$ in which each even part is strictly smaller than every odd part and no even part repeats, as described in the abstract and immediately after (1.3). Empty part classes impose no comparison. This conflicts with (1.3) even when $N$ is even, for example $L(12)=21$ while $A(6)=22$.

For completeness, classify the partitions by their largest even part $b$, using 0 if absent. The count in each class is
```math
[x^N]\,x^b
\prod_{\substack{2\le e<b\\e\text{ even}}}(1+x^e)
\prod_{\substack{b<o\le N\\o\text{ odd}}}(1-x^o)^{-1}.
```
Indeed the positive $b$ is compulsory once, the smaller evens are optional once and the allowed odds are unrestricted. Sum over even $0\le b\le N$. The [certificate](checks/literal.txt) gives the total and each summand in increasing order of $b$. The [checker](checks/check_literal.py) instead lists every ordinary partition by recursively choosing the next part from 1 through the minimum of the previous part and remaining sum. This generates each nonincreasing partition once, terminating at remaining sum zero. Filtering at the end gives
```math
(L(0),L(12),L(20),L(22),L(42))=(1,21,87,118,1768).
```
Thus for this literal reading the three assertions are false.

* For 6.1, $n=k=0,r=1$ gives $L(42)=1768\equiv8\bmod16$.
* For 6.2, $n=k=0,p=7,r=1$ gives $L(22)=118\equiv54\bmod64$.
* For 6.3, $n=0,k=1,p=11$ gives $L(20)=87\equiv23\bmod64$, whereas $157L(0)\equiv29\bmod64$.

These examples concern only $L$. The proofs in §§1–6 use (1.3) throughout.

## 8. Relation to a published fixed-prime result

There is a way to supply the small square of §4 directly from earlier theorems. Dazhao Tang, [*Congruence properties modulo powers of 2 for partition pairs into distinct parts*, Contributions to Discrete Mathematics 20 (2025), 175–199](https://cdm.ucalgary.ca/article/download/77692/58513/271796#page=4), has $Q_2(t)=A(t)$ by (1.6). Theorem 1.6, specifically the series identity (1.18), gives
```math
\sum_{v\ge0}A(pv+(p^2-1)/12)x^v
\equiv c_p\sum_{v\ge0}A(v)x^{pv}\pmod{2^e}
```
for listed triples $(p,c_p,e)$ including
```math
(7,9,6),\ (11,93,10),\ (19,101,7),\ (23,89,11),\
(31,33,6),\ (43,125,7),\ (47,305,11).
```
Taking $v=pt$ gives $A(p^2t+(p^2-1)/12)\equiv c_pA(t)$. Taking $v=pn+r$, $`1\le r<p`$, gives zero. Iterating the former $k$ times on the latter proves the progression of 6.2 for each such prime modulo $2^e$ (each iteration multiplies the shifted index $12t+1$ by $p^2$). In particular **6.1 already follows with modulus 1024**. Use (1.18) itself here, since the range printed in (1.20) is narrower. All seven constants satisfy $c_p\equiv-p^{15}\equiv\lambda_p\bmod64$, yielding 6.3 for these primes too.

For $n\equiv p\bmod12$, $n\ge p$, substitute $v=(n-p)/12$ into the coefficient identity. Since $p\mid v$ iff $p\mid n$, it gives $C(p,n)\equiv0\bmod64$. This covers every pair of prime indices in the same class in §4 by taking the smaller prime first. For the remaining row $35$, on its possible support $n=11,23,35,47$, split (1) according to whether $5\mid d$ to obtain
```math
C(35,n)= C(7,5n)+
\begin{cases}5^{15}C(7,n/5)&5\mid n,\\0&5\nmid n.\end{cases}
```
The second term occurs only for $n=35$. All arguments in the row of 7 here are at least 7 and congruent to 7 mod 12. This supplies the same small square. The uniform extension to arbitrary primes uses (4) and symmetry. Neither computational route in §§1–6 requires Tang's theorem.

