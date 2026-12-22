# Adversarial audit of Thejitha–Fathima Conjecture 7.1

**Verdict — SOUND.** The proof establishes all nine congruences and the two additional residue classes for every integer $n\ge 0$. The extra classes apply to five and four triples respectively, giving 18 separate progressions. I found no gap in the mathematics or in the claimed scope of the Lean formalization. Independent tests found zero failures in 193,273,528 distinct progression checks. The only mathematical typo I found is a missing object in the source paper’s example on p. 3. The all-$n$ conclusion follows from the proof in Sections 2–4 of this audit.

## 1. Source, statement and findings

I checked the [versioned PDF](https://arxiv.org/pdf/2609.03926v4) of M. P. Thejitha and S. N. Fathima, *Overcolored Partition $k$-tuples Restricted by Parity of the Parts*, dated 15 November 2026. I inspected the displayed mathematics and indices on rendered pages 3 and 29. Page 30 starts the acknowledgments and references. The paper also has a **Theorem** 7.1 on p. 29, about modulus 3. The target is **Conjecture** 7.1 below it. The 31-page PDF I used has SHA-256 `180abdd399717e76b7a81f924d12e1dea1d311cf128246c49135d02d0a1f7780`.

### Definition and exact formulas

[Pages 1–2](https://arxiv.org/pdf/2609.03926v4#page=1) define tuples by summing the weights of their ordered components. [Page 3](https://arxiv.org/pdf/2609.03926v4#page=3) gives the overlining rule, “the first occurrence of a part may be overlined,” and the equivalent description “colored overpartitions with $rk$ and $sk$ colored even and odd parts, respectively”. For integers $r,s,k\ge1$, $\bar b^k_{r,s}(n)$ counts ordered tuples $(\pi_1,\ldots,\pi_k)$ of total weight $\sum_i|\pi_i|=n$. Each component permits $r$ colors for an even part and $s$ for an odd part. Each distinct size and color within that component has its own first occurrence. A component may be empty. Equivalently, append the component index to the color. The two descriptions are bijective, including at weight zero.

With $f_d=(q^d;q^d)_\infty=\prod_{j\ge1}(1-q^{dj})$, [the paper's equation (1.2)](https://arxiv.org/pdf/2609.03926v4#page=3) is

$$
\bar B^k_{r,s}(q):=\sum_{n=0}^\infty\bar b^k_{r,s}(n)q^n
=\frac{f_2^{(3s-2r)k}}{f_1^{2sk} f_4^{(s-r)k}}.\qquad\text{(1.2)}
$$

The exact two mathematical clauses of [Conjecture 7.1, p. 29](https://arxiv.org/pdf/2609.03926v4#page=29), with $n\ge0$ in both, are

1. $(r,s,k)\in\{(5,2,2),(4,4,5),(1,2,2),(3,1,6),(4,1,5)\}$,
   $$\bar b^k_{r,s}(25n+10)\equiv 0\pmod 5.$$
2. $(r,s,k)\in\{(5,3,2),(4,5,5),(1,3,2),(4,1,9)\}$,
   $$\bar b^k_{r,s}(25n+20)\equiv 0\pmod 5.$$

The transcription in [README.md](../README.md) lines 7–17 matches the wording, tuple order, symbols, punctuation and modulus. The table in [proof.md](../proof.md) lines 5–12 distinguishes the added offsets $15$ and $5$. The table at lines 125–133, [rows.csv](../certificates/rows.csv) lines 2–10 and [Main.lean](../lean/Main.lean) lines 5–8, 30–43 agree, including the last triple $(4,1,9)$. Equation (1) of the proof moves negative powers across the fraction bar correctly.

### Issues and scope

| Location | Severity | Finding and consequence |
|---|---|---|
| [Source p. 3](https://arxiv.org/pdf/2609.03926v4#page=3), example immediately above $\bar B_{r,s}(q)$ | Minor, source erratum | The paper gives $\bar b_{1,2}(2)=10$ but displays only nine objects. The missing one is the unmarked $1_1+1_2$. There are two choices for the part 2, four for two ones of the same color in total, and four for two ones of different colors. The displayed doubly marked mixed pair confirms independent overlining. The claimed 10, (1.2) and the directory's interpretation all agree. See [literal enumeration](counts.log). |
| scout/candidate.md (scout notes, not included) lines 12–14 | Low, archival reproducibility | The referenced `./run`, `results/colors.txt`, `results/theta.txt` and `PARTITION_PROOFS.md` are absent from `scout/`. The probe sources are present. The final proof and checks use none of these exploratory files or proposed Sturm bounds. |
| [README.md](../README.md) line 23, [faithfulness.md](../lean/faithfulness.md) line 15 | Scope, accurately disclosed | The Lean definition is the integer coefficient of (1.2). The bijection from decorated tuples and the translation of the printed statement are human checks. The bijection is elementary and checked below. |

No critical or major issue was found. I assessed correctness and reproducibility of the submitted result. I did not conduct a priority search.

## 2. Line-by-line mathematical audit

Line references in this section are to [proof.md](../proof.md). I checked the products and the finite appendix first so that the theta substitution has an independent justification. I use $Eh=h(q^2)$, $D=q\,d/dq$, $U_5 h=\sum_{i\ge0} [q^{5i}]h\,q^i$ and $P(Z)=1-Z+Z^2$.

### Lines 14–39 and 186–216. The generating function and the signed theta

**18–26.** For each fixed size $j$, color and component, multiplicity zero has one decoration and every positive multiplicity has two. The factor is $1+2\sum_{a\ge1}q^{aj}=(1-q^{2j})/(1-q^j)^2$. Multiplication is justified coefficientwise because sizes above the degree are irrelevant. The even-size product is $T=f_4/f_2^2$. The odd-size product is $H=(f_2/f_1^2)/T=f_2^3/(f_1^2f_4)$. Thus $H^{sk}T^{rk}$ is exactly (1.2), including constant 1. All $f_d$ are units over the integers and remain so modulo 5.

**188–205.** The finite products $W_j=\prod_{i=1}^j(1-q^i)$ have constant term 1. Here $T(N,k)$ is the signed summand defined on lines 188–194. For $k<N$, replacing $W_{a}$ by $W_{a-1}(1-q^a)$ in the summand gives the vertical recurrence. In the horizontal recurrence the sign changes and $(k+1)^2-k^2=2k+1$. At $k=N$, $T(N-1,N)=T(N,N+1)=0$ and $1-q^{N-k}=0$, so neither recurrence requires $W_{-1}$. For $k<N$ multiply the horizontal recurrence by $q^{N-k-1}$ to get $J_{k+1}=-(q^{N+k}-q^{2N})T(N,k)$. At $k=N$ the same formula reads $0=0$ by definition.

**205–214.** Subtracting the vertical recurrence leaves
$(q^{N-k}+q^{N+k}-2q^{2N})T(N,k)=J_k-J_{k+1}$.
The boundary sum is $q^N-q^{2N}$ since $T(N,0)=1$. The subtracted ones in $H_N$ and $H_{N-1}$ cancel twice this boundary by
$(1-q^{2N})-(1-q^N)^2=2(q^N-q^{2N})$.
The recurrence and $H_0=1$ now give $H_NE(W_N)=W_N^2$ by induction.

**216.** For degree $n$ take $N\ge2n$. If $k>n$, $k^2>n$. Otherwise $N-k\ge n$ and each product in the ratio agrees with $f_1$ through degree $n$. Unit inversion preserves that agreement. Consequently $H_N$ agrees with $1+2\sum_{k\ge1}(-1)^k q^{k^2}$, including the correct single contribution at $k=0$. This proves $af_2=f_1^2$ coefficientwise with no analytic limit or appeal to an unproved theta formula.

**28–39.** In $R=\mathbb F_5[[q]]$, $a$ and $Ea$ have constant 1. Since $1/a=f_2/f_1^2$ and $1/(Ea)=T$, the exponent of $Ea$ in $B$ is $(s-r)k$. Substituting $Ea=au$ gives $B=a^{-rk}u^{(s-r)k}$. The exponent of $u$ is negative in rows 1, 4, 5, 6 and 9.

### Lines 41–53. Projection and residue test

**41–45.** $D(q^i)=i q^i$, so $D^4$ multiplies by $i^4$, with $D^4(1)=0$. In $\mathbb F_5$, $1-i^4$ equals 1 on multiples of 5 and 0 elsewhere. Therefore
$$
H-D^4H=\sum_{j\ge0}h_{5j}q^{5j}
=\left(\sum_{j\ge0}h_{5j}q^j\right)^5 .
$$
The second equality uses both the characteristic and $h^5=h$ in the prime field. Truncation at each desired degree justifies the infinite sum. Comparison at degree $5j$ alone identifies $G=U_5 F$ when $F-D^4F=G^5$.

**47–53.** $D$ kills both $V^5$ and $V^{25}$, so every iterated derivative leaves these factors intact. Also $(GV^5)^5=G^5 V^{25}$. Hence shifting preserves both identities. Put $i=5n+t$. The coefficient of $q^{5i}$ in the shifted input is $[q^i] (GV^5)$, which is killed by $t^3-ct$. Here are all five residues of that multiplier in order.

| $c$ | $t=0$ | 1 | 2 | 3 | 4 | Forced offsets $5t$ in claim order |
|---|---:|---:|---:|---:|---:|---|
| $1$ | 0 | 0 | 1 | 4 | 0 | 10, 15 |
| $-1$ | 0 | 2 | 0 | 0 | 3 | 20, 5 |

At the two indicated residues the multiplier is invertible. This tests every $n\ge0$ without dividing by a potentially zero index.

### Lines 55–112. Duplication, invariant and differentiation

**57–63.** Write $C=\sum_{i\in\mathbb Z}q^{i^2}$. In $aC$ the ordered pairs of opposite parity cancel in pairs under swap. None is fixed by the swap. In $a^2+C^2$ their weight is $(-1)^{i+j}+1=0$. For $i+j$ even the inverse coordinates are $(x,y)=((i+j)/2,(i-j)/2)$, both integers. This is a bijection, including the axes and origin. The norm doubles and the weights become $(-1)^{x+y}$ and 2. Each norm has finitely many representations. This gives $aC=(Ea)^2$ and $a^2+C^2=2(EC)^2$, with no missing multiplicity.

**65–71.** From $aC=(Ea)^2$ one gets $C=au^2$. Hence $(EC)^2=a^2u^2 E(u^4)$, giving (4) after cancellation of $a^2$. The linear coefficients of $a,Ea,u$ are $-2,0,2$.

**75–89.** With $x=u^4$, $z=x^2$ and $v=E(x)$, (4) gives $v^2=(1+x)^2/(4x)$. Thus
$$
u^8P(v^2)=x^2-\tfrac14 x(1+x)^2+\tfrac1{16}(1+x)^4
=x^2-4x(1+x)^2+(1+x)^4=1-x^2+x^4
$$
in the prime field. Both $1/4=4$ and $1/16=1$ are used. Since $E(z)=v^2$ and $(Ea)^8=a^8u^8$, this proves $E(a^8P(z))=a^8P(z)$. A least positive exponent could not survive doubling. The constant is $P(1)=1$.

**91–97.** For $L=(Du)/u$, applying $D$ and dividing by the unit on each side of (4) uses no formal logarithm. On monomials $DE=2ED$, so $2L+8EL=4xL/(1+x)$. Rearrangement gives $4(1+x)EL=(x-1)L$, precisely (6). The constant of $1+x$ is 2.

**97–101.** The proposed $M=2a^4(z-1)$ obeys $EM=a^4(x-1)^2/2$ by $4xE(z)=(1+x)^2$. Multiplication by $4(1+x)$ gives $(x-1)M$. Both constants vanish. The linear coefficient of $L$ is 2 and that of $M$ is $2\cdot8\cdot2=32\equiv2$. A nonzero difference of order $h$ would have $2h=h+1$ because $4(1+x)$ is a unit and $[q] (x-1)=8\ne0$. Orders add in the series domain. This forces $h=1$, excluded by the coefficient check. In particular the proof really does resolve the possible linear ambiguity.

**103–112.** $Dz=8zL=16a^4z(z-1)=a^4z(z-1)$. Differentiating $a^8P(z)=1$ gives $8Da/a=-a^8P'(z)Dz$ with $-P'=1-2z$. As $8^{-1}=2$, the first rule is $Da=2a^{13}z(z-1)(1-2z)$. Multiplying $Du=uM$ by $a^8P(z)$ gives the second rule $Du=2a^{12}u(z-1)P(z)$. Both increments are 12.

## 3. Certificate audit, proof lines 114–184

**116–133.** In every row $F=a^m u^b$ and $G=a^t u^d g(z)$. I subtracted the proposed 25-fold shifts. The resulting pair $(m-25j,b-25\ell)$ must equal $(-rk,(s-r)k)$ as ordinary integers. I also recomputed $v=(m+48-5t)/8$, $w=(5d-b)/8$ and $2v+w+5\deg g$. The last number is the degree of the right side of the first identity in (8). Each row passed both polynomial tests.

| Row | $(r,s,k)$ | $(m,b)$ | $(j,\ell)$ | $(m-25j,b-25\ell)$ | $(t,d)$ | $g(Z)$ | $(v,w)$ | Degree | $c$ | Offsets |
|---:|---|---|---|---|---|---|---|---:|---:|---|
| 1 | (5,2,2) | (15,19) | (1,1) | (−10,−6) | (11,7) | $4+2Z$ | (1,2) | 9 | 1 | 10,15 |
| 2 | (4,4,5) | (5,0) | (1,0) | (−20,0) | (1,0) | $1$ | (6,0) | 12 | 1 | 10,15 |
| 3 | (1,2,2) | (23,2) | (1,0) | (−2,2) | (11,2) | $4+2Z$ | (2,1) | 10 | 1 | 10,15 |
| 4 | (3,1,6) | (7,13) | (1,1) | (−18,−12) | (11,17) | $1$ | (0,9) | 9 | 1 | 10,15 |
| 5 | (4,1,5) | (5,10) | (1,1) | (−20,−15) | (1,2) | $1$ | (6,0) | 12 | 1 | 10,15 |
| 6 | (5,3,2) | (15,21) | (1,1) | (−10,−4) | (11,9) | $2+4Z$ | (1,3) | 10 | −1 | 20,5 |
| 7 | (4,5,5) | (5,5) | (1,0) | (−20,5) | (1,1) | $1$ | (6,0) | 12 | −1 | 20,5 |
| 8 | (1,3,2) | (23,4) | (1,0) | (−2,4) | (11,4) | $2+4Z$ | (2,2) | 11 | −1 | 20,5 |
| 9 | (4,1,9) | (14,23) | (2,2) | (−36,−27) | (6,11) | $1$ | (4,4) | 12 | −1 | 20,5 |

**135–150.** For the term $p_e a^i u^{h+8e}$ the two contributions to the derivative, after extracting $a^{i+12}u^h$, are
$$
2p_e(Z-1)Z^e\{iZ(1-2Z)+(h+8e)P(Z)\}.
$$
Indeed $u^{8e}=z^e$ and each copy of $u$ contributes $(Du)/u$ from (7). Summation gives exactly $T_{i,h}$, including the $8Zp'$ term. Each iteration adds 12 to the first exponent, retains the second and raises the polynomial degree by at most 3. Thus $\deg p_4\le12$, $\deg g_1\le4$, $\deg g_3\le10$, $\deg(P^3g_1)\le10$. Rows 2, 5 and 7 have $p_4=0$ since both exponents of $F$ are multiples of five.

**152–180. Independent verification of (8).** I parsed the Markdown numbers and $(v,w)$ pairs in [algebra.py](algebra.py), then compared the data with the CSV and independently transcribed case lists. I used a different calculation from both submitted checkers. Testing at five prime-field elements would be insufficient, since even $Z^5-Z$ would pass. Instead I used all 25 elements of $K=\mathbb F_5[\eta]/(\eta^2-2)$, a field since 2 is a nonsquare.

For each $X\in K$ I computed two truncated series $A(\tau),U(\tau)$ with initial values 1, writing $Z=XU^8$. I imposed
$$
A'=2A^{13}(Z-1)Z(1-2Z),\qquad U'=2A^{12}U(Z-1)P(Z)
$$
through degree 3, using only divisors 1 through 4 to obtain coefficients through degree 4. These are formal variables for the polynomial derivation. There is no need to impose the invariant on the initial point or take an eighth root of $X$. Differentiation of $A^iU^h p(XU^8)$ gives the product rule just checked, and evaluation at zero removes $A,U$. Consequently $4![\tau^4]A^mU^b$ is $p_4(X)$, and $j![\tau^j]A^tU^d g(XU^8)$ gives $g_j(X)$ for $j=1,3$.

Both $P^6-p_4=P^v X^w g^5$ and $g_3=cP^3g_1$ held at all 25 points for each of nine rows. Each difference has degree strictly less than 25. The root bound proves all 18 identities in the polynomial ring. [algebra.log](algebra.log) gives the interpolated coefficient strings of $p_4,g_1,g_3$ in increasing degree order. Reversing $c$ failed at 20–22 points in every row.

**182–184.** On evaluation at $z$ multiply the first equality by $a^{m+48}u^b$. The three terms become $F$, $D^4F$ and $G^5$, since $a^8 P(z)=1$, $m+48-8v=5t$ and $b+8w=5d$. For the second, $a^{t+36}P(z)^3=a^{t+12}$, so multiplication by $a^{t+36}u^d$ gives $D^3G=cDG$. Finally $V=(a^ju^\ell)^{-1}$ exists, and the table shows exactly $B=FV^{25}$, even for row 9 with both shifts equal to 2. Section 2 therefore applies to the full series for each row. No empirical cutoff enters the implication.

### Submitted verifier behavior

- [check.py](../check.py) lines 16–50 and 53–81 differentiate each bivariate monomial with the two factors in (7). In characteristic 5 the coefficient stays fixed in the fifth power. Replacing $a^8u^{16}$ by $1-a^8+a^8u^8$ subtracts an invariant multiple. The maximum exponent pair decreases lexicographically. A reduction to zero certifies the identity.
- [paper_check.py](../paper_check.py) lines 13–51 and 54–86 use integer convolution and check all coefficients, including any beyond the declared bounds. Both checkers enforce the ordered lists, shifts, signs and offsets. The Markdown itself is checked separately in this audit.
- [mutate.py](../mutate.py) lines 18–45 reproduced 29 rejections per checker. They are a constant, a sign and a shift change in each row, omission of the last row and replacement of the last row by a duplicate of the first. The reason is checked for each of the 27 mathematical changes. [search.py](../search.py) reproduced the CSV byte for byte. Its heuristic has no proof role. See [clean.log](clean.log).

## 4. Lean scope and trust checks

I read all eight modules. I rebuilt them in an initially empty temporary tree inside this audit, using copies of the source, `run` and `check.sh`. The clean build imported the pinned prebuilt dependencies. I then used Lean's `leanchecker` to replay each local module against its imports, including my added [Bind.lean](Bind.lean). This replay uses the installed Lean kernel and trusts its imported library dependencies. [clean.log](clean.log) records Lean 4.33.1, the two axiom reports, the failed row-1 control and the successful replays.

| Source | What is proved and what I checked |
|---|---|
| [Base.lean](../lean/Base.lean) 11–92 | The coefficient field is `ZMod 5`. `fifth` uses the prime-field Frobenius and series expansion. `coeffD` proves the multiplier also at zero. The product and expansion rules, the fixed-series lemma and the order comparison in `unique` match the proof. |
| [Calculus.lean](../lean/Calculus.lean) 9–98 | `Pair` contains hypotheses. `Pair.law` derives the invariant and derivative rules from them. In particular `logDer` checks the linear terms and supplies all order hypotheses. |
| [Theta.lean](../lean/Theta.lean) 7–161 | The coefficient boxes contain every lattice point of the prescribed norm. `rotate` proves the bijection, `binary` proves both identities and `apair` discharges the hypotheses for actual series. `OC.U` denotes the quotient $u$. |
| [Gauss.lean](../lean/Gauss.lean) 8–106 and [Product.lean](../lean/Product.lean) 7–85 | These prove the finite identity and its coefficientwise consequence $A\,E(f)=f^2$ over $\mathbb F_5$. They justify cancellation, boundary terms, agreement of products, and the cutoff $2n$. This prime-field identity suffices. |
| [Extract.lean](../lean/Extract.lean) 7–52 | `Pass` is exactly the existence of a witness in (3). The nine witnesses agree with the table. The macro differentiates, then uses `grind only` with the invariant. The source proves (3) directly, bypassing (8) and the CSV. |
| [Series.lean](../lean/Series.lean) 8–47 | `euler` uses factors 1 through $n$ for coefficient $n$ over $\mathbb Z$. `expand` gives $f_2,f_4$. All exponents in `num` and `den` are nonnegative before any cancellation. `denconst` validates `invOfUnit` with unit 1. Reduction is coefficientwise and `cancelB` proves $\mathrm{red}(B)(AU)^{rk}=U^{sk}$. |
| [Series.lean](../lean/Series.lean) 49–91 | `Pass.shift` and `test` establish the power shift. `conclusion` explicitly requires $c$ to act as a constant. It reads the equality at $5i$, so just the outer $D$ of $D^4$ already contributes zero. `fifth` then identifies the coefficient and integer divisibility follows. There is no need for a standalone definition of $U_5$. |
| [Main.lean](../lean/Main.lean) 5–46 | Literal finite sets, case splits and arithmetic equalities realize all nine memberships. The final calls use $t=2,4$ and $3,1$ respectively and constant $c=\pm1$. Both results have natural $n$ including zero and integer congruence modulo 5. |

**Check for vacuity or a wrong target.** In [Bind.lean](Bind.lean) lines 11–58 I defined $F_d$ afresh, using the coefficient of $\prod_{j=1}^{\lfloor n/d\rfloor}(1-X^{dj})$ for each $n$. I proved the identification for $d=1,2,4$ and justified reversible cancellation. Lines 61–149 state nine explicit simplified forms of (1.2), generated by [make_bind.py](make_bind.py). Each is proved equivalent, for arbitrary integer series $y$, to $y=\mathrm{OC.B}\ r\ s\ k$. Each is also proved to imply both required divisibilities for every natural $n$ by instantiating the submitted theorems at that literal triple. For example the last equation is $yF_1^{18}F_2^{45}=F_4^{27}$. This checks nonempty coverage, negative exponents and specificity of the result independently of a visual match.

Both `OC.conjecture71` and `OC.reflected`, and all nine of my checks, reported exactly `[propext, Classical.choice, Quot.sound]`. I found no `sorry`, admitted theorem, custom axiom or native decision oracle. Changing the first witness from $4+2u^8$ to $3+2u^8$ failed at the intended polynomial proof. The integer series is formalized. The interpretation by decorated tuples is the human argument in [proof.md](../proof.md) lines 18–26, checked in Section 2.

## 5. Independent enumeration and coefficient tests

**Zero failures in 193,273,528 distinct tuple–degree checks.** The largest run computed every coefficient modulo 5 in degrees 0 through 268,435,455 for each of nine series. All counts below include progression parameter $n=0$. I distinguish that parameter from the partition weight $N=25n+o$.

| Offset $o$ | Triples | Largest $n$ | Last $N$ | Tests per triple | Failures |
|---:|---:|---:|---:|---:|---:|
| 10 | 5 | 10,737,417 | 268,435,435 | 10,737,418 | 0 |
| 15 | 5 | 10,737,417 | 268,435,440 | 10,737,418 | 0 |
| 20 | 4 | 10,737,417 | 268,435,445 | 10,737,418 | 0 |
| 5 | 4 | 10,737,418 | 268,435,455 | 10,737,419 | 0 |

The two middle columns below are **integer counts** at the first terms. The last column counts **nonzero residues** in the five indicated classes, in order, across the largest run. This provides controls against testing a zero series or selecting the wrong class.

| $(r,s,k)$ | Conjectured $o$ and $\bar b^k_{r,s}(o)$ | Extra $o$ and $\bar b^k_{r,s}(o)$ | Nonzero counts at offsets $(0,5,10,15,20)$ |
|---|---|---|---|
| (5,2,2) | 10 → 1,335,240 | 15 → 149,363,200 | (1128880, 2086633, 0, 0, 2086581) |
| (4,4,5) | 10 → 19,922,193,200 | 15 → 54,007,656,632,000 | (6530557, 8588951, 0, 0, 8589128) |
| (1,2,2) | 10 → 75,240 | 15 → 2,213,120 | (1128880, 2086633, 0, 0, 2086581) |
| (3,1,6) | 10 → 25,932,600 | 15 → 9,238,934,720 | (1491299, 2790559, 0, 0, 2790540) |
| (4,1,5) | 10 → 19,328,120 | 15 → 6,924,013,680 | (7739977, 8590841, 0, 0, 8589485) |
| (5,3,2) | 20 → 89,306,006,360 | 5 → 11,960 | (1491268, 0, 2790514, 2790526, 0) |
| (4,5,5) | 20 → 854,484,226,646,759,400 | 5 → 3,565,560 | (5454124, 0, 8587796, 8588087, 0) |
| (1,3,2) | 20 → 1,102,589,560 | 5 → 4,600 | (1491268, 0, 2790514, 2790526, 0) |
| (4,1,9) | 20 → 876,956,563,022,760 | 5 → 139,320 | (5454124, 0, 8587796, 8588087, 0) |

### How the numbers were obtained

1. **Combinatorial count.** [counts.py](counts.py) constructs the actual decorated objects through weight 4 using canonical lists of (size, component, color, first-copy mark). Repeating a triple permits no further mark. Independently, through weight 50, it enumerates ordinary component partitions, enumerates color multisets on each equal-size block, and counts $2^h$ possible markings if $h$ colors occur. It sums over ordered component weights, allowing zero weights. These methods agree at all 45 shared tuple–weight pairs. The grouped count agreed with the integer product at all 459 pairs through 50. See [small.csv](small.csv).

2. **Integer generating function.** In the same script, the separate `arithmetic` routine takes $(e_1,e_2,e_4)=(-2sk,(3s-2r)k,(r-s)k)$ directly from (1.2). Logarithmic differentiation over the integers and multiplication by $B$ give
   $$
   b_0=1,\qquad N b_N=-\sum_{j=1}^N b_{N-j}\sum_{d\in\{1,2,4\}}e_d
                  \sum_{\substack{v\mid j\\d\mid v}}v.
   $$
   The division by $N$ was exact at every step through 5,000, including multiples of 5. This yielded 45,009 integer coefficients and 200 tests per progression, 3,600 total. [counts.log](counts.log) contains sample values and checksums. [prefix.txt](prefix.txt) retains all residues in degree order, one line per tuple.

3. **Large modular calculation.** [large.cpp](large.cpp) computes $f_1$ by [Euler's pentagonal number theorem, DLMF 27.14.4–5](https://dlmf.nist.gov/27.14#E4), doubles the precision of its reciprocal by $p\gets p(2-f_1p)$, and verifies $pf_1=1$ at full precision. With $O=p^2f_2$ it constructs $T=O(q^2)$ and $H=O f_2^2 p(q^4)$, verifies $HT=O$, and multiplies out $H^{sk}T^{rk}$. Powers are ordinary products, even for multiples of five. The program uses neither the theta formulas nor $U_5$, witness data or the conjectured vanishing to compute the coefficients. Both coefficient programs use their own literal lists.

   The convolution uses exact number-theoretic transforms modulo $p_*=2013265921=15\cdot2^{27}+1$. Primality and root orders are checked in the program. Blocks of length $L$ use zero padding to $2L$. Inputs are balanced in $[-2,2]$. A batch of $b$ block products contributes at most $4Lb$ in absolute value to an integer coefficient. The bound $b\le\lfloor(p_*-1)/(8L)\rfloor$ ensures a unique signed lift before reduction modulo 5, including the last diagonal at $L=2^{24}$. Each multiplication also checks selected coefficients by direct convolution. The final series agreed with all 45,009 residues of the exact calculation.

   The [first run](large.log) used $2^{27}$ coefficients per series and block length $2^{23}$. I added batch splitting to handle the larger bound and recorded the histograms of the overlapping half in the [extended run](extended.log), with $2^{28}$ coefficients and block length $2^{24}$. [summarize.py](summarize.py) checked the nine overlap histograms, progression lengths, last indices, nonzero counts and totals. [summary.log](summary.log) is the compact output. I counted the overlap only once. The extended run peaked at 7,212,448 KiB RSS. Doubling the precision again would exceed the RAM budget for this in-memory algorithm.

4. **Proof diagnostics.** [trace.py](trace.py) independently forms the two theta series and a finite Euler product, using integer multiplication with 32-bit coefficient slots for convolutions modulo 5. The no-carry bound is $16\cdot5001<2^{32}$. It checks the finite recurrences through degree 64 for cutoffs 0–128, the signed product, duplication and (4)–(7) through degree 5,000, and the connection to the independently computed $B$ for all rows. Both raw and shifted extractions match through output degree 1,000. See [trace.log](trace.log).

## 6. Reproduction

The commands below run sequentially from the project root. They confine outputs and temporary files to `audit-astra/`. The local Lean setup is the one in [lean/run](../lean/run). [replay.sh](replay.sh) requires the installed Lean 4.33.1 toolchain in the standard elan location and the prebuilt packages under `FC`. It copies the submitted scripts and sources before invoking them, including the mutator, and discards only the new temporary tree. [inputs.sha256](inputs.sha256) identifies the reviewed source files. The 21 files in the supplied ZIP also matched their directory counterparts byte for byte.

```sh
cd audit-astra
export TMPDIR="$PWD" PYTHONDONTWRITEBYTECODE=1
set -eo pipefail
ulimit -c 0
taskset -c 0 python3 -IB counts.py > counts.log
taskset -c 0 python3 -IB algebra.py > algebra.log
taskset -c 0 python3 -B trace.py > trace.log
taskset -c 0,1 /usr/bin/time -v ./replay.sh > clean.log 2>&1
taskset -c 0 g++ -O3 -march=native -fopenmp -std=c++17 large.cpp -o large
export OMP_NUM_THREADS=4
ulimit -v 8650000
taskset -c 0-3 /usr/bin/time -v ./large 27 23 > large.log 2>&1
taskset -c 0-3 /usr/bin/time -v ./large 28 24 > extended.log 2>&1
taskset -c 0 python3 -IB summarize.py > summary.log
taskset -c 0 python3 -B review.py
```

A quick run of `./large 18 14` after `counts.py` exercises the same product and progression checks at smaller precision. The larger logs include timing data. The current program also prints a half-range histogram on the smaller run. This does not affect the comparison.
