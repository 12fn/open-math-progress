# Detector placements and majorization: proof

This page proves the statements of the [README](README.md). Sections 3 to 6 settle the conjecture. Section 7 treats perfect detection, which is a known problem in other words. Section 8 gives the examples with one parameter fixed. The case of as many sites as detectors under perfect detection is on [its own page](equal-sites.md). A later page, [discounts-and-large-numbers.md](discounts-and-large-numbers.md), extends section 7 to discounts and to any number of sites, and section 8 to all very large $`M`$.

## 1. Setting

$`M`$ identical detectors go on $`N\ge M`$ sites. The source $`X`$ is uniform on the sites. A detector fires with probability $`d=P_D`$ if it stands at the source's site and with probability $`f=P_F`$ otherwise, independently given $`X`$. A placement is a partition $`v=(v_1\ge\dots\ge v_n)`$ of $`M`$. The other $`N-n`$ sites are empty. $`P_e(v)`$ is the least error probability in locating $`X`$. For partitions, $`a\succeq b`$ (*a majorizes b*) means that every partial sum of $`a`$ is at least that of $`b`$.

**Conjecture 5.1** (Malik, Martins, Swami, [arXiv:1109.5466](https://arxiv.org/abs/1109.5466), p. 18): "For any (M, N), there exists a set of optimal placements O_M ⊆ Λ_M which can be placed on a majorization based placement scale."

So for fixed $`(M,N)`$ the set $`O_M`$ must be totally ordered by $`\succeq`$, and it must contain, for every $`(P_F,P_D)`$, a placement of least $`P_e`$. This reading is the source's. It says: "There can be many sets of optimal placements dependent on what we choose as the optimal placement at points where no placement is strictly optimal." And for $`(6,6)`$ it says: "The conjecture would be false if every set of optimal placements contained both (4, 1, 1) and (3, 3) or contained both (3, 1, 1, 1) and (2, 2, 2)." These are pairs that are not comparable.

We take $`0\le f<d\le1`$. If $`d<f`$, relabel the outcomes: this replaces $`(f,d)`$ by $`(1-f,1-d)`$, which is in the range. If $`d=f`$, all placements tie.

**Theorem.** Conjecture 5.1 is true for every $`M\le8`$ and every $`N\ge M`$. It is false for every $`M\ge9`$ and every $`N\ge M`$.

Section 7 adds an order that holds for every $`M`$: with $`P_D=1`$ fixed, the optimal placements are totally ordered. Section 8 shows that this fails at some fixed $`P_D<1`$ ($`M=13`$) and at some fixed $`P_F`$ ($`M=16`$).

**Notation.** Let $`p_i(y)`$ be the probability of the readings $`y`$ when $`X=i`$. Let $`p_0(y)=f^A(1-f)^{M-A}`$, where $`A`$ is the number of alarms. This is the probability when the source is at an empty site. The best rule picks a largest $`p_i`$, so

```math
V(v):=N(1-P_e(v))=\sum_y\max_i p_i(y).
```

Maximising $`V`$ is minimising $`P_e`$. The maximum is over the occupied sites, and over $`p_0`$ too if there is an empty site. The only placement without an empty site is the uniform one $`1^M`$ when $`N=M`$. Hence:

**(1.1)** For non-uniform $`v`$, $`V(v)`$ does not depend on $`N`$. For $`v=1^M`$, $`V`$ is the same for all $`N>M`$, and for $`N=M`$ it is no larger than that.

The source proves the independence of $`N`$ for $`N>M`$ (its Theorem 4.2), and that $`1^M`$ is never strictly optimal when $`N=M`$ (its Theorem 4.1).

**(1.2)** Any decision rule, optimal or not, gives a lower bound for $`V(v)`$.

## 2. The cell structure

Let $`0<f<d<1`$ and

```math
t(f,d)=\frac{\log\frac{1-f}{1-d}}{\log\frac df}>0 .
```

A site with $`a`$ alarms and $`b`$ silent detectors has $`\log(p_i/p_0)=(a-tb)\log(d/f)`$, and an empty site has $`(a,b)=(0,0)`$. Two sites with $`(a,b)`$ and $`(a',b')`$ change order only at $`t=(a-a')/(b-b')`$ with $`a-a'`$ and $`b-b'`$ of the same sign. Also $`\lvert a-a'\rvert+\lvert b-b'\rvert\le M`$, because two different sites hold at most $`M`$ detectors together. So let $`\tau_1<\dots<\tau_r`$ be the fractions $`a/b`$ with $`a,b\ge1`$ and $`a+b\le M`$. On each closed cell $`\tau_s\le t\le\tau_{s+1}`$ (with $`\tau_0=0`$ and $`\tau_{r+1}=\infty`$) one fixed order of the numbers $`a-tb`$ is valid, and $`V(v)`$ equals one polynomial $`V_s(v)`$ in $`(f,d)`$ with integer coefficients.

**$`t`$ is nondecreasing in $`f`$ and in $`d`$.** Indeed

```math
t=\int_f^d\frac{du}{1-u}\Big/\int_f^d\frac{du}{u}
```

is the average of the increasing function $`u/(1-u)`$ over $`[f,d]`$ with weight $`1/u`$, and such an average increases when either end point increases. Its limits are $`f/(1-f)`$ as $`d\to f`$, $`0`$ as $`f\to0`$ with $`d<1`$ fixed, and $`\infty`$ as $`d\to1`$ with $`f>0`$ fixed. For $`0<f<d<1`$, $`t>a/b`$ exactly when $`f^a(1-f)^b>d^a(1-d)^b`$.

## 3. At most eight detectors

For $`M\le5`$ all partitions of $`M`$ are totally ordered by $`\succeq`$, so there is nothing to prove. (The source also states a stronger monotonicity property for $`M\le5`$, its Proposition 5.1, and writes out the case $`M=N=4`$.) For $`6\le M\le8`$ let $`C_M`$ be

| $`M`$ | $`C_M`$ (with $`1^M`$ added at the end) |
|---|---|
| 6 | 6, 51, 42, 321, 2211, 21111 |
| 7 | 7, 61, 52, 43, 421, 331, 322, 3211, 2221, 22111, 211111 |
| 8 | 8, 71, 62, 53, 431, 422, 332, 3221, 32111, 22211, 221111, 2111111 |

The row for $`M=6`$ is the set the source lists on p. 18 for $`(M,N)=(6,6)`$, without a written proof. Each row, followed by $`1^M`$, is totally ordered.

**Proposition 3.1 (certified computation).** For $`0\le f\le d\le1`$, every partition $`w\notin C_M\cup\{1^M\}`$ satisfies $`V(w)\le\max_{c\in C_M}V(c)`$.

Given this, $`C_M\cup\{1^M\}`$ contains an optimal placement at every $`(f,d)`$, for every $`N\ge M`$ by (1.1). That proves the first half of the theorem.

*What the certificate contains and why it suffices.* Three charts cover the closed triangle $`0\le f\le d\le1`$:

* **A:** $`f=sd`$, coordinates $`(s,d)\in[0,1]\times[0,5/8]`$. It covers $`d\le5/8`$.
* **B:** $`1-f=h`$, $`1-d=rh`$, coordinates $`(r,h)\in[0,1]\times[0,5/8]`$. It covers $`f\ge3/8`$.
* **C:** coordinates $`(f,1-d)\in[0,3/8]^2`$. It covers $`f\le3/8`$, $`d\ge5/8`$.

Each chart rectangle is bisected repeatedly, in alternating directions. A certificate line (box, cell $`s`$, $`w`$, $`c`$) asserts $`V_s(c)-V_s(w)\ge0`$ on the whole box. As a polynomial in the chart coordinates $`(x,y)`$, this difference is divisible by $`1-x`$ in charts A and B, because at $`f=d`$ every rule gives the value 1. The checker also divides by $`y`$ or $`y^2`$ when that is exact. The divisors are nonnegative on the box. The checker verifies, in exact integers, that all coefficients of the quotient in the tensor Bernstein basis of the box are nonnegative. Bernstein polynomials are nonnegative on the box, so the inequality holds for all real points of it.

For each box the checker bounds $`t`$ from below and above by its values at the two extreme corners. (In each chart, one corner has both $`f`$ and $`d`$ smallest and another has both largest; use section 2.) It does so by exact comparison of integers. It then requires a line, on the box or on a box containing it, for every cell that can meet the box and every $`w`$. So at each point of the open triangle, with cell $`s`$ containing $`t(f,d)`$, $`V(w)=V_s(w)\le V_s(c)=V(c)`$ for some $`c\in C_M`$. $`V`$ is continuous on the closed triangle, so the inequality $`V(w)\le\max_cV(c)`$ extends to its boundary. ∎

The checker [check_small_M.py](checks/check_small_M.py) accepts the certificates for $`M=5,\dots,8`$ (78, 207, 197 and 797 lines). $`M=5`$ is a test case, with $`(3,1,1)`$ left out of the chain.

**Proposition 3.2 (the chain is forced).** For $`M=6,7,8`$ every member of $`C_M`$ is the only optimal placement at some rational point $`(f,d)`$, for every $`N\ge M`$. For $`N>M`$ the same is true of $`1^M`$. So every set $`O_M`$ as in the conjecture contains $`C_M`$ (and $`1^M`$ if $`N>M`$), and $`C_M\cup\{1^M\}`$ is the least such set for $`N>M`$.

*Proof.* The points are in [forced.json](checks/certificates/forced.json). [check_forced.py](checks/check_forced.py) compares $`V`$ over all partitions there in exact fractions, for $`N>M`$. For a non-uniform placement the lead can only grow when $`N=M`$, by (1.1). Several of the points have $`d=1`$; there $`V`$ is given by the same formula. ∎

## 4. A criterion for failure

**Lemma 4.1.** Let $`a,b`$ be partitions of $`M`$ with $`a_1>b_1`$ and $`a`$ having more parts than $`b`$. Then $`a`$ and $`b`$ are not comparable.

*Proof.* $`a_1>b_1`$ excludes $`b\succeq a`$. If $`b`$ has $`n`$ parts, the $`n`$-th partial sum of $`b`$ is $`M`$ and that of $`a`$ is less than $`M`$, which excludes $`a\succeq b`$. ∎

So the conjecture fails for $`(M,N)`$ if there are two parameter points $`P,Q`$ such that every optimal placement $`a`$ at $`P`$ and every optimal placement $`b`$ at $`Q`$ satisfy "$`a_1>b_1`$, and $`a`$ has more parts than $`b`$": a set $`O_M`$ would need one of each.

For $`9\le M\le14`$ the file [failures.json](checks/certificates/failures.json) lists two rational points with *unique* optimal placements that are not comparable. For $`M=9`$:

| $`(P_F,P_D)`$ | unique optimum | lead in $`V`$ |
|---|---|---|
| (5/24, 1/3) | (3,2,1,1,1,1) | 144476443/36691771392 |
| (1/3, 23/24) | (2,2,2,2,1) | 5915/373248 |

[check_all_M.py](checks/check_all_M.py) computes $`V`$ for all partitions in exact fractions, for $`N>M`$ and for $`N=M`$. This settles $`9\le M\le14`$. The rest of the proof treats all $`M\ge13`$.

## 5. First point: P_F = 1/M and P_D slightly larger

Let $`f`$ be fixed and $`d=f+\varepsilon`$. For a site with $`v`$ detectors, $`a`$ of which fire,

```math
\frac{p_i}{p_0}=1+\varepsilon\,\frac{a-vf}{f(1-f)}+O(\varepsilon^2).
```

Hence for $`v`$ with an empty site

```math
V(v)=1+\frac{\varepsilon\,\Phi(v)}{f(1-f)}+O(\varepsilon^2),\qquad \Phi(v)=\mathbb E\max\bigl(0,\max_j(X_j-v_jf)\bigr),
```

with independent $`X_j\sim\mathrm{Bin}(v_j,f)`$. For the uniform placement with $`N=M`$ the inner 0 is missing, so its coefficient is at most $`\Phi(1^M)`$. There are finitely many partitions. So for all small $`\varepsilon>0`$ every optimal placement maximises $`\Phi`$, provided $`1^M`$ does not maximise $`\Phi`$. (This is needed only for $`N=M`$, and Lemma B below shows it.)

From now on in this section **$`f=1/M`$ and $`M\ge13`$**.

**Lemma A.** Let $`v`$ maximise $`\Phi`$, $`v\ne1^M`$. Let $`s\ge2`$ be its smallest part larger than 1, and $`m`$ its number of ones. Then

```math
\Bigl(1-\frac1M\Bigr)^{M-2}\Bigl(1+\frac{M-m-2}{M-1}\Bigr)\le\frac12 .\qquad\text{(5.1)}
```

*Proof.* Single out one part $`s`$, with $`X\sim\mathrm{Bin}(s,f)`$, and let $`Z\ge0`$ be the maximum of 0 and the values of all other sites. Compare $`v`$ with $`v'`$, where this part is replaced by $`s`$ ones. The $`s`$ ones have joint maximum $`1-f`$ if $`X\ge1`$, and $`-f`$ if $`X=0`$. So

```math
\Phi(v')-\Phi(v)=\mathbb E\bigl[\bigl((1-f-Z)^+-(X-sf-Z)^+\bigr)\mathbf 1_{X\ge1}\bigr].
```

* $`X=1`$: the bracket is nonnegative, and equals $`(s-1)f`$ when $`Z\le1-sf`$. (Here $`sf\le1`$.)
* $`X\ge2`$: $`X-sf\ge1>1-f`$, so the bracket is at least $`-(X-1-(s-1)f)`$.

Let $`P^*=\Pr(Z\le1-sf)`$. Since $`\mathbb E[X-1-(s-1)f]=-(1-f)`$, removing the terms $`X=0`$ and $`X=1`$ gives

```math
\mathbb E[X-1-(s-1)f\,;\,X\ge2]=-(1-f)+(1+(s-1)f)(1-f)^s+s(s-1)f^2(1-f)^{s-1}.
```

Hence, dividing by $`(1-f)^{s-1}`$,

```math
\frac{\Phi(v')-\Phi(v)}{(1-f)^{s-1}}\ge(1-f)\bigl[(1-f)^{-(s-1)}-1-(s-1)f\bigr]-s(s-1)f^2(1-P^*).
```

In powers of $`f`$ the first term on the right is $`\binom s2f^2+\sum_{k\ge3}\binom{s+k-3}{k}f^k\ge\frac12s(s-1)f^2`$. So $`\Phi(v')-\Phi(v)\ge s(s-1)f^2(1-f)^{s-1}(P^*-\frac12)`$. As $`v`$ is a maximiser, $`P^*\le\frac12`$.

Now bound $`P^*`$ from below. If none of the ones fires, and in each other part $`u>1`$ at most one detector fires, then $`Z\le\max(0,1-sf)`$, because $`u\ge s`$. With $`\rho=f/(1-f)=1/(M-1)`$ this event has probability

```math
(1-f)^{M-s}\prod_u(1+u\rho)\ge(1-f)^{M-s}\bigl(1+(M-m-s)\rho\bigr).
```

Call the right side $`g(s)`$. For $`j=M-m-s\ge1`$,

```math
\frac{g(s+1)}{g(s)}=\frac{(1+\rho)(1+(j-1)\rho)}{1+j\rho}=\frac{1+j\rho+(j-1)\rho^2}{1+j\rho}\ge1 .
```

So $`g(s)\ge g(2)`$, which is (5.1). ∎

Since $`(1-1/M)^{M-1}>1/e`$, (5.1) gives $`1+(M-m-2)/(M-1)<(e/2)(M-1)/M`$, that is $`m>(2-e/2)M+e-3-e/(2M)`$. For $`M\ge60`$ this implies

```math
m>0.64\,M-0.3 .\qquad\text{(5.2)}
```

Write $`m_1(M)`$ for the least $`m`$ satisfying (5.1).

**Lemma B.** For $`M\ge13`$ every maximiser of $`\Phi`$ has a part $`\ge3`$. In particular it is not $`1^M`$.

*Proof.* Suppose $`v=(2^k,1^m)`$ is a maximiser. If $`k\ge1`$, Lemma A gives (5.1), so $`m\ge m_1(M)`$. If $`k=0`$ then $`m=M`$.

*$`13\le M\le59`$.* `check_all_M.py` (part 2) computes, in exact fractions, $`\Phi(2^k,1^m)`$ for all $`k`$ with $`m\ge m_1(M)`$, and finds each of them smaller than $`\Phi`$ of some placement with a part 3.

*$`M\ge60`$.* Replace three ones by one part 3. Let $`X\sim\mathrm{Bin}(3,f)`$ count the alarms among these three detectors, and let $`Z`$ be the maximum of 0 and the other sites. $`Z`$ takes the values $`0`$, $`1-2f`$, $`1-f`$, $`2-2f`$. Let $`p_0,p_1`$ be the probabilities of the first two and $`p_2`$ that of the last. Compare $`(X-3f-Z)^+`$ with $`(1-f-Z)^+`$ for $`X\ge1`$:

* $`X=1`$, probability $`3f(1-f)^2`$: the change is $`-2f`$ if $`Z=0`$, $`-f`$ if $`Z=1-2f`$, else 0.
* $`X=2`$, probability $`3f^2(1-f)`$: the change is $`1-2f`$, unless $`Z=2-2f`$, when it is 0.
* $`X=3`$: the change is nonnegative.

So the total change is at least $`3f^2(1-f)\bigl[(1-2f)(1-p_2)-(1-f)(2p_0+p_1)\bigr]`$. Here

* $`p_0=(1-f)^{M-3}\le e^{-1+3/M}\le0.387`$,
* $`p_0+p_1\le(1-f)^{m-3}\le e^{-(m-3)/M}\le e^{-0.64+3.3/M}\le0.558`$ by (5.2),
* $`p_2\le kf^2\le(M-m)/(2M^2)\le0.0032`$.

So the bracket is at least $`(29/30)(0.9968)-0.945>0.96-0.95>0`$. This contradicts maximality. ∎

**Conclusion.** For $`M\ge13`$ and $`N\ge M`$ there is a point $`P=(1/M,1/M+\varepsilon)`$ at which every optimal placement $`a`$ has $`a_1\ge3`$ and at least $`m_1(M)+1`$ parts.

## 6. Second point: P_D = 1

Let $`d=1`$ and $`0<f<1`$. Only sites whose detectors all fire, or empty sites, have $`p_i(y)>0`$, and $`p_i=p_0f^{-v_i}`$ for the former. The best rule picks the largest fully firing site, or an empty site if there is none. So for a placement with an empty site

```math
V(v)=S(v):=\sum_{j=0}^{n}\prod_{i\le j}(1-f^{v_i}).\qquad\text{(6.1)}
```

For $`1^M`$ with $`N=M`$, $`V<S`$. For parts written in *another* order, the same sum is the value of a legitimate decision rule (check the sites in that order), so by (1.2) it is a lower bound for $`S(v)`$.

**Lemma C.** For every $`M\ge13`$ there is $`f`$ such that at $`(f,1)`$ every optimal placement $`b`$, for every $`N\ge M`$, has $`b_1\le2`$ and fewer than $`m_1(M)+1`$ parts.

*Proof for $`13\le M\le399`$.* Take $`f=1/c`$ with $`c=\max(4,\lceil1.3\sqrt M\rceil)`$. `check_all_M.py` (part 3) computes the maximum of $`S`$ over all partitions by the recursion $`S(v_1,\text{rest})=1+(1-f^{v_1})S(\text{rest})`$, in exact integers. It confirms that all placements with $`v_1\ge3`$, and all $`(2^k,1^m)`$ with at least $`m_1(M)+1`$ parts, are strictly below the maximum. The maximum is then attained only by non-uniform placements, so the statement also holds for $`N=M`$.

*Proof for $`M\ge400`$.* Take $`f=1/c`$ with $`c=\lceil3\sqrt M\rceil`$. So $`f\le1/60`$ and $`f^2\le1/(9M)`$. Let $`v`$ be optimal with $`m`$ ones.

(i) *$`mf<1.8`$.* The ones contribute $`Q\sum_{i=1}^m(1-f)^i`$ to $`S(v)`$, where $`Q>0`$ is the product over the larger parts. Replacing them by $`m'=\lfloor m/2\rfloor`$ twos (and a last one if $`m`$ is odd) gives at least $`Q\sum_{i=1}^{m'}(1-f^2)^i`$. Put $`x=mf`$. Then

```math
f\sum_{i\le m}(1-f)^i\le1-(1-f)^m\le1-e^{-x/(1-f)}\le1-e^{-60x/59},
```

```math
f\sum_{i\le m'}(1-f^2)^i\ge fm'\Bigl(1-\frac{f^2(m'+1)}2\Bigr)\ge\frac12\Bigl(x-\frac1{60}\Bigr)\cdot0.972,
```

since $`f^2(m'+1)/2\le1/36+1/(18M)<0.028`$. At $`x=1.8`$ the bounds are 0.840 (rounded up) and 0.866 (rounded down). For $`x\ge1.8`$ the first grows with slope below 0.17 and the second with slope 0.486. So $`x\ge1.8`$ would make $`v`$ not optimal. (The new placement is not uniform. If $`v=1^M`$ and $`N=M`$, then $`V(v)<S(v)`$, and the conclusion is the same.)

(ii) *$`v_1\le2`$.* Suppose $`a=v_1\ge3`$ and $`v=(a,R)`$. Let $`T=S(R)`$ and $`\Pi=\prod_{u\in R}(1-f^u)`$. Compare with $`v'=(a-1,R,1)`$, read in this order:

```math
S(v')-S(v)\ge(1-f^{a-1})(T+\Pi(1-f))-(1-f^a)T\ge(1-f)\bigl[(1-f^2)\Pi-f^2T\bigr].
```

By (i), $`m<1.8c\le5.4\sqrt M+1.8`$. $`T`$ has at most $`1+m+(M-3-m)/2\le(M+m)/2`$ terms, each at most 1, so $`f^2T\le1/18+m/(18M)\le0.0556+0.0153<0.071`$. Also $`(1-f^2)\Pi\ge(1-f)^m(1-f^2)^{M/2+1}\ge e^{-1.8\cdot60/59}\bigl(1-\frac{M/2+1}{9M}\bigr)\ge0.160\cdot0.944>0.15`$. So $`v'`$ is better, a contradiction. ($`v'`$ is not uniform, as $`a-1\ge2`$.)

(iii) So $`v=(2^k,1^m)`$ has $`(M+m)/2\le M/2+2.7\sqrt M+0.9`$ parts. By (5.2), $`m_1(M)+1>0.64M+0.7`$. The difference is more than $`0.14M-2.7\sqrt M-0.2`$, which is 1.8 at $`M=400`$ and increases for $`M\ge400`$. ∎

**End of proof.** Let $`M\ge13`$ and $`N\ge M`$. By section 5 every optimal placement at $`P`$ has a part $`\ge3`$ and at least $`m_1(M)+1`$ parts. By Lemma C every optimal placement at $`(f,1)`$ has parts $`\le2`$ and fewer parts. By Lemma 4.1 no totally ordered set meets both sets of optimal placements. Together with section 4 the conjecture fails for all $`M\ge9`$ and $`N\ge M`$. ∎

**Remark (interior points).** $`V`$ is continuous and there are finitely many partitions, so the optimal placements at $`(f,d)`$ for $`d<1`$ close to 1 are among those at $`(f,1)`$. The failure therefore does not need $`P_D=1`$ exactly.

## 7. Perfect detection: P_D = 1

The conjecture fails for $`M\ge9`$, but the failure uses different values of $`P_D`$. On the edge $`P_D=1`$ the order survives.

**This is a known problem.** With $`P_D=1`$ it is exactly the one posed by R. R. Weber in "A problem of ammunition rationing" (1985), with $`P_F`$ as the miss probability. See [PRIOR_WORK.md](PRIOR_WORK.md). **We do not claim Theorem 7.1 is new.**

**Theorem 7.1.** Let $`N>M\ge1`$, $`P_D=1`$ and $`0<f_1<f_2<1`$. Then every optimal placement at $`P_F=f_2`$ majorizes every optimal placement at $`P_F=f_1`$.

So on this edge the optimal placements are totally ordered, and concentrate as the false alarm rate grows. (At $`f=0`$ only $`1^M`$ is optimal, at $`f=1`$ all placements tie.) The case $`N=M`$ is in [equal-sites.md](equal-sites.md), and every $`N\ge2`$, including $`N<M`$, in Corollary 3 of [discounts-and-large-numbers.md](discounts-and-large-numbers.md).

**7.1 Recursion.** By (6.1) and the remark after it, the best value is the maximum over all *ordered* sequences of positive integers with sum $`M`$ of $`S(v)=\sum_j\prod_{i\le j}(1-f^{v_i})`$. For two neighbours $`x<y`$, the order $`(y,x)`$ gives a strictly larger $`S`$ than $`(x,y)`$. So optimal sequences are nonincreasing, that is, they are the optimal placements. Write $`B_n`$ for the best value with $`n`$ detectors, $`B_0=1`$. Then

```math
B_n=\max_{0\le r<n}\bigl[1+(1-f^{n-r})B_r\bigr],\qquad\text{(7.1)}
```

where $`r`$ is the number of detectors left after the first site. $`B_n`$ is strictly increasing in $`n`$. Let $`A(n,f)`$ be the set of maximising $`r`$.

**7.2 More detectors.** *If $`r\in A(n,f)`$ and $`r'\in A(n+1,f)`$, then $`r'\ge r`$.* Indeed the increase of $`(1-f^{n-r})B_r`$ from $`n`$ to $`n+1`$ is $`(1-f)f^{n-r}B_r`$, which is strictly increasing in $`r`$. If $`r'<r`$, adding the two optimality inequalities would contradict this. By induction the statement holds for any $`n<n'`$ in place of $`n,n+1`$.

This is the property that the amount held back increases with the stock. For the discrete bomber problem it goes back to Samuel (1970), according to Bartroff, Goldstein, Rinott and Samuel-Cahn, [arXiv:1103.0308](https://arxiv.org/abs/1103.0308). It is also Theorem 2 of Krieger and Samuel-Cahn (2013), [doi:10.1239/jap/1371648949](https://doi.org/10.1239/jap/1371648949), on the fighter problem in the offline setting. Our problem is a case of theirs ([translation](discounts-and-large-numbers.md#the-same-problem-in-the-literature)). They state it for one optimal allocation, chosen by a rule.

The first part itself need not increase with $`n`$: at $`f=1/5`$ it is 3 for $`n=22`$ and 2 for $`n=23`$. This is a known effect. Weber (1985) found it for whole missiles (at miss probability 1/2 the first allocation is 3, 4, 3, 4 for a stock of 9 to 12), and Shepp, Simons and Yao (1991), [doi:10.2307/1427626](https://doi.org/10.2307/1427626), for continuous ammunition.

**7.3 Notation.** For real $`k>0`$ let

```math
h(k)=\frac{kf^k}{1-f^k},\qquad \ell(k)=\log\frac{1-f^{k+1}}{1-f^k},\qquad \Delta(k)=h(k)-h(k+1).
```

$`\ell`$ decreases from $`\infty`$ to $`0`$ as $`k`$ runs over $`(0,\infty)`$. So $`\Delta`$ is a function of $`\ell`$: write $`\Delta(k)=\mathcal D(\ell(k))`$. Note that $`f\cdot\frac{d}{df}\log(1-f^k)=-h(k)`$.

**Lemma 7.2.** $`\mathcal D`$ is positive and strictly concave on $`(0,\infty)`$, and tends to 0 at 0. Hence $`\mathcal D(\ell)/(e^\ell-1)`$ is decreasing.

*Proof.* Put $`\lambda=-\log f`$, $`x=\lambda k`$, $`p(x)=1/(e^x-1)`$. Then $`h(k)=x\,p(x)/\lambda`$ and $`\frac{d}{dk}\log(1-f^k)=\lambda p(x)`$. So, with $`a=(xp)'`$,

```math
\frac{d\mathcal D}{d\ell}=\frac{\Delta'(k)}{\ell'(k)}=-\frac1\lambda\cdot\frac{a(x+\lambda)-a(x)}{p(x+\lambda)-p(x)} .
```

Since $`p'=-p(1+p)`$ and $`p''=-(1+2p)p'`$, we get

```math
\frac{a'}{p'}=\frac{2p'+xp''}{p'}=2-x(1+2p)=2-x\coth(x/2),
```

which is strictly decreasing for $`x>0`$. So $`a`$ is a function of $`p`$ whose slope increases strictly with $`p`$ (as $`p`$ decreases in $`x`$), and its chord slope over $`[p(x+\lambda),p(x)]`$ is strictly decreasing in $`x`$. Thus $`d\mathcal D/d\ell`$ is strictly increasing in $`k`$, that is, strictly decreasing in $`\ell`$. $`h`$ decreases strictly, so $`\mathcal D>0`$, and $`\Delta(k)\to0`$ as $`k\to\infty`$. Concavity and the limit 0 at 0 make $`\mathcal D(\ell)/\ell`$ decreasing, and $`\ell/(e^\ell-1)`$ is decreasing. ∎

**7.4 The main inequality.** Fix $`M`$ and consider numbers $`n\le M`$ only. There are finitely many polynomials $`S(v)`$. Call $`f`$ *exceptional* if two different ones (as polynomials, same $`n`$) agree at $`f`$ and are both maximal there. There are finitely many such $`f`$. For a non-exceptional $`f`$ all optimal sequences of $`n`$ have the same polynomial $`S`$, which equals $`B_n`$ near $`f`$. So $`E_n:=-fB_n'(f)/B_n(f)`$ is well defined, and $`S(v)=1+(1-f^c)S(v^*)`$ for an optimal $`v`$ with first part $`c`$ and rest $`v^*`$ gives

```math
E_n=\Bigl(1-\frac1{B_n}\Bigr)\bigl(h(c)+E_{n-c}\bigr)\quad\text{for every optimal first part }c,\qquad E_0=0.\qquad\text{(7.2)}
```

All $`E_n\ge0`$. Let $`\ell_r=\log(B_{r+1}/B_r)>0`$.

**Lemma 7.3.** Let $`f`$ be non-exceptional, $`0\le r<M`$, and let $`b`$ be an optimal first part for $`r+1`$. With $`B_0=1`$ and $`u_n=1-1/B_n`$ (so $`u_0=0`$),

```math
E_r-E_{r+1}\le\mathcal D(\ell_r)-(u_{r+1}-u_r)h(b).\qquad\text{(7.3)}
```

*Proof.* Induction on $`r`$. For $`r=0`$ we have $`b=1`$, $`E_0=0`$, $`E_1=u_1h(1)`$, so the left side is $`-u_1h(1)`$, and $`\mathcal D>0`$. Let $`r\ge1`$, let $`c`$ be an optimal first part for $`r`$, $`u=u_r`$ and $`u'=u_{r+1}`$; so $`0<u<u'`$. By 7.2, $`r+1-b\ge r-c`$, that is $`b\le c+1`$. By (7.2),

```math
E_r-E_{r+1}=u\bigl[h(c)-h(b)+E_{r-c}-E_{r+1-b}\bigr]-(u'-u)\bigl(h(b)+E_{r+1-b}\bigr).
```

The last term is at most $`-(u'-u)h(b)`$. Define $`\ell^*`$ by $`e^{\ell^*}=(1-f^b)B_{r+1-b}/((1-f^c)B_{r-c})`$. By (7.1), $`e^{\ell_r}-1=u(e^{\ell^*}-1)`$, so $`\ell^*>0`$. We show that the square bracket is at most $`\mathcal D(\ell^*)`$. By the last statement of Lemma 7.2 and $`u<1`$ we then have $`u\,\mathcal D(\ell^*)\le\mathcal D(\ell_r)`$, and (7.3) follows.

*Case $`b=c+1`$.* Then $`r+1-b=r-c`$, $`\ell^*=\ell(c)`$, and the bracket is $`h(c)-h(c+1)=\mathcal D(\ell^*)`$.

*Case $`b\le c`$.* Let $`g=c-b\ge0`$ and $`m_j=\ell(j)`$. All indices $`i`$ below satisfy $`i\le r-b\le r-1`$, so by induction

```math
E_{r-c}-E_{r+1-b}\le\sum_{i=r-c}^{r-b}\mathcal D(\ell_i)\quad(g+1\text{ terms}),\qquad h(c)-h(b)=-\sum_{j=b}^{c-1}\mathcal D(m_j)\quad(g\text{ terms}).
```

Also $`\ell^*=\sum\ell_i-\sum m_j`$. The $`m_j`$ decrease in $`j`$. Let $`1\le t\le g`$.

* $`c`$ is optimal for $`r`$, compared with $`c-t`$: $`\ell_{r-c}+\dots+\ell_{r-c+t-1}\le m_{c-t}+\dots+m_{c-1}`$, the sum of the $`t`$ smallest $`m_j`$.
* $`b`$ is optimal for $`r+1`$, compared with $`b+t`$: $`\ell_{r-b-t+1}+\dots+\ell_{r-b}\ge m_b+\dots+m_{b+t-1}`$, the sum of the $`t`$ largest $`m_j`$.

So the $`t`$ smallest $`\ell_i`$ have sum at most that of the $`t`$ smallest $`m_j`$, and the $`t`$ largest $`\ell_i`$ have sum at least that of the $`t`$ largest $`m_j`$. It follows that the family $`(\ell_i)`$ majorizes the family $`(m_j)\cup\{\ell^*\}`$; both have $`g+1`$ terms and the same sum. Indeed, if the $`t`$ largest terms of the second family are all $`m_j`$, use the second statement. If they include $`\ell^*`$, their sum is the total minus the $`g+1-t`$ smallest $`m_j`$, and the first statement applies. As $`\mathcal D`$ is concave, $`\sum\mathcal D(\ell_i)\le\sum\mathcal D(m_j)+\mathcal D(\ell^*)`$. This is the claim. ∎

**7.5 More false alarms.** *Let $`f_1<f_2`$, $`r_1\in A(n,f_1)`$, $`r_2\in A(n,f_2)`$. Then $`r_2\le r_1`$.*

*Proof.* Let $`G_r(f)=\log[(1-f^{n-r})B_r(f)]`$, so $`A(n,f)`$ is the set of maximisers of $`G_r(f)`$ over $`r`$. Let $`f_0`$ be any point of $`(0,1)`$, exceptional or not. Each $`B_i`$ is a polynomial on a short interval to the right of $`f_0`$, so right derivatives exist at $`f_0`$ and are limits of derivatives at non-exceptional points. On such an interval $`b`$ in (7.3) can be taken constant, and $`(u_{r+1}-u_r)h(b)`$ has a positive limit. So, writing $`E_i^+`$ for the limits,

```math
E_i^+-E_{i+1}^+<\mathcal D(\ell_i)\quad\text{at }f_0,\text{ for all }i<M,\qquad\text{(7.4)}
```

and the same holds for limits from the left. Let $`r<r'`$ both lie in $`A(n,f_0)`$ and $`m_i=\ell(n-i-1)`$. Then

```math
G_{r'}-G_r=\sum_{i=r}^{r'-1}(\ell_i-m_i)=0\quad\text{at }f_0 .
```

$`f`$ times the right derivative of $`\ell_i`$ is $`E_i^+-E_{i+1}^+<\mathcal D(\ell_i)`$, and that of $`m_i`$ is $`\Delta(n-i-1)=\mathcal D(m_i)`$. Optimality of $`r`$ against $`r+t`$ gives $`\ell_r+\dots+\ell_{r+t-1}\le m_r+\dots+m_{r+t-1}`$, the sum of the $`t`$ smallest of these $`m_i`$, as $`m_i`$ increases with $`i`$. With equal totals, $`(\ell_i)`$ majorizes $`(m_i)`$, so $`\sum\mathcal D(\ell_i)\le\sum\mathcal D(m_i)`$. Hence $`G_{r'}-G_r`$ has a strictly negative right derivative at $`f_0`$, and in the same way a strictly negative left derivative.

So just to the right of $`f_0`$ only the least element of $`A(n,f_0)`$ can be optimal, and just to the left only the greatest. (Nearby, no $`r`$ outside $`A(n,f_0)`$ is optimal.) Therefore $`\max A(n,f)\le\min A(n,f_0)`$ for $`f`$ slightly larger than $`f_0`$, and $`\min A(n,f)\ge\max A(n,f_0)`$ for $`f`$ slightly smaller. By compactness of $`[f_1,f_2]`$ this local statement gives the global one. ∎

**7.6 End of the proof of Theorem 7.1.** Let $`v`$ be optimal at $`f_1`$ and $`w`$ at $`f_2>f_1`$. Let $`s_j=M-(v_1+\dots+v_j)`$ and $`t_j=M-(w_1+\dots+w_j)`$, with $`s_j=0`$ or $`t_j=0`$ after the last part. We show $`t_j\le s_j`$ by induction. For $`j=0`$ both are $`M`$. Suppose $`t_j\le s_j`$. If $`t_{j+1}=0`$ there is nothing to prove; so let $`t_{j+1}>0`$. Then $`t_j>0`$ and $`s_j>0`$. We have $`s_{j+1}\in A(s_j,f_1)`$ and $`t_{j+1}\in A(t_j,f_2)`$, as the tail of an optimal sequence is optimal. Take any $`r\in A(t_j,f_1)`$. By 7.5, $`t_{j+1}\le r`$. If $`t_j<s_j`$, then $`r\le s_{j+1}`$ by 7.2. If $`t_j=s_j`$, take $`r=s_{j+1}`$. So $`t_{j+1}\le s_{j+1}`$. Thus every partial sum of $`w`$ is at least that of $`v`$, and $`w\succeq v`$. ∎

## 8. One fixed parameter is not enough either

**Proposition 8.1.** There are unique optimal placements that are not comparable and share the same $`P_D`$, or the same $`P_F`$, for all $`N\ge M`$:

| $`M`$ | fixed | other parameter | unique optimum |
|---|---|---|---|
| 13 | $`P_D=19/36`$ | $`P_F=77/240`$ | (4,3,2,2,1,1) |
| 13 | $`P_D=19/36`$ | $`P_F=17/36`$ | (3,3,3,2,2) |
| 16 | $`P_F=13/20`$ | $`P_D=31/40`$ | (6,4,3,2,1) |
| 16 | $`P_F=13/20`$ | $`P_D=1`$ | (5,5,4,2) |

*Proof.* Exact fractions over all partitions, [check_fixed_lines.py](checks/check_fixed_lines.py). Partial sums: 4, 7, 9, 11, 12, 13 against 3, 6, 9, 11, 13, and 6, 10, 13, 15, 16 against 5, 10, 14, 16. ∎

So Theorem 7.1 does not extend to every fixed $`P_D<1`$. For $`P_D=18/25`$ and every $`M\ge50{,}000{,}000`$, see Theorem 4 in [discounts-and-large-numbers.md](discounts-and-large-numbers.md).
