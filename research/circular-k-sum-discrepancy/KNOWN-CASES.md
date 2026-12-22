# What earlier theorems already give

This file has the short derivations behind the credits in the [README](README.md). The notation is that of [PROOF.md](PROOF.md): $`D(n,k)`$ is the optimum, $`B`$ the rounded bound of Theorem 11 of Anstee, Ferguson and Griggs (2002), and $`\gcd(n,k)=1`$, $`2\le k<n/2`$. The text was written after the first referee's report. A second AI referee checked it and asked for the additions on $`n=2k+1`$, on multiples of $`k`$ for $`n=k^2+1`$ and on one-sided values.

## 1. Deductions inside the 2002 paper

* **Even k, n ≡ ±1 (mod k).** Corollary 12: $`D=k/2`$.
* **k = 2** is Theorem 3, and **k = 3** (with $`n`$ prime to 3) is Theorems 4 and 11 with parity: $`3/2`$ for even $`n`$ and 2 for odd $`n`$.
* **Odd multiples k of 3, even n ≡ ±1 (mod k).** Here $`n`$ is prime to 3, so $`D(n,3)=3/2`$. Proposition 5, $`\operatorname{disc}(n,pq)\le p\operatorname{disc}(n,q)`$, gives $`D(n,k)\le(k/3)(3/2)=k/2`$, and Theorem 11 gives $`D\ge k/2`$. For example, this covers length 9 with even $`n\equiv\pm1\pmod9`$.
* **n = 2k + 1 with odd k.** The complementary length $`k+1`$ is even, so Corollary 6, $`\operatorname{disc}(n,k)\le k/2`$ for even $`k`$, gives $`D(n,k)=D(n,k+1)\le(k+1)/2`$. Theorem 11 gives $`D\ge k/2`$, and $`D`$ is an integer. So $`D=(k+1)/2`$.

## 2. The results of Yang and Zhang on the range

Yaoran Yang and Yutong Zhang, [Mathematics 14 (2026), 1252](https://doi.org/10.3390/math14081252), minimise the *range*, the largest sum minus the smallest. Theorem 1 gives $`2\lceil k/2\rceil`$ for $`n=2k+1`$, and Theorem 2 gives $`k`$ for $`n=k^2+1`$. **This settles our two-sided problem in both cases** (the first is already settled by Section 1):

Let $`n=qk+1`$ and let $`\mu_k=k(n+1)/2`$ be the mean sum. Cut the circle after the number 1. The other $`n-1`$ entries form $`q`$ blocks of length $`k`$ with total $`n(n+1)/2-1=(n-1)(n+2)/2`$, so their average is

```math
\frac{(n-1)(n+2)}{2q}=\frac{k(n+2)}2=\mu_k+\frac k2 .
```

So the largest sum is at least $`\mu_k+k/2`$ in every arrangement. Cutting after the number $`n`$ shows in the same way that the smallest is at most $`\mu_k-k/2`$.

* If the range is $`k`$, both are equalities, and the discrepancy is exactly $`k/2`$. This covers $`n=k^2+1`$, and $`n=2k+1`$ with even $`k`$.
* If $`n=2k+1`$ and $`k`$ is odd, the sums and $`\mu_k`$ are integers and $`k/2`$ is not. So both distances are at least $`(k+1)/2`$. The range $`k+1`$ of Yang and Zhang forces equality, and the discrepancy is $`(k+1)/2`$.

In general the range alone does not say where the sums lie relative to the mean. **For n ≡ 1 (mod k) it does when the range equals its lower bound,** which is $`k`$, or $`k+1`$ if $`n`$ and $`k`$ are both odd. This is the argument above. An earlier version of our notes overlooked this.

Proposition 5 carries the second case a little further. If $`k`$ is odd, $`n=k^2+1`$ and $`p`$ divides $`k`$ with $`pk<n/2`$, then $`D(n,pk)\le p\cdot k/2`$, and $`n\equiv1\pmod{pk}`$, so Theorem 11 gives equality. An example is $`D(626,125)=125/2`$.

## 3. One-sided bounds

The *one-sided* problem asks only that no sum is far **above** the mean. Its optimum is

```math
\operatorname{msum}(n,k)=\min_\pi\max_i\Bigl(\text{the i-th sum}-\frac{k(n+1)}2\Bigr)\ \le\ D(n,k).
```

Replacing each entry $`v`$ by $`n+1-v`$ and passing to the complementary blocks gives $`\operatorname{msum}(n,k)=\operatorname{msum}(n,n-k)`$ (Higashitani and Kurimoto, Proposition 2.1).

**Residues ±1.** Akihiro Higashitani and Kazuki Kurimoto, [arXiv:1801.00416](https://arxiv.org/abs/1801.00416), Theorem 1.1, determine $`\operatorname{msum}`$ for $`n\equiv\pm1\pmod k`$. The value is $`k/2`$, or $`(k+1)/2`$ if $`k`$ and $`n`$ are both odd, the same number as our $`D`$. Their lower bound carries over to $`D`$, but Theorem 11 gives it already. Their arrangements do not carry over: in the 243 cases evaluated in the prior-work audit, the smallest sum is too far below the mean.

**The repository clockface-ksums.** Victor Nidal Bassem Nagib, [*clockface-ksums*](https://github.com/victornagib2/clockface-ksums) (public repository, 30 October 2026), states for the one-sided problem

* $`\operatorname{msum}(n,k)\ge2`$ for odd $`k`$ and odd $`n>(k+3)\gcd(n,k)`$,
* $`\operatorname{msum}(n,k)\ge3/2`$ for odd $`k`$ and even $`n\ne2k`$,
* exact values for $`n=mk`$.

We cite these statements as the prior-work audit reports them. We have not checked their proofs. **Do they imply any of our results?**

1. **Lower bounds: yes in part, but nothing that Theorem 11 does not give.** Since $`D\ge\operatorname{msum}`$, they give $`D\ge2`$ for odd $`n`$ and $`D\ge3/2`$ for even $`n`$, for every coprime pair with $`3\le k<n/2`$. (For odd $`n`$ and even $`k\ge4`$ use the length $`n-k`$, which is odd and satisfies $`n>(n-k)+3`$.) On the other hand $`B\ge2`$, respectively $`B\ge3/2`$, for all these pairs: the least inverse $`b`$ is at most $`k/2`$, and equality with $`\gcd(b,k)=1`$ forces $`k=2`$. So $`k/(2b)>1`$, and rounding gives the claim. Hence these bounds are never above $`B`$. They equal $`B`$ exactly where $`B=2`$ or $`B=3/2`$, and there they are a second source for the lower bound.
2. **Exact values: not without an arrangement.** Where $`B=2`$ or $`3/2`$, the one-sided bound together with an arrangement of that discrepancy gives the exact value of $`D`$, just as Theorem 11 does. The arrangements for whole families are what we add. Conversely, our arrangements give one-sided values, and for this Theorem 11 is enough. By Section 2 of PROOF.md some run of $`t`$ deviations adds up to $`(n-1)/2`$, so some sum is at least $`B`$ **above** the mean. Hence $`\operatorname{msum}(n,k)\ge B`$ for every coprime pair, and $`\operatorname{msum}(n,k)=B`$ wherever $`D=B`$. For example $`\operatorname{msum}(n,8)=2`$ for $`n\equiv\pm3\pmod8`$, $`n>16`$. We have not searched for earlier sources of these one-sided values.
3. **The three minima 5/2 at (30,11), (34,13), (36,11): no.** The bound gives $`3/2`$ there. **And no one-sided bound can give more,** because at each of these pairs there is an arrangement in which no sum is more than $`3/2`$ above the mean. They are listed in [one_sided.py](one_sided.py) and checked by direct addition. In the first of them,

   ```math
   21,4,26,17,3,28,11,12,24,8,18,20,1,30,15,5,27,10,13,23,6,22,19,2,29,14,7,25,9,16,
   ```

   the lowest sum of eleven is $`7/2`$ below the mean. So the value $`5/2`$ is a genuinely two-sided fact: one can stay within $`3/2`$ above, but not above and below at once.
4. **The exact values for n = mk** concern pairs with a common factor $`k`$. All our pairs are coprime, so neither side implies the other.

## 4. The base table for t ≤ 16

Section 5 of PROOF.md has one arrangement for each of 316 pairs. At least 155 of these values were known. The program [known.py](known.py) assigns each pair to the first source that covers it ([known.out](known.out)):

| Source | Pairs |
|---|---:|
| Anstee, Ferguson and Griggs, Theorem 3 (k = 2) | 15 |
| the same, Theorems 4 and 11 (k = 3) | 29 |
| the same, Corollary 12 (even k, n ≡ ±1) | 43 |
| Stefanović (2010), tables on pp. 31–39 | 39 |
| Bogdanović, Maksimović, Simić and Milošević (2017), Table 3 | 29 |
| not found | 161 |

The entries of the thesis are counted from the search ranges it states, not one by one. The deductions of Sections 1 and 2 add no further pair. The certificates are a uniform verification of the table, not 316 new values.
