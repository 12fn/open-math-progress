# Proofs: sums of powers under a permutation

## 1. The statement

Let σ be a permutation of {1, …, m} and let $`a_1,\dots,a_m`$ be positive real numbers. Put

```math
T_\sigma(a)=\sum_{i=1}^ma_i^{\,a_{\sigma(i)}} .
```

σ splits {1, …, m} into cycles. Let f be the number of fixed points, and let c be the number of cycles of length at least 2.

**Theorem.** For all positive $`a_1,\dots,a_m`$

```math
T_\sigma(a)\ \ge\ c+f\,e^{-1/e},
```

with strict inequality if c ≥ 1. The constant is best possible: it is the infimum of $`T_\sigma`$. If c = 0, it is attained, exactly when all $`a_i`$ are 1/e. If c ≥ 1, it is not attained.

Here $`e^{-1/e}=0.6922\ldots`$

**Corollary.** The inequality $`T_\sigma(a)>m/2`$ holds for all positive a if and only if

```math
c+f\,e^{-1/e}\ \ge\ \frac m2 .
```

In particular it fails for the cyclic sum $`a_1^{a_2}+a_2^{a_3}+\dots+a_m^{a_1}`$ for every m ≥ 3, since there c = 1 and f = 0.

## 2. Two examples by hand

Both are for the cyclic sum with m = 3, where the conjecture says that the sum is larger than 3/2.

**(1/100, 1/2, 4).** By Bernoulli's inequality $`(1.03)^{100}\ge1+3=4`$, so $`4^{1/100}\le1.03`$. Hence

```math
\Bigl(\frac1{100}\Bigr)^{1/2}+\Bigl(\frac12\Bigr)^4+4^{1/100}\ \le\ 0.1+0.0625+1.03=1.1925\ <\ \frac32 .
```

**(1/10000, 1/2, 10).** Again by Bernoulli's inequality $`(1.0009)^{10000}\ge1+9=10`$, so $`10^{1/10000}\le1.0009`$. Hence

```math
\Bigl(\frac1{10000}\Bigr)^{1/2}+\Bigl(\frac12\Bigr)^{10}+10^{1/10000}\ \le\ 0.01+0.000977+1.0009\ <\ 1.012 .
```

## 3. Proof of the theorem

Different cycles use different variables. So the infimum of $`T_\sigma`$ is the sum of the infima over the cycles.

**Fixed point.** The function $`a^a=e^{a\log a}`$ has its minimum at a = 1/e, with the value $`e^{-1/e}`$.

**A cycle of length r ≥ 2: the sum is larger than 1.** Number the variables along the cycle $`a_1,\dots,a_r`$ and put $`a_{r+1}=a_1`$.

*Case 1: some $`a_i\ge1`$.* Then $`a_i^{a_{i+1}}\ge1`$. The other terms are positive and there is at least one of them. So the sum is larger than 1.

*Case 2: all $`a_i<1`$.* Let a and b be two of the numbers. Bernoulli's inequality $`(1+t)^b\le1+bt`$ for 0 < b < 1 and t > 0, with t = 1/a − 1, gives

```math
a^b=\frac1{(1+t)^b}\ \ge\ \frac1{1+b\left(\frac1a-1\right)}=\frac a{a+b-ab}\ >\ \frac a{a+b}.
```

So the sum is larger than $`\sum_i\frac{a_i}{a_i+a_{i+1}}`$. For r = 2 this is exactly 1. For r ≥ 3 we have $`a_i+a_{i+1}\le a_1+\dots+a_r`$ for every i, so it is at least $`\sum_ia_i/(a_1+\dots+a_r)=1`$.

**A cycle of length r ≥ 2: the constant 1 is best possible.** Let 0 < δ < 1/2.

*For r = 2* take $`a_2=2`$ and let $`a_1`$ tend to 0. Then $`a_1^{a_2}\to0`$ and $`a_2^{a_1}\to1`$.

*For r ≥ 3* choose the numbers from the end.

- $`a_r=R>1`$ so large that $`2^{-R}<\delta`$,
- $`a_{r-1}=1/2`$. So $`a_{r-1}^{a_r}<\delta`$,
- then for i = r − 2, …, 1 one after the other $`a_i>0`$ so small that $`a_i^{a_{i+1}}<\delta`$,
- and $`a_1`$ also so small that $`R^{a_1}<1+\delta`$.

Then the sum is smaller than (r − 1)δ + 1 + δ = 1 + rδ. As δ can be chosen as small as we like, the infimum is 1. By the first part it is not attained.

Adding over all cycles gives the theorem. If c ≥ 1, at least one part is strictly larger than its infimum. ∎

**Proof of the corollary.** If c + f·$`e^{-1/e}`$ < m/2, then values close to the infimum are smaller than m/2. Now let c + f·$`e^{-1/e}`$ ≥ m/2. If c ≥ 1, the strict inequality of the theorem gives $`T_\sigma(a)>m/2`$. If c = 0, then f = m, and $`m\,e^{-1/e}>m/2`$. ∎

## 4. The stronger inequality of 2019

F. Alrimawi, *Inequalities for certain powers of several positive definite matrices*, Math. Inequal. Appl. 22 (2019), 1027–1035, states in Corollary 2.3 for every permutation σ

```math
\sum_{i=1}^ma_i^{\,a_{\sigma(i)}}\ \ge\ \frac m2\,(1+l^2),\qquad l=\min_ia_i .\qquad(2.4)
```

**This fails whenever c + f·$`e^{-1/e}`$ < m/2.** Indeed the right side is larger than m/2, and the left side can be smaller than m/2. Both examples of Section 2 are counterexamples.

**The step in the proof.** The proof in the paper uses $`a_i^{a_j}\ge\min(a_i^{a_i},a_j^{a_j})`$ for all i and j. For $`a_i=1/10000`$ and $`a_j=1/2`$ the left side is 1/100. On the right side $`a_j^{a_j}=0.707\ldots`$, and $`a_i^{a_i}=0.999\ldots`$. So the inequality does not hold for these numbers.

**Where (2.4) is true.** The paper has the inequalities (2.1), $`a^b+b^a\ge1+\min(a^2,b^2)`$, and (2.2), $`a^a\ge(1+a^2)/2`$. If no cycle of σ is longer than 2, one can add these over the cycles, and (2.4) follows. This includes Theorem 2.2 of the paper, where σ(i) = m + 1 − i. For the remaining permutations with c + f·$`e^{-1/e}`$ ≥ m/2, for example a 3-cycle with three fixed points, we did not decide (2.4).
