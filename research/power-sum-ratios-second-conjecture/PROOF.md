# Proofs: the second conjecture on ratios of power sums

## 1. Notation

For a whole number n ≥ 1 and real s let

```math
\sigma_n(s)=1^s+2^s+\dots+n^s .
```

For m ≥ 1 the report of van de Lune and te Riele defines (formula (6.1), p. 24)

```math
f_{m,n}(s)=\log q_{m,n}(s)=-\sum_{i=0}^m(-1)^i\binom mi\log\sigma_{n+i}(s).
```

So

```math
q_{1,n}=\frac{\sigma_{n+1}}{\sigma_n},\qquad q_{2,n}=\frac{\sigma_{n+1}^2}{\sigma_n\,\sigma_{n+2}},\qquad q_{3,n}=\frac{\sigma_{n+1}^3\,\sigma_{n+3}}{\sigma_n\,\sigma_{n+2}^3}.
```

A positive function q is *log-convex* if log q is convex. Then q(s − 1) · q(s + 1) ≥ q(s)² for every s. **One value of s with q(s − 1) · q(s + 1) < q(s)² shows that q is not log-convex.** For whole numbers s this is a comparison of fractions.

**Variances.** Let the random number k take the values 1, …, n with probabilities proportional to $`k^s`$, and let $`V_n(s)`$ be the variance of log k. Differentiating twice gives

```math
V_n(s)=\frac{d^2}{ds^2}\log\sigma_n(s).
```

With the difference operator $`\Delta V_n=V_{n+1}-V_n`$ in the variable n we have

```math
f_{m,n}''(s)=-\sum_{i=0}^m(-1)^i\binom miV_{n+i}(s)=(-1)^{m+1}\Delta^mV_n(s).\qquad(1)
```

So $`q_{m,n}`$ is log-convex on all of ℝ if and only if $`(-1)^{m+1}\Delta^mV_n(s)\ge0`$ for every real s. The case m = 1 says that the variance grows with n. The case m = 2 says that $`V_n`$ is concave in n.

## 2. The smallest examples

Take n = 1. The power sums are

| s | $`\sigma_1`$ | $`\sigma_2`$ | $`\sigma_3`$ | $`\sigma_4`$ |
|---|---|---|---|---|
| 6 | 1 | 65 | 794 | 4890 |
| 7 | 1 | 129 | 2316 | 18700 |
| 8 | 1 | 257 | 6818 | 72354 |

**m = 2.** $`q_{2,1}=\sigma_2^2/(\sigma_1\sigma_3)`$, so

```math
q(6)=\frac{4225}{794},\qquad q(7)=\frac{16641}{2316}=\frac{5547}{772},\qquad q(8)=\frac{66049}{6818},
```

```math
q(6)\,q(8)=51.548\ldots\ <\ 51.627\ldots=q(7)^2 .
```

**m = 3.** $`q_{3,1}=\sigma_2^3\sigma_4/(\sigma_1\sigma_3^3)`$, so

```math
q(6)=\frac{671458125}{250283092},\qquad q(7)=\frac{371695225}{115024912},\qquad q(8)=\frac{614089850961}{158467787716},
```

```math
q(6)\,q(8)=10.396\ldots\ <\ 10.442\ldots=q(7)^2 .
```

So neither function is log-convex.

## 3. Even m: every n

**Theorem 1.** Let m ≥ 2 be even. For every n ≥ 1 there is a number S, which depends on m and n, such that $`f_{m,n}''(s)<0`$ for all s > S. In particular $`q_{m,n}`$ is not log-convex. For m = 2 this is the second conjecture, and it fails for every n.

*Proof.* First, $`V_1=0`$. Let N ≥ 2 be fixed and s → ∞. Put $`r_N=(N-1)/N`$. The probability of k = N is $`1-O(r_N^s)`$. The probability of k = N − 1 is $`r_N^s(1+o(1))`$. The probabilities of the smaller k are $`O(((N-2)/N)^s)`$, which is $`o(r_N^s)`$. The variance is the sum over all pairs j < k of the product of the two probabilities times $`\log^2(k/j)`$. Only the pair (N − 1, N) counts in the limit, so

```math
V_N(s)=\log^2\!\Bigl(\frac N{N-1}\Bigr)\,r_N^{\,s}\,(1+o(1)).
```

As $`r_N`$ increases with N, each of $`V_n,\dots,V_{n+m-1}`$ is $`o(V_{n+m})`$. In (1) the term with $`V_{n+m}`$ is $`-(-1)^mV_{n+m}`$, so $`f_{m,n}''(s)`$ has the sign of $`(-1)^{m+1}`$ for all large s. For even m this is negative. ∎

For odd m the same argument shows that $`f_{m,n}''>0`$ for large s. So for odd m this proof says nothing, and a second step is needed.

## 4. Every m ≥ 2: infinitely many n

**Theorem 2.** Let m ≥ 2. For every $`n_0`$ there are an n ≥ $`n_0`$ and an s > 0 with $`f_{m,n}''(s)<0`$. So $`q_{m,n}`$ is not log-convex for infinitely many n.

*Proof.* Suppose that for some $`n_0`$ we have

```math
(-1)^{m+1}\Delta^mV_n(s)\ge0\qquad\text{for all }n\ge n_0\text{ and all }s>0 .\qquad(2)
```

*Step 1: a limit.* Fix s > 0. Then $`V_n(s)`$ has a finite limit as n → ∞. The variance does not change if we subtract log n from log k. So it is the variance of log(k/n), with weights proportional to $`(k/n)^s`$:

```math
V_n(s)=\frac{R_n(g_2)}{R_n(g_0)}-\left(\frac{R_n(g_1)}{R_n(g_0)}\right)^2,\qquad R_n(g)=\frac1n\sum_{k=1}^ng(k/n),\qquad g_j(u)=u^s\log^ju .
```

As s > 0, the functions $`g_j`$ are continuous on [0, 1] with $`g_j(0)=0`$ for j = 1, 2. So the Riemann sums $`R_n(g_j)`$ converge to integrals, and $`V_n(s)`$ converges. (The limit is $`1/(s+1)^2`$, but we only need that it exists.) Hence $`\Delta^jV_n(s)\to0`$ as n → ∞ for every j ≥ 1.

*Step 2: from m down to 2.* Let j ≥ 3 and suppose that

```math
(-1)^{j+1}\Delta^jV_n(s)\ge0\qquad\text{for all }n\ge n_0 .
```

Then the sequence $`(-1)^{j+1}\Delta^{j-1}V_n(s)`$, n ≥ $`n_0`$, does not decrease. By Step 1 it tends to 0. So it is ≤ 0, and therefore $`(-1)^j\Delta^{j-1}V_n(s)\ge0`$ for all n ≥ $`n_0`$. This is the same statement for j − 1. Start with j = m, which is (2), and go down to j − 1 = 2. (For m = 2 there is nothing to do.) We get

```math
-\Delta^2V_n(s)\ge0\qquad\text{for all }n\ge n_0\text{ and all }s>0 .
```

*Step 3: the contradiction.* By (1) this says $`f_{2,n}''(s)\ge0`$ for n = $`n_0`$ and all s > 0. By Theorem 1 with m = 2 this is false for large s. ∎

## 5. What the theorems do not say

- For odd m ≥ 3 we do not prove that the statement fails for *every* n. For m = 3, 5, 7 and n ≤ 15 the exact computation in [check.py](check.py) finds a failure each time.
- The first conjecture, m = 1, is true. It was proved by others, see [README.md](README.md). There is no contradiction with Theorem 2, which needs m ≥ 2: the contradiction in Step 3 comes from m = 2, and for m = 1 there is none.
