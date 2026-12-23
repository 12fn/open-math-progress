# Proof: every positive solution of x_{n+1} = 1 + αx_n²/x_{n-1} converges, for 0 < α < 1

This is the proof of the [README](README.md) with every step written out.

## 1. The statement

Let 0 < α < 1 and

```math
x_{n+1}=1+\alpha\,\frac{x_n^2}{x_{n-1}},\qquad n=0,1,2,\dots,\qquad x_{-1},x_0>0.\qquad(1)
```

All terms are positive. We write Q for the set of all pairs (x, y) with x, y > 0, and

```math
T(x,y)=(x',x),\qquad x'=1+\alpha\,\frac{x^2}{y}.
```

So T is a continuous map from Q to Q, and it maps the state $`(x_n,x_{n-1})`$ to the state $`(x_{n+1},x_n)`$. A constant solution x satisfies x = 1 + αx. So the only equilibrium is e = 1/(1 − α). We put E = (e, e).

**Theorem.** Every positive solution of (1) converges to e. The point E is stable, so e is globally asymptotically stable on Q.

## 2. The function V

For (x, y) in Q and r = x/y let

```math
V(x,y)=h(x)+\alpha\,g(r),\qquad h(x)=\frac1x+(1-\alpha)\ln x,\qquad g(r)=r-\ln r.
```

**Lemma 1.** Let (x, y) be in Q, r = x/y, t = x′/x and w = r/t. Then

```math
V(x',x)-V(x,y)=(1-\alpha)(1-t+\ln t)+\alpha\,(1-w+\ln w).\qquad(2)
```

*Proof.* Divide x′ = 1 + αx²/y by x. This gives t = 1/x + αr, so

```math
\frac1x=t-\alpha r,\qquad \frac1{x'}=\frac1{xt}=\frac{t-\alpha r}{t}=1-\alpha w .
```

Also ln x′ − ln x = ln t, and x′/x = t. So

```math
V(x',x)-V(x,y)=(1-\alpha w)-(t-\alpha r)+(1-\alpha)\ln t+\alpha\,(t-\ln t)-\alpha\,(r-\ln r).
```

The two terms with αr cancel. What is left is

```math
1-\alpha w-(1-\alpha)t+(1-\alpha)\ln t+\alpha\,(\ln r-\ln t).
```

As ln r − ln t = ln w and 1 = (1 − α) + α, this is (2). ∎

**Lemma 2.** V(T(x, y)) ≤ V(x, y) on Q, with equality only at E.

*Proof.* For s > 0 we have ln s ≤ s − 1, with equality only for s = 1. So both brackets in (2) are ≤ 0, and 1 − α and α are positive. Equality needs t = 1 and w = 1. Then r = tw = 1, so x′ = x = y. By (1) x = 1 + αx, so x = e. ∎

## 3. V keeps solutions away from 0 and from infinity

**Lemma 3.** h has its only minimum at x = e, and g has its only minimum at r = 1. So V(x, y) > V(E) for all (x, y) in Q except E. For every real c the set {V ≤ c} is a compact subset of Q.

*Proof.* The derivative of h is (1 − α)/x − 1/x² = ((1 − α)x − 1)/x². It is negative for x < e and positive for x > e. The derivative of g is 1 − 1/r, negative for r < 1 and positive for r > 1. This gives the first two sentences.

For x → 0 and for x → ∞ we have h(x) → ∞: for x → 0 because 1/x grows faster than |ln x|, and for x → ∞ because 1 − α > 0. In the same way g(r) → ∞ for r → 0 and for r → ∞.

Let V(x, y) ≤ c. Since g ≥ 1, h(x) ≤ c − α, so x lies in a closed interval $`[a_1,a_2]`$ with $`a_1>0`$. Since h ≥ h(e), g(r) ≤ (c − h(e))/α, so r lies in a closed interval $`[b_1,b_2]`$ with $`b_1>0`$. Then y = x/r lies in $`[a_1/b_2,a_2/b_1]`$. These intervals depend only on c and α. So {V ≤ c} is contained in a closed rectangle inside Q. It is closed, because V is continuous. ∎

## 4. Every positive solution converges

Let $`s_n=(x_n,x_{n-1})`$. By Lemma 2 the numbers $`V(s_n)`$ do not increase. By Lemma 3 they are at least V(E). So they have a limit m. All $`s_n`$ are in the set $`\{V\le V(s_0)\}`$, which is compact.

Let s be a limit point of the sequence $`s_n`$, say $`s_{n_j}\to s`$. Then s is in Q. By continuity V(s) = m, and $`s_{n_j+1}=T(s_{n_j})\to T(s)`$, so V(T(s)) = m as well. By Lemma 2, s = E.

A sequence in a compact set with only one limit point converges to it. So $`s_n\to E`$, and $`x_n\to e`$. ∎

## 5. The equilibrium is stable

Let U be an open disc around E whose closure lies in Q. We need a neighbourhood of E such that every solution that starts there stays in U.

The set $`K=\{V\le V(E)+1\}\setminus U`$ is compact by Lemma 3. If K is not empty, V has a minimum on K, and by Lemma 3 it is larger than V(E). So there is a number c with V(E) < c ≤ V(E) + 1 and V > c on K, or K is empty and we take c = V(E) + 1. Then {V ≤ c} is contained in U. Since V is continuous, V ≤ c in some disc around E. A solution that starts there has V ≤ c for ever, by Lemma 2. So it stays in U. ∎

## 6. The two conjectures

The source is J. Bektešević, M. Mehuljić, V. Hadžiabdić and S. Kalabušić, Int. J. Difference Equ. 12 (2017), 169–183, pp. 178–182.

**Conjecture 5.6** (every positive solution has a finite limit, if 1/4 ≤ α < 1) is a part of the theorem.

**Conjecture 5.7.** Let 0 < α ≤ 1/4. (The paper has 0 < α < 1/4.) Let

```math
M=\frac{1+\sqrt{1-4\alpha}}{2\alpha},
```

and for k ≥ 2 let $`S_k`$ be the set of pairs $`(x_{-1},x_0)`$ of positive numbers with $`x_j\ge M`$ for 2 ≤ j ≤ k − 1 and $`x_k\le M`$. The conjecture says that the basin of attraction of e is the union of all $`S_k`$.

*Proof.* By the theorem the basin is the set of all pairs of positive numbers. So the union is contained in it. We have to show that every pair of positive numbers is in some $`S_k`$. As α ≤ 1/4,

```math
e=\frac1{1-\alpha}\le\frac43<2\le\frac1{2\alpha}\le M .
```

Since $`x_n\to e<M`$, there is a k ≥ 2 with $`x_k\le M`$. Take the smallest one. Then $`x_j>M`$ for 2 ≤ j ≤ k − 1. So the pair is in $`S_k`$. ∎

**If the first condition is left out.** Let $`S_k'`$ be the set of pairs of positive numbers with $`x_k\le M`$ only. Then $`S_k\subset S_k'`$, so the union of the $`S_k'`$ is again the set of all pairs of positive numbers. For k ≥ 2 we have $`S_k'\subset S_{k+1}'`$, by the argument of the paper: $`x_{k-1}\ge1`$, so $`x_{k+1}\le\alpha M^2+1=M`$. For the sets $`S_k`$ this inclusion does not hold. For example, the constant solution e, e, e, … starts in $`S_2`$, but not in $`S_3`$, because e < M.

## 7. Why solutions can climb so high

This section is a rough estimate and is not needed for the proof.

Let $`r_n=x_n/x_{n-1}`$. By (1), $`r_{n+1}=\alpha r_n+1/x_n`$. While the terms are large, $`1/x_n`$ is tiny, and the quotient shrinks by the factor α in every step. The terms grow as long as the quotient is above 1. If α is close to 1, this takes about $`\ln r_0/\lvert\ln\alpha\rvert`$ steps, and the largest term is about

```math
x_0\,\exp\Bigl(\frac{(\ln r_0)^2}{2\,\lvert\ln\alpha\rvert}\Bigr).
```

For α = 0.99 and the start 1, 10 these are 229 steps and 10¹¹⁵·⁶. The program finds the largest term at n = 230, about 1.46 · 10¹¹⁶.
