# Proofs: the maximiser of the Bregman divergence

## 1. Setting

Z is a finite set, and P(Z) is the set of probability vectors on Z. For each z ∈ Z let $`\beta_z:(0,\infty)\to\mathbb R`$ be differentiable with a strictly increasing derivative, $`\beta_z'(x)\to-\infty`$ for x → 0 and $`\beta_z'(x)\to+\infty`$ for x → ∞. (The source says "convex". Its conjugate functions are differentiable only if the derivative of $`\beta_z`$ is strictly increasing.) We assume that the limit $`\beta_z(0)`$ of $`\beta_z`$ at 0 is finite. So $`\beta_z`$ is continuous and strictly convex on [0, ∞). Put

```math
H(P)=\sum_{z\in Z}\beta_z(P_z).
```

Let u ≠ 0 be a real vector on Z with sum 0. Put S⁺ = {z : $`u_z>0`$}, S⁻ = {z : $`u_z<0`$} and S⁰ = {z : $`u_z=0`$}. Both S⁺ and S⁻ are not empty. Multiplying u by a positive number changes nothing below, so we assume

```math
\sum_{z\in S^+}u_z=1.
```

For P ∈ P(Z) and s ∈ ℝ with P − su ∈ P(Z) let

```math
G(P,s)=H(P)-H(P-su).
```

By Proposition 2.2 and Corollary 2.6 of the source, $`B(P,\mathcal F_u)`$ is the maximum of G(P, s) over s. We write B(P). The function s ↦ H(P − su) is continuous and strictly convex on a closed interval that contains 0. So the maximum is attained at exactly one s, which we call t(P). The set $`\mathcal P_u^+`$ consists of the P with t(P) > 0.

**(1.1)** *P lies in $`\mathcal P_u^+`$ if and only if G(P, s) > 0 for some s > 0.* If t(P) > 0, then G(P, t(P)) > G(P, 0) = 0, as the maximum is attained only once. If t(P) ≤ 0, then H(P − su) does not decrease for s ≥ t(P), by convexity, so G(P, s) ≤ G(P, 0) = 0 for s ≥ 0.

**(1.2)** *There is a global maximiser on $`\mathcal P_u^+`$.* G is continuous on the compact set of all (P, s) with s ≥ 0, P ∈ P(Z) and P − su ∈ P(Z). Let M be its maximum. M is positive: take $`P_z=u_z`$ on S⁺ and 0 elsewhere. For small s > 0 the derivative of H(P − su) contains the terms $`|u_z|\beta_z'(s|u_z|)`$ with z ∈ S⁻, which tend to −∞ for s → 0, and the other terms stay bounded if $`P_z>0`$ on S⁺. So G(P, s) > 0 for small s > 0. If M is attained at (P, s), then s > 0, so P ∈ $`\mathcal P_u^+`$ by (1.1) and B(P) ≥ M. By (1.1) again, B(P′) ≤ M for all P′ in $`\mathcal P_u^+`$.

## 2. The support of a local maximiser

**Lemma 1.** Let P be a local maximiser of B on $`\mathcal P_u^+`$, t = t(P) and Q = P − tu. Then $`Q_z>0`$ for all z with $`u_z\ne0`$, and $`P_z>0`$ exactly for z ∈ S⁺. There is a number c with $`\beta_z'(P_z)-\beta_z'(Q_z)=c`$ for all z ∈ S⁺.

*Proof.* *Q is positive where u is not 0.* On S⁻ we have $`Q_z=P_z+t|u_z|>0`$. Suppose $`Q_z=0`$ for some z ∈ S⁺. Let s increase to t. The derivative of H(P − su) is $`-\sum u_z\beta_z'(P_z-su_z)`$. The terms with $`Q_z=0`$ tend to +∞, and all others stay bounded. So H(P − su) increases just before t, and t does not give the minimum. This is a contradiction.

*First-order condition.* Let w have sum 0 and $`w_z=0`$ wherever $`P_z=0`$. For small |ε| both P + εw and Q + εw are in P(Z): where $`w_z\ne0`$ we have $`P_z>0`$ and also $`Q_z>0`$ (for $`u_z=0`$ because $`Q_z=P_z`$). By continuity G(P + εw, t) > 0 for small |ε|, so P + εw lies in $`\mathcal P_u^+`$ by (1.1), and

```math
G(P+\varepsilon w,t)\le B(P+\varepsilon w)\le B(P)=G(P,t).
```

So the left side has a local maximum at ε = 0, and its derivative there is 0:

```math
\sum_z w_z\bigl(\beta_z'(P_z)-\beta_z'(Q_z)\bigr)=0 .
```

This holds for all these w. So $`\beta_z'(P_z)-\beta_z'(Q_z)`$ has the same value c for all z with $`P_z>0`$.

*Support.* On S⁺ we have $`P_z=Q_z+tu_z>Q_z`$. So $`P_z>0`$, and c > 0. If $`P_z>0`$ for some z ∈ S⁰, then c = 0. If $`P_z>0`$ for some z ∈ S⁻, then $`P_z<Q_z`$ and c < 0. Both are impossible. ∎

Lemma 1 is close to Theorem 3.2 and Corollary 3.3 of the source.

## 3. The theorem

**Theorem.** Let every $`\beta_z`$ also be twice continuously differentiable on (0, ∞), with $`\beta_z''`$ positive and strictly decreasing. Then B has exactly one local maximiser on $`\mathcal P_u^+`$. It is the global one.

*Proof.* A global maximiser exists by (1.2). We show that there is at most one local maximiser.

**Step 1: the variables.** Let P be a local maximiser and t = t(P). By Lemma 1, P is given by its values $`p_z=P_z`$ for z ∈ S⁺. They have the sum 1, and $`q_z=p_z-tu_z>0`$. The sum of the $`q_z`$ is 1 − t, so 0 < t < 1. For any t ∈ (0, 1) let

```math
D_t=\Bigl\{p\in\mathbb R^{S^+}:\ \sum p_z=1,\ p_z>tu_z\text{ for all }z\Bigr\},
```

```math
G_t(p)=\sum_{z\in S^+}\bigl[\beta_z(p_z)-\beta_z(p_z-tu_z)\bigr]+\sum_{z\in S^-}\bigl[\beta_z(0)-\beta_z(t|u_z|)\bigr].
```

This is G(P, t) for the vector P that belongs to p. By the last statement of Lemma 1, p is a critical point of $`G_t`$ on $`D_t`$.

**Step 2: one critical point for each t.** The second derivatives of $`G_t`$ are $`\beta_z''(p_z)-\beta_z''(p_z-tu_z)<0`$, and the mixed ones are 0. So $`G_t`$ is strictly concave on the convex set $`D_t`$ and has at most one critical point. It has one: $`G_t`$ is continuous on the closure of $`D_t`$, which is compact, so it has a maximum there. At a point with $`p_z=tu_z`$ for some z the maximum cannot lie. For if we move from there straight to a point of $`D_t`$, the terms $`-\beta_z(p_z-tu_z)`$ with $`p_z=tu_z`$ increase with infinite slope, and the slopes of all other terms are finite. Call the critical point p(t).

It is a continuously differentiable function of t. Indeed p and c solve the equations $`\beta_z'(p_z)-\beta_z'(p_z-tu_z)=c`$ and $`\sum p_z=1`$. Their derivative with respect to (p, c) is invertible: if $`(\beta_z''(p_z)-\beta_z''(q_z))\,x_z=y`$ for all z and $`\sum x_z=0`$, then all $`x_z`$ have the same sign or are 0, so they are 0, and y = 0. Now use the implicit function theorem.

**Step 3: the best value for each t.** Let V(t) = $`G_t(p(t))`$ and $`q_z=p_z(t)-tu_z`$. As p(t) is a critical point, only the direct dependence on t counts:

```math
V'(t)=g(t):=\sum_{z\in S^+}u_z\beta_z'(q_z)-\sum_{z\in S^-}|u_z|\,\beta_z'(t|u_z|).
```

For a local maximiser P with t = t(P) we have p = p(t) by Steps 1 and 2. As t is the minimum of s ↦ H(P − su) inside its interval, the derivative of this function at s = t is 0. This derivative is −g(t). So **g(t) = 0**.

**Step 4: g is strictly decreasing.** On S⁺ write

```math
b_z=\beta_z''(p_z),\quad d_z=\beta_z''(q_z),\quad w_z=\frac1{d_z-b_z}>0,\quad r_z=b_zu_z,\quad s_z=d_zu_z .
```

Differentiate the equations of Step 2 with respect to t, with $`\dot q_z=\dot p_z-u_z`$:

```math
b_z\dot p_z-d_z(\dot p_z-u_z)=\dot c,\qquad\text{so}\qquad \dot p_z=w_z(s_z-\dot c),\qquad \dot p_z-u_z=w_z(r_z-\dot c).
```

The last equation uses $`u_z=w_z(s_z-r_z)`$. As $`\sum\dot p_z=0`$, the number $`\dot c`$ is a weighted mean of the $`s_z`$:

```math
\dot c=\frac{\sum w_zs_z}{\sum w_z}.
```

Hence

```math
g'(t)=\sum_{S^+}s_z(\dot p_z-u_z)-\sum_{S^-}u_z^2\beta_z''(t|u_z|)
=\sum_{S^+}w_zs_zr_z-\dot c\sum_{S^+}w_zs_z-\sum_{S^-}u_z^2\beta_z''(t|u_z|).
```

By the mean value theorem there is $`\xi_z`$ between $`q_z`$ and $`p_z`$ with

```math
c=\beta_z'(p_z)-\beta_z'(q_z)=tu_z\,\beta_z''(\xi_z).
```

Put m = c/t. As $`\beta_z''`$ is strictly decreasing, $`r_z<m<s_z`$ **for every** z ∈ S⁺. So $`\sum w_zs_zr_z<m\sum w_zs_z`$, and the weighted mean satisfies $`\dot c>m`$. The first two sums of g′(t) together are less than $`(m-\dot c)\sum w_zs_z<0`$, and the last sum is positive. So g′(t) < 0.

**Step 5.** By Step 4 there is at most one t ∈ (0, 1) with g(t) = 0. By Steps 1 to 3 every local maximiser is p(t) for this t. So there is at most one. ∎

*Remark.* That $`\beta_z''`$ is positive follows from the other assumptions: if $`\beta_z''(x_0)\le0`$ and $`\beta_z''`$ decreases, then $`\beta_z'`$ is bounded above.

## 4. The example

Let Z = {1, 2, 3}, u = (1, 1, −2) and $`\beta(x)=x\ln x+x^4`$ for all three points. (Here the sum of u over S⁺ is 2, which does not matter in this section.) The derivative $`\beta'(x)=\ln x+1+4x^3`$ goes from −∞ to +∞, and $`\beta''(x)=1/x+12x^2>0`$. So the assumptions of the source hold.

**Proposition.** B has at least two global maximisers on $`\mathcal P_u^+`$.

*Proof.* A global maximiser exists by (1.2). Exchanging the points 1 and 2 changes neither H nor u. So if P is a global maximiser, its mirror image is one too. Suppose there is only one. Then it is P = (a, a, 1 − 2a) for some a ∈ [0, 1/2]. The points of P(Z) on the line P + ℝu are exactly the points of this form. The smallest value of H on all of P(Z) is at (1/3, 1/3, 1/3), as H is strictly convex and symmetric, and this point is on the line. So Q = (1/3, 1/3, 1/3), and t(P) > 0 means a > 1/3. Now

```math
B(P)=2\beta(a)+\beta(1-2a)-3\beta(1/3)
```

is convex in a with its minimum at a = 1/3. So it is largest at a = 1/2:

```math
B(P)\le2\beta(1/2)-3\beta(1/3)=\ln\tfrac32+\tfrac18-\tfrac1{27}=\ln\tfrac32+\tfrac{19}{216}<0.4935 .
```

On the other hand let P′ = (7/10, 3/10, 0) and s = 7/50. Then P′ − su = (14/25, 4/25, 7/25), and

```math
G(P',s)=\beta(\tfrac7{10})+\beta(\tfrac3{10})-\beta(\tfrac{14}{25})-\beta(\tfrac4{25})-\beta(\tfrac7{25})>0.5065 .
```

By (1.1) P′ lies in $`\mathcal P_u^+`$, and B(P′) ≥ G(P′, s) > 0.5065. So P is not a global maximiser, a contradiction. ∎

The two numbers are proved in check.py with exact fractions and bounds for the logarithm.

**Remark (other functions).** Let β be the same function for all three points, as in Section 1 and three times continuously differentiable, with β″(1/2) > β″(1/3). Then uniqueness fails for u = (1, 1, −2) as well. As before, the only possible unique global maximiser is P = (1/2, 1/2, 0) with Q = (1/3, 1/3, 1/3) = P − u/6. Let w = (ε, −ε, 0). Then

```math
B(P+w)\ge G(P+w,\tfrac16)=H(P+w)-H(Q+w)=B(P)+\varepsilon^2\bigl(\beta''(\tfrac12)-\beta''(\tfrac13)\bigr)+O(\varepsilon^3).
```

So P is not even a local maximiser. For $`x\ln x+\lambda x^4`$ this is the case if λ > 3/5.

## 5. The largest value as a function of u

For u ≠ 0 with sum 0 let $`\overline B(u)`$ be the largest value of $`B(\cdot,\mathcal F_u)`$ on $`\mathcal P_u^+`$. The source considers it on the space 𝒩 of a given family. If the family consists only of the uniform distribution, 𝒩 is the space of all vectors with sum 0.

**Proposition.** In the example of Section 4, $`\overline B`$ is not differentiable at u = (1, 1, −2).

*Proof.* Let P be a global maximiser for u, t = t(P) > 0 and Q = P − tu. By the proof in Section 4, $`P_1\ne P_2`$. As the mirror image is a maximiser too, we may take $`P_1>P_2`$. Then $`Q_1>Q_2`$. By Lemma 1 all $`Q_i`$ are positive. For small |x| let $`u_x=(1+x,1-x,-2)`$. Then $`P-tu_x`$ is a probability vector, and by (1.1), used for $`u_x`$,

```math
\overline B(u_x)\ge H(P)-H(P-tu_x)=\overline B(u)+kx+O(x^2),\qquad k=t\,\bigl(\beta'(Q_1)-\beta'(Q_2)\bigr)>0 .
```

The mirror image of P gives the same with −k in place of k. So $`\overline B(u_x)\ge\overline B(u)+k|x|+O(x^2)`$. A function that is differentiable at x = 0 cannot satisfy this. ∎

Numerically k = 0.4456.
