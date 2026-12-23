# Proofs: Hausdorff means and the convex order

## 1. Notation

Everything follows Grahame Bennett, *Mercer's inequality and totally monotonic sequences*, Math. Inequal. Appl. 14 (2011), 747–775.

A probability measure μ on [0, 1] has the *Hausdorff mean* $`H_\mu`$, the triangular matrix with the entries

```math
(H_\mu)_{n,k}=\int_0^1\binom nk\theta^k(1-\theta)^{n-k}\,d\mu(\theta)\qquad(0\le k\le n).
```

The moments are $`\mu_n=\int\theta^n\,d\mu`$, and $`\mu_1`$ is the mean. A sequence x is *convex* if $`x_{k+2}-2x_{k+1}+x_k\ge0`$ for all k. We write $`H_\mu\preccurlyeq H_\nu`$ if

```math
\sum_{k=0}^n(H_\mu)_{n,k}\,x_k\ \le\ \sum_{k=0}^n(H_\nu)_{n,k}\,x_k
```

for every n and every convex sequence x. The five kinds of means used here are given by these measures:

| Mean | Measure on [0, 1] | Mean value $`\mu_1`$ |
|---|---|---|
| Cesàro C(α), α > 0 | $`\alpha(1-\theta)^{\alpha-1}d\theta`$ | 1/(α + 1) |
| Hölder H(α), α > 0 | $`\lvert\log\theta\rvert^{\alpha-1}d\theta/\Gamma(\alpha)`$ | $`2^{-\alpha}`$ |
| Gamma G(α), α > 0 | $`\alpha\theta^{\alpha-1}d\theta`$ | α/(α + 1) |
| Euler E(α), 0 ≤ α ≤ 1 | point mass at α | α |
| C(α, β), α, β > 0 | $`\theta^{\alpha-1}(1-\theta)^{\beta-1}d\theta`$ times a constant | α/(α + β) |

So C(β) = C(1, β) and G(γ) = C(γ, 1).

**Convex order.** We say that μ is below ν in the convex order if $`\int\varphi\,d\mu\le\int\varphi\,d\nu`$ for every continuous convex function φ on [0, 1]. (The functions φ = ±1 and φ = ±θ show that then the means are equal.)

A sequence ρ is *totally monotonic* if all its differences $`\Delta^n\rho_k=\sum_j(-1)^j\binom nj\rho_{j+k}`$ are ≥ 0.

## 2. The comparison is the convex order

**Proposition 1.** $`H_\mu\preccurlyeq H_\nu`$ holds if and only if μ is below ν in the convex order.

*Proof.* For a sequence x let $`B_n(\theta)=\sum_k\binom nk\theta^k(1-\theta)^{n-k}x_k`$. This is a Bernstein polynomial, and $`\sum_k(H_\mu)_{n,k}x_k=\int B_n\,d\mu`$.

*(If.)* Let x be convex. For n ≥ 2 the second derivative

```math
B_n''(\theta)=n(n-1)\sum_{k=0}^{n-2}\binom{n-2}k\theta^k(1-\theta)^{n-2-k}\,(x_{k+2}-2x_{k+1}+x_k)
```

is ≥ 0, and for n ≤ 1 the polynomial is linear. So $`B_n`$ is a convex function, and $`\int B_n\,d\mu\le\int B_n\,d\nu`$.

*(Only if.)* Let φ be continuous and convex on [0, 1] and let n ≥ 1. The numbers $`x_k=\varphi(k/n)`$, 0 ≤ k ≤ n, are convex. Continue them for k > n along a line with a large slope, so that the whole sequence is convex. Row n gives $`\int B_n\,d\mu\le\int B_n\,d\nu`$ for the Bernstein polynomial $`B_n`$ of φ. By Bernstein's theorem $`B_n\to\varphi`$ uniformly as n → ∞. ∎

**Proposition 2 (cut criterion, known).** Let f and g be positive continuous probability densities on (0, 1) with the same mean. Suppose that there is a point m in (0, 1) such that log(g/f) is strictly decreasing on (0, m] and strictly increasing on [m, 1). Then $`\int\varphi f\le\int\varphi g`$ for every continuous convex φ on [0, 1].

*Proof.* The function φ is bounded on [0, 1], so all integrals exist. The set where g < f is an open interval (c, d) with 0 ≤ c ≤ d ≤ 1, because log(g/f) falls and then rises. Outside [c, d] we have g > f.

- The interval is not empty, since otherwise g > f except at one point, and both integrals would not be 1. In the same way it is not all of (0, 1).
- If c = 0 and d < 1, then (θ − d)(g − f) is ≥ 0 everywhere and not identically 0. But its integral is 0, because f and g have the same mass and the same mean. So this case is impossible, and so is the case c > 0, d = 1.

Hence 0 < c < d < 1. Let L be the linear function with L(c) = φ(c) and L(d) = φ(d). As φ is convex, φ − L is ≥ 0 outside [c, d] and ≤ 0 inside. So (φ − L)(g − f) ≥ 0 everywhere. Integrate. The part with L gives 0. ∎

## 3. The nine conjectures

**Theorem 1.** For all real α in the stated ranges:

```math
\begin{array}{lll}
\text{(I)} & C(2^\alpha-1)\preccurlyeq H(\alpha) & \alpha\ge1\\
\text{(II)} & H(\alpha)\preccurlyeq C(2^\alpha-1) & 0<\alpha\le1\\
\text{(III)} & H(\alpha)\preccurlyeq G\bigl(\tfrac1{2^\alpha-1}\bigr) & \alpha\ge1\\
\text{(IV)} & G\bigl(\tfrac1{2^\alpha-1}\bigr)\preccurlyeq H(\alpha) & 0<\alpha\le1\\
\text{(V)} & C(\alpha)\preccurlyeq G\bigl(\tfrac1\alpha\bigr) & \alpha\ge1\\
\text{(VI)} & G\bigl(\tfrac1\alpha\bigr)\preccurlyeq C(\alpha) & 0<\alpha\le1\\
\text{(VII)} & E\bigl(\tfrac1{\alpha+1}\bigr)\preccurlyeq C(\alpha) & \alpha>0\\
\text{(VIII)} & E\bigl(\tfrac1{2^\alpha}\bigr)\preccurlyeq H(\alpha) & \alpha>0\\
\text{(IX)} & E\bigl(\tfrac\alpha{\alpha+1}\bigr)\preccurlyeq G(\alpha) & \alpha>0
\end{array}
```

(V) to (IX), and (I) and (III) for whole numbers α, are theorems of Bennett's paper. For (VII) to (IX) the paper proves more, namely $`E(\mu_1)\preccurlyeq H_\mu`$ for every Hausdorff mean (Conjecture X, proved in Section 8). They are proved again here because one method gives all nine.

*Proof of (VII), (VIII), (IX).* The measure on the left is the point mass at m, and m is the mean of the measure μ on the right. So the claim is φ(m) ≤ ∫φ dμ. This is Jensen's inequality. ∎

*Proof of (I) to (IV).* For α = 1 all three measures are dθ, and there is nothing to prove. Let α ≠ 1, β = $`2^\alpha-1`$ and a = 1/β. All three means are $`2^{-\alpha}`$, since 1/(β + 1) = a/(a + 1) = $`2^{-\alpha}`$. We substitute $`\theta=e^{-u}`$ with u > 0. This reverses the direction, but "first falling, then rising" stays the same.

*Cesàro against Hölder.* Let h be the logarithm of the density of H(α) divided by the density of C(β). As $`\lvert\log\theta\rvert=u`$ and 1 − θ = $`1-e^{-u}`$,

```math
h(u)=\text{const}+(\alpha-1)\log u-(\beta-1)\log(1-e^{-u}),
```

```math
h'(u)=\frac{\alpha-1}u-\frac{\beta-1}{e^u-1}=\frac{\alpha-1}{e^u-1}\left[\frac{e^u-1}u-\frac{\beta-1}{\alpha-1}\right].
```

The function $`(e^u-1)/u`$ increases strictly from 1 to ∞. The function $`2^\alpha`$ is strictly convex and equals 1 + α at α = 0 and α = 1. So $`2^\alpha>1+\alpha`$ for α > 1 and $`2^\alpha<1+\alpha`$ for 0 < α < 1. As β − 1 = $`2^\alpha-2`$, in both cases

```math
\frac{\beta-1}{\alpha-1}>1 .
```

So the bracket has exactly one zero and goes from negative to positive. For α > 1 the function h falls and then rises, and Proposition 2 with f = C(β) and g = H(α) gives (I). For α < 1 the factor α − 1 is negative, so −h falls and then rises, and we get (II).

*Hölder against Gamma.* Let k be the logarithm of the density of G(a) divided by the density of H(α):

```math
k(u)=\text{const}+(1-a)u-(\alpha-1)\log u,\qquad k'(u)=(1-a)-\frac{\alpha-1}u .
```

For α > 1 we have β > 1 and a < 1, so k′ goes from negative to positive. This gives (III). For 0 < α < 1 we have a > 1, and k′ goes from positive to negative. So −k falls and then rises, which gives (IV). ∎

*Proof of (V) and (VI).* This is a special case of the next statement: C(α) = C(1, α), G(1/α) = C(1/α, 1), and α · (1/α) = 1 · 1. ∎

**Proposition 3 (the sufficient part of Theorem 5 of Bennett).** If αδ = βγ and γ ≤ α, then $`C(\alpha,\beta)\preccurlyeq C(\gamma,\delta)`$.

*Proof.* If γ = α, then δ = β and the two are equal. Let γ < α. Then δ = βγ/α < β. The means α/(α + β) and γ/(γ + δ) agree. The logarithm of the second density divided by the first is

```math
\text{const}+(\alpha-\gamma)(-\log\theta)+(\beta-\delta)(-\log(1-\theta)).
```

Both functions of θ are strictly convex and both coefficients are positive. The sum tends to ∞ at both ends of (0, 1). So it falls and then rises, and Proposition 2 applies. (The proof in the paper, p. 772, uses the same kind of convexity for the rows of the matrices.) ∎

For α ≥ 1, (V) is the case C(1, α) against C(1/α, 1). For α ≤ 1, (VI) is the case C(1/α, 1) against C(1, α).

## 4. Problem 3

**Proposition 4.** Let μ and ν have the same mean, and let

```math
K(x)=\int_0^1(\theta-x)^+\,d\nu(\theta)-\int_0^1(\theta-x)^+\,d\mu(\theta),\qquad t^+=\max(t,0).
```

Then for all n ≥ 0

```math
\rho_n:=\frac{\nu_{n+2}-\mu_{n+2}}{(n+1)(n+2)}=\int_0^1x^nK(x)\,dx .
```

If $`H_\mu\preccurlyeq H_\nu`$, then ρ is totally monotonic.

*Proof.* For 0 ≤ θ ≤ 1

```math
\int_0^1x^n(\theta-x)^+dx=\int_0^\theta x^n(\theta-x)\,dx=\frac{\theta^{n+2}}{(n+1)(n+2)} .
```

Integrate over θ. If the comparison holds, then K(x) ≥ 0 for every x, because $`(\theta-x)^+`$ is a continuous convex function of θ. So $`\Delta^n\rho_k=\int x^k(1-x)^nK(x)\,dx\ge0`$. ∎

The four sequences of Bennett's Problem 3 are the sequences ρ of (I) to (IV): the moments are $`(n+1)^{-\alpha}`$ for H(α), $`1/\binom{n+\beta}n`$ for C(β), and a/(n + a) = 1/(βn + 1) for G(a). **So by Theorem 1 all four are totally monotonic.**

(The converse of the last sentence of Proposition 4 is also true. This is Theorem 1 of Bennett's paper. We do not need it.)

## 5. Problem 4

> PROBLEM 4. Suppose that a and b are totally monotonic sequences satisfying $`a_0=b_0`$ and $`a_1=b_1`$. If $`a_n\le b_n`$ and $`\Delta^na_0\le\Delta^nb_0`$ (n = 0, 1, 2, …), does it follow that the sequence $`\frac{b_{n+2}-a_{n+2}}{(n+1)(n+2)}`$ is totally monotonic?

**Theorem 2.** No. A counterexample is

```math
a_n=\frac{1+3^n}{2\cdot4^n}\quad(n\ge0),\qquad b_0=1,\quad b_n=\frac16+\frac23\cdot\frac1{2^n}\quad(n\ge1).
```

*Proof.* These are the moments of

- μ: weight 1/2 at θ = 1/4 and at θ = 3/4,
- ν: weight 1/6 at θ = 0 and at θ = 1, weight 2/3 at θ = 1/2.

Moment sequences are totally monotonic, because $`\Delta^na_k=\int\theta^k(1-\theta)^nd\mu\ge0`$. Clearly $`a_0=b_0=1`$ and $`a_1=b_1=1/2`$.

*The inequalities hold.* Put s = θ − 1/2. The odd moments of s are 0 for both measures. For j ≥ 1 the moment of order 2j is $`16^{-j}`$ for μ and $`\tfrac13\cdot4^{-j}`$ for ν, and $`16^{-j}\le\tfrac13\cdot4^{-j}`$ because $`4^j\ge3`$. Expand $`\theta^n=(\tfrac12+s)^n`$. All coefficients are positive, so $`a_n\le b_n`$ for every n. Both measures are symmetric under θ → 1 − θ, so $`\Delta^na_0=\int(1-\theta)^nd\mu=a_n`$ and $`\Delta^nb_0=b_n`$. This gives the second family of inequalities.

*The conclusion fails.* Let $`\rho_n=(b_{n+2}-a_{n+2})/((n+1)(n+2))`$. Then

```math
\rho_3=\frac7{2048},\quad\rho_4=\frac{1081}{368640},\quad\rho_5=\frac{41}{16384},\quad\rho_6=\frac{23437}{11010048},
```

```math
\Delta^3\rho_3=\rho_3-3\rho_4+3\rho_5-\rho_6=-\frac{11}{18350080}<0 .
```

∎

*Where the example comes from.* In Proposition 4 the function K must be ≥ 0. Here K(1/2) = 1/12 − 1/8 = −1/24. The inequalities in Problem 4 only compare the moments, and that is less than the convex order. In terms of matrices: for the convex sequence $`x_k=(k-4)^+`$ the row n = 8 of $`H_\mu`$ gives 16907/16384 = 1.0319…, and the row of $`H_\nu`$ gives only 33/32 = 1.03125.
