# Proof: Lyness' recurrence with a power

## 1. The statement

Let k > 0 and α > 0. We study

```math
x_{n+1}=\frac{\alpha+x_n^k}{x_{n-1}^k},\qquad n=0,1,2,\dots,\qquad x_{-1},x_0>0.\qquad(1)
```

All terms are positive. Let c = max(|ln α|, ln(1 + α)). This is a positive number.

**Theorem 1.** Let 0 < k < 1. Every solution satisfies

```math
\limsup_{n\to\infty}\lvert\ln x_n\rvert\le\frac{2c}{(1-k)^2}.
```

**Theorem 2.** Let k > 1 and Θ = min(k, k/(k − 1)) > 1. Every solution with

```math
\max(\lvert\ln x_0\rvert,\lvert\ln x_{-1}\rvert)>\frac{(k+1)(k+2)\,c}{\Theta-1}
```

is unbounded.

**Notation.** For a real number s let s⁺ = max(s, 0) and s⁻ = max(−s, 0). So |s| = s⁺ + s⁻. If s is replaced by t, then s⁺ changes by at most |s − t|.

## 2. The equation in logarithms

Let $`X=\ln x_n`$ and $`Y=\ln x_{n-1}`$. By (1)

```math
\ln x_{n+1}=\ln(\alpha+e^{kX})-kY=k(X^+-Y)+\varepsilon,\qquad\varepsilon=\ln(\alpha+e^{kX})-kX^+ .
```

**Lemma 1.** |ε| ≤ c.

*Proof.* If X ≥ 0, then $`\varepsilon=\ln(1+\alpha e^{-kX})`$ lies between 0 and ln(1 + α). If X < 0, then $`\varepsilon=\ln(\alpha+e^{kX})`$ lies between ln α and ln(1 + α). ∎

So the state (X, Y) is mapped to F(X, Y) = T(X, Y) + (ε, 0), where ε depends on X, and

```math
T(X,Y)=\bigl(k(X^+-Y),\,X\bigr).
```

## 3. The function V

For real numbers X, Y let d(X, Y) be the distance from Y to the interval [0, X⁺]:

```math
d(X,Y)=Y^-+(Y-X^+)^+,\qquad V(X,Y)=\lvert X\rvert+d(X,Y).
```

**Lemma 2.**

1. V(X, Y) = X⁻ + Y⁻ + max(0, X, Y). So V(X, Y) = V(Y, X), and V(X, Y) ≥ |X| and V(X, Y) ≥ |Y|.
2. |V(X, Y) − V(X′, Y′)| ≤ |X − X′| + |Y − Y′|.
3. For W = X⁺ − Y we have d(X, W) = d(X, Y). So V(W, X) = V(X, Y), and |W| ≤ V(X, Y).

*Proof.* (1) max(0, X, Y) = max(X⁺, Y) = X⁺ + (Y − X⁺)⁺. Add X⁻ + Y⁻. The formula is symmetric in X and Y. V ≥ |X| holds because d ≥ 0, and V ≥ |Y| follows by symmetry.

(2) By the symmetry it is enough to change X only, with Y fixed. By (1), V is a continuous function of X made of straight pieces, X⁻ + max(X⁺, Y) + Y⁻. For X < 0 its slope is −1. For X > 0 its slope is 0 or 1. So V changes by at most |X − X′|.

(3) d(X, W) = W⁻ + (W − X⁺)⁺ = (Y − X⁺)⁺ + (−Y)⁺ = d(X, Y). So V(W, X) = V(X, W) = |X| + d(X, W) = V(X, Y). By (1) this is ≥ |W|. ∎

For k = 1, part (3) says that T does not change V. For other k we need the following.

**Lemma 3.** Let s = (X, Y).

- If 0 < k ≤ 1, then V(T(s)) ≤ (1 − k)|X| + kV(s).
- If k ≥ 1, then V(T(s)) ≥ V(s) + (k − 1)d(s).

*Proof.* Let W = X⁺ − Y. Then T(s) = (kW, X), and by symmetry V(T(s)) = V(X, kW) = |X| + d(X, kW). As a function of Z, d(X, Z) is the distance from Z to an interval that contains 0. So it is convex, and it is 0 at Z = 0. Hence d(X, kW) ≤ k d(X, W) for k ≤ 1, and d(X, kW) ≥ k d(X, W) for k ≥ 1. (For the second one write W as the mean of kW and 0 with weights 1/k and 1 − 1/k.) By Lemma 2 (3), d(X, W) = d(s). So V(T(s)) is at most (for k ≤ 1) or at least (for k ≥ 1) |X| + k d(s). Since d(s) = V(s) − |X|, this number is (1 − k)|X| + kV(s), and also V(s) + (k − 1)d(s). ∎

## 4. Proof of Theorem 1

Let 0 < k < 1, let s = (X, Y) be a state, and let v = V(s). By Lemma 3, Lemma 2 (2) and Lemma 1,

```math
V(F(s))\le(1-k)\lvert X\rvert+kv+c .\qquad(2)
```

The first coordinate of F(s) is kW + ε. By Lemma 2 (3) it has absolute value at most kv + c. Now use (2) for the state F(s) in the place of s, then (2) for s itself, and then |X| ≤ v:

```math
\begin{aligned}
V(F^2(s))&\le(1-k)(kv+c)+k\,V(F(s))+c\\
&\le(1-k)(kv+c)+k\bigl((1-k)\lvert X\rvert+kv+c\bigr)+c\\
&\le\bigl(2k(1-k)+k^2\bigr)v+\bigl((1-k)+k+1\bigr)c\\
&=k(2-k)\,v+2c .
\end{aligned}\qquad(3)
```

Let q = k(2 − k) = 1 − (1 − k)². Then 0 < q < 1. Let $`V_n`$ be the value of V at the state $`(\ln x_n,\ln x_{n-1})`$, and let L = 2c/(1 − q) = 2c/(1 − k)². By (3), $`V_{n+2}-L\le q\,(V_n-L)`$. So

```math
V_{n+2j}\le L+q^j\,\lvert V_n-L\rvert .
```

Use this for n = 0 and for n = 1. It follows that the limsup of $`V_n`$ is at most L. As $`\lvert\ln x_n\rvert\le V_n`$, Theorem 1 is proved. The same inequality shows that $`V_n`$ is bounded. So the solution stays between two positive numbers for all n. ∎

## 5. Proof of Theorem 2

Let k > 1.

**Lemma 4.** V(T³(s)) ≥ ΘV(s) for every state s, with Θ = min(k, k/(k − 1)).

*Proof.* Let s = (X, Y), T(s) = (X₁, X) and T²(s) = (X₂, X₁). So X₁ = k(X⁺ − Y) and X₂ = k(X₁⁺ − X). Let d₀, d₁, d₂ be the values of d at these three states. By Lemma 3, V does not decrease along T, and

```math
V(T^3(s))\ge V(s)+(k-1)(d_0+d_1+d_2).\qquad(4)
```

By the definition of d we have V(s) = |X| + d₀, d₁ = X⁻ + (X − X₁⁺)⁺ and d₂ ≥ X₁ − X₂⁺. In the first three cases we show d₀ + d₁ + d₂ ≥ V(s). Then (4) gives V(T³(s)) ≥ kV(s).

1. **X ≤ 0.** Then d₁ = |X|. So d₀ + d₁ = V(s).
2. **X > 0 and X₁ ≤ 0.** Then d₁ = X. So d₀ + d₁ = V(s).
3. **X > 0 and 0 < X₁ ≤ X.** From X₁ = k(X − Y) we get Y < X, and Y = X − X₁/k ≥ X − X/k > 0. So d₀ = 0 and V(s) = X. Further d₁ = X − X₁. Since X₂ = k(X₁ − X) ≤ 0, we have d₂ ≥ X₁. So d₁ + d₂ ≥ X = V(s).
4. **X₁ > X > 0 and Y < 0.** Then V(s) = X + |Y| and X₁ = k(X + |Y|) = kV(s). The second coordinate of T²(s) is X₁. So V(T³(s)) ≥ V(T²(s)) ≥ X₁ = kV(s).
5. **X₁ > X > 0 and Y ≥ 0.** As X₁ > 0, we have Y < X. So d₀ = 0 and V(s) = X. Let X₁ = X + e with e > 0. Then X₂ = ke > 0, so d₂ ≥ X₁ − X₂ = X − (k − 1)e, and also d₂ ≥ 0. As in case 4, V(T²(s)) ≥ X₁ = X + e. By Lemma 3, used for the state T²(s),

```math
V(T^3(s))\ \ge\ V(T^2(s))+(k-1)d_2\ \ge\ X+e+(k-1)\bigl(X-(k-1)e\bigr)^+ .
```

For 0 ≤ e ≤ X/(k − 1) the right side is a linear function of e. Its value is kX at the left end and X + X/(k − 1) = kX/(k − 1) at the right end. For larger e it is X + e, which is larger than the value at the right end. So it is always at least ΘX = ΘV(s). ∎

**From T to F.** Start at s = (X, Y). Let a₁, a₂, a₃ be the next three values under F, and X₁, X₂, X₃ the next three values under T. By Lemma 1,

```math
\begin{aligned}
\lvert a_1-X_1\rvert&\le c,\\
\lvert a_2-X_2\rvert&\le kc+c=(k+1)c,\\
\lvert a_3-X_3\rvert&\le k\bigl((k+1)c+c\bigr)+c=(k+1)^2c .
\end{aligned}
```

F³(s) = (a₃, a₂) and T³(s) = (X₃, X₂). By Lemma 2 (2) the values of V at these two states differ by at most (k + 1)²c + (k + 1)c = (k + 1)(k + 2)c. So by Lemma 4

```math
V(F^3(s))\ge\Theta\,V(s)-(k+1)(k+2)c .\qquad(5)
```

**End of the proof.** Let R = (k + 1)(k + 2)c/(Θ − 1). With $`V_n`$ as in Section 4, (5) says $`V_{n+3}-R\ge\Theta\,(V_n-R)`$. By assumption and Lemma 2 (1), $`V_0\ge\max(\lvert\ln x_0\rvert,\lvert\ln x_{-1}\rvert)>R`$. So $`V_{3j}\to\infty`$. By Lemma 2 (2), V(X, Y) ≤ |X| + |Y|, since V(0, 0) = 0. So the numbers $`\lvert\ln x_n\rvert`$ are unbounded.

Suppose that the solution is bounded, $`x_n\le M`$ for all n. Then some subsequence of $`x_n`$ tends to 0. But $`x_{n+2}\ge\alpha/x_n^k`$ by (1), so $`x_{n+2}`$ is unbounded along this subsequence, a contradiction. ∎

**The large value may come later.** Theorem 2 can be applied from any point of the solution on. So a solution is unbounded as soon as $`\lvert\ln x_n\rvert>R`$ for some n. In the example of the README (k = 2, α = 1) we have c = ln 2, Θ = 2 and R = 12 ln 2.

**The two factors cannot be improved for T.** For k < 1, V(T²(1, 0)) = k(2 − k) and V(1, 0) = 1. For 1 < k ≤ 2, V(T³(1, 1)) = k and V(1, 1) = 1. For k ≥ 2 and s = (1, (k − 2)/(k − 1)), V(T³(s)) = k/(k − 1) and V(s) = 1. This says nothing about the best bounds for the equation itself.

## 6. The conjectures

The source is E. Camouzis, Int. J. Difference Equ. 8 (2013), 135–178.

**Conjecture 1.7** (every solution is bounded for 0 < k ≤ 1). For k < 1 this is a part of Theorem 1. For k = 1, equation (1) is Lyness' equation, and the result is known (p. 166 of the paper). The quantity

```math
I(x,y)=(\alpha+x+y)\Bigl(1+\frac1x\Bigr)\Bigl(1+\frac1y\Bigr)
```

is the same for all pairs of neighbouring terms. Indeed, for z = (α + x)/y we have α + x + z = (α + x)(1 + 1/y) and 1 + 1/z = (α + x + y)/(α + x), so I(z, x) = I(x, y). As I(x, y) > x, every solution is bounded. ∎

**Conjecture 5.5** (there are unbounded solutions for every k > 1). This follows from Theorem 2, for every α > 0. For k = 2 and 0 < α < 1 it is Theorem 5.6 of the paper. ∎

**Conjecture 1.6** (for 0 < k ≤ 1/2 every solution of the general equation (1.1) is bounded). The paper proves this in 48 of the 49 special cases (p. 139). The remaining one is special case 25,

```math
x_{n+1}=\frac{\alpha+\beta x_n^k}{C x_{n-1}^k},\qquad\alpha,\beta,C>0 .
```

Put $`x_n=\lambda y_n`$ with λ = β/C. Then $`y_{n+1}=(\alpha'+y_n^k)/y_{n-1}^k`$ with $`\alpha'=\alpha/(\beta\lambda^k)`$. This is equation (1). The paper allows starting values 0 if all denominators are positive. Here every term is needed in the denominator two steps later, so no term can be 0. By Theorem 1 every solution is bounded. ∎ (For the other 48 cases we rely on the paper.)

## 7. A remark: k ≥ 4

This is Conjecture 1.3 of the paper. For special case 27 it was settled before by S. Stević, Discrete Dyn. Nat. Soc. 2007, Article 40963, as its abstract says. The argument here is elementary.

Let k ≥ 4, β, C > 0, α, γ, A ≥ 0, and

```math
x_{n+1}=\frac{\alpha+\beta x_n^k+\gamma x_{n-1}^k}{A+Cx_{n-1}^k}.
```

The five cases 27, 29, 35, 42 and 47 of the conjecture are of this form. Let m be a number with m > 1 and m ≥ (A + C)/β. **If $`x_{-1}\ge1`$ and $`x_0\ge m\,x_{-1}^2`$, then $`x_n\to\infty`$.**

*Proof.* Let y, x, z be three terms in a row with y ≥ 1 and x ≥ my². Then

```math
A+Cy^k\le(A+C)\,y^k\le m\beta y^k,\qquad\text{so}\qquad z\ \ge\ \frac{\beta x^k}{m\beta y^k}=\frac1m\Bigl(\frac xy\Bigr)^k .
```

As x/y ≥ my ≥ 1 and k ≥ 4,

```math
\Bigl(\frac xy\Bigr)^k\ge\frac{x^4}{y^4}=x^2\Bigl(\frac x{y^2}\Bigr)^2\ge m^2x^2 .
```

Hence z ≥ mx². Also x ≥ 1. So the next pair satisfies the condition again, and every term is at least m times the one before it. ∎
