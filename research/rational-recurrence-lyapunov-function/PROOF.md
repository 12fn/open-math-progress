# Proof: one Lyapunov function for six rational recurrences

## 1. The statement

Let α, B > 0 and γ, A, C ≥ 0 with A + γ > 0. We study

```math
x_{n+1}=\frac{\alpha+\gamma x_{n-1}}{A+Bx_nx_{n-1}+Cx_{n-1}},\qquad n=0,1,2,\dots\qquad(1)
```

If $`x_{-1},x_0>0`$, then all denominators and all terms are positive. Such a solution is called positive. We write Q for the set of all pairs (x, y) with x, y > 0, and

```math
T(x,y)=(z,x),\qquad z=\frac{\alpha+\gamma y}{A+Bxy+Cy}.\qquad(2)
```

So T maps $`(x_n,x_{n-1})`$ to $`(x_{n+1},x_n)`$. It is a continuous map from Q to Q.

**Equilibrium.** A number u > 0 is an equilibrium of (1) if and only if u(A + Bu² + Cu) = α + γu, that is,

```math
Bu^2+Cu+(A-\gamma)-\frac\alpha u=0 .
```

The left side is strictly increasing in u, since B, α > 0 and C ≥ 0. It goes from −∞ to +∞. **So there is exactly one positive equilibrium.** We call it $`\bar x`$ and put $`e=(\bar x,\bar x)`$.

**Theorem.** Every positive solution of (1) converges to $`\bar x`$. The point e is stable, so $`\bar x`$ is globally asymptotically stable on Q.

**Corollary.** Conjectures 4.3, 7.1 and 14.1 of Amleh, Camouzis and Ladas, *On the dynamics of a rational difference equation, Part 2*, Int. J. Difference Equ. 3 (2008), 195–225, are true for all positive values of their parameters.

*Proof of the corollary.* The three equations are special cases of (1):

| Conjecture | equation | A | B | C | γ |
|---|---|---|---|---|---|
| 4.3 | $`x_{n+1}=(\alpha+x_{n-1})/((1+Bx_n)x_{n-1})`$ | 0 | B | 1 | 1 |
| 7.1 | $`x_{n+1}=\alpha/(1+x_nx_{n-1}+Cx_{n-1})`$ | 1 | 1 | C | 0 |
| 14.1 | $`x_{n+1}=(\alpha+\gamma x_{n-1})/(1+Bx_nx_{n-1}+x_{n-1})`$ | 1 | B | 1 | γ |

In all three α, B > 0 and A + γ > 0.

The paper allows starting values $`x_{-1},x_0\ge0`$, if all denominators are positive. As α > 0, the numerator of (1) is then positive, and so $`x_1>0`$ and $`x_2>0`$. From there on the solution is a positive one, and the theorem applies. (In the equation of Conjecture 4.3 the denominators are positive only if $`x_{-1},x_0>0`$.) ∎

## 2. The function V and its change in one step

For (x, y) in Q let

```math
V(x,y)=Bxy+C(x+y)+\alpha\Bigl(\frac1x+\frac1y\Bigr)+(A-\gamma)\ln(xy).
```

**Lemma 1.** Let (x, y) be in Q, let z be as in (2) and t = z/y. Then

```math
V(z,x)-V(x,y)=A\,(1-t+\ln t)+\gamma\Bigl(1-\frac1t-\ln t\Bigr).\qquad(3)
```

*Proof.* The terms with x alone cancel. So

```math
V(z,x)-V(x,y)=Bx(z-y)+C(z-y)+\alpha\Bigl(\frac1z-\frac1y\Bigr)+(A-\gamma)\ln\frac zy .\qquad(4)
```

By (2) we have z(A + Bxy + Cy) = α + γy, that is, Az + Bxyz + Cyz = α + γy. Multiply this by (z − y)/(yz):

```math
A\,\frac{z-y}y+Bx(z-y)+C(z-y)=\alpha\Bigl(\frac1y-\frac1z\Bigr)+\gamma\Bigl(1-\frac yz\Bigr).
```

Hence

```math
Bx(z-y)+C(z-y)+\alpha\Bigl(\frac1z-\frac1y\Bigr)=A(1-t)+\gamma\Bigl(1-\frac1t\Bigr).
```

Put this into (4). ∎

**Lemma 2.** V(T(x, y)) ≤ V(x, y) on Q, with equality if and only if z = y.

*Proof.* For s > 0 we have ln s ≤ s − 1, with equality only for s = 1. With s = t this says 1 − t + ln t ≤ 0. With s = 1/t it says 1 − 1/t − ln t ≤ 0. In both cases equality holds only for t = 1. As A, γ ≥ 0 and at least one of them is positive, (3) is ≤ 0, and it is 0 only for t = 1. ∎

## 3. V keeps solutions away from 0 and from infinity

**Lemma 3.** For every real c the set {V ≤ c} is a compact subset of Q.

*Proof.* Let D = |A − γ| and s = xy. The arithmetic and geometric mean give $`1/x+1/y\ge2/\sqrt s`$. As C(x + y) ≥ 0,

```math
V(x,y)\ \ge\ Bs+\frac{2\alpha}{\sqrt s}-D\,\lvert\ln s\rvert .
```

The right side tends to ∞ for s → 0, because of α > 0, and for s → ∞, because of B > 0. So there are numbers $`0<s_1\le s_2`$, which depend only on c, with $`s_1\le xy\le s_2`$ for all points of {V ≤ c}. For these points

```math
\alpha\Bigl(\frac1x+\frac1y\Bigr)\ \le\ V(x,y)+D\,\lvert\ln s\rvert\ \le\ c+D\max(\lvert\ln s_1\rvert,\lvert\ln s_2\rvert).
```

So there is an ε > 0 with x, y ≥ ε. Then x = s/y ≤ $`s_2/\varepsilon`$, and the same holds for y. Hence {V ≤ c} lies in a closed square inside Q. It is closed, because V is continuous. ∎

## 4. Every positive solution converges

**Lemma 4.** Let (x, y) be a point of Q with V(T(x, y)) = V(x, y) and V(T²(x, y)) = V(T(x, y)). Then (x, y) = e.

*Proof.* By Lemma 2 the first equation gives z = y, so T(x, y) = (y, x). Now apply Lemma 2 to the point (y, x). The second equation says that the next term is x. In terms of the recurrence, the solution runs …, y, x, y, x, … So (2) holds with z = y, and it also holds with x and y exchanged:

```math
y\,(A+Bxy+Cy)=\alpha+\gamma y,\qquad x\,(A+Bxy+Cx)=\alpha+\gamma x .\qquad(5)
```

Put K = A + Bxy − γ. This is the same number in both equations. So x and y are both positive roots of

```math
Cr^2+Kr-\alpha=0 .
```

This equation has only one positive root. For C > 0 the product of the two roots is −α/C < 0. For C = 0 the equation is Kr = α, with α > 0, and has at most one root. Therefore x = y. Then (5) says that x is an equilibrium, so x = y = $`\bar x`$. ∎

*Remark on the correction.* In the notes behind this page the equations (5) were printed with the wrong letter in two places: y(A + Bxy + Cx) = α + γx and the same with x and y exchanged. The correct equations have the same letter on the left, in the term with C and in the term with γ, because $`x_{n+1}`$ is equal to $`x_{n-1}`$ here. Their difference is

```math
(x-y)\bigl(A+Bxy+C(x+y)-\gamma\bigr)=0 .
```

The second factor contains −γ, so one does not see at once that it is positive. (It is: by the second equation in (5) it is equal to α/x + Cy.) The quadratic equation gives x = y directly.

**Proof of convergence.** Let $`P_0`$ be in Q and $`P_n=T^n(P_0)`$. By Lemma 2 the numbers $`V(P_n)`$ do not increase. So all $`P_n`$ lie in the compact set {V ≤ V($`P_0`$)}, on which V is bounded from below. Hence $`V(P_n)`$ converges to a number v.

Let L be any limit of a subsequence, $`P_{n_k}\to L`$. Then L is in Q by Lemma 3. As T and V are continuous,

```math
V(L)=\lim V(P_{n_k})=v,\quad V(T(L))=\lim V(P_{n_k+1})=v,\quad V(T^2(L))=\lim V(P_{n_k+2})=v .
```

By Lemma 4, L = e. So the sequence $`P_n`$ lies in a compact set, and e is its only limit point. Therefore $`P_n\to e`$, that is, $`x_n\to\bar x`$. ∎

## 5. Stability

**V has its only smallest value at e.** Let P be in Q. As $`T^n(P)\to e`$ and V does not increase along the way, V(P) ≥ V(e). If V(P) = V(e), then V(P) ≥ V(T(P)) ≥ V(T²(P)) ≥ V(e) shows that all four are equal, and Lemma 4 gives P = e.

**e is stable.** Let U be an open neighbourhood of e in Q. The sets $`S_k=\{V\le V(e)+1/k\}`$, k = 1, 2, …, are compact, each contains the next one, and their intersection is {e}. So $`S_k`$ is contained in U for some k. (Otherwise the sets $`S_k\setminus U`$ would be compact, nested and not empty, and would have a common point different from e.) By Lemma 2, T maps $`S_k`$ into itself. And $`S_k`$ contains a neighbourhood of e, because V is continuous. So every solution that starts in this neighbourhood stays in U. Together with Section 4 this is global asymptotic stability. ∎

## 6. Which equations are covered

After division by constants and a change of scale, the equations (1) with α, B > 0 are the following ones of the 30 equations in the paper. The middle column says which of A, C, γ are positive.

| equation | A, C, γ | the convergence is due to |
|---|---|---|
| #1 | A | Kulenović and Mehuljić 2012, who mention an earlier proof |
| #9 | γ | Amleh, Camouzis and Ladas 2008, Part 1, Theorem 10.1 |
| #14 | A, γ | Kulenović and Mehuljić 2012 |
| #15 | C, γ | this page (partly known) |
| #18 | A, C | this page (partly known) |
| #25 | A, C, γ | this page (partly known) |

**The condition A + γ > 0 is needed.** For A = γ = 0 formula (3) says that V is constant along every solution. By Section 3, whose proof does not use A + γ > 0, every solution stays in a compact subset of Q. So the limit of a convergent solution is positive, and it is an equilibrium. The solution then tends to e, and V = V(e) at all its points. But the function $`V=Bxy+C(x+y)+\alpha(1/x+1/y)`$ has its strict minimum at e, as Section 7 shows. So no solution converges, except the constant one. For C > 0 this is equation #2 of the paper, up to scale, and V is the invariant given there. For #2 the result is Theorem 1.5 of Kulenović and Mehuljić (2012). For C = 0 the equation is $`x_{n+1}=\alpha/(Bx_nx_{n-1})`$. Then $`x_{n+1}x_nx_{n-1}=\alpha/B`$, and every solution repeats after three steps.

**The condition α > 0 cannot simply be dropped.** For α = 0, γ = 2, A = B = 1 and C = 0 the positive solution 2, 1/2, 2, 1/2, … of (1) has period two.

**For B = 0** the terms with even and with odd numbers follow the same equation in one variable, $`x_{n+1}=(\alpha+\gamma x_{n-1})/(A+Cx_{n-1})`$, independently of each other. This case is not treated here.

## 7. The minimum of V for A = γ = 0

Let A = γ = 0. For given s = xy we have $`x+y\ge2\sqrt s`$ and $`1/x+1/y=(x+y)/s\ge2/\sqrt s`$, both with equality only for x = y. With $`r=\sqrt s`$ this gives V(x, y) ≥ g(r) with g(r) = Br² + 2Cr + 2α/r. The derivative is

```math
g'(r)=\frac2r\Bigl(Br^2+Cr-\frac\alpha r\Bigr).
```

By Section 1 the bracket is negative for r < $`\bar x`$ and positive for r > $`\bar x`$. So g has its strict minimum at $`\bar x`$, and V has its strict minimum at e.

## 8. An example

Let α = 12 and γ = A = B = C = 1, in Conjecture 14.1. The logarithm in V has the coefficient 0, and (3) becomes

```math
V(z,x)-V(x,y)=2-t-\frac1t=-\frac{(t-1)^2}t .
```

The equilibrium is 2, since 2(1 + 4 + 2) = 14 = 12 + 2. From $`x_{-1}=3`$, $`x_0=2`$ one gets

| n | $`x_n`$ | $`t=x_n/x_{n-2}`$ | $`V(x_n,x_{n-1})`$ |
|---|---|---|---|
| 0 | 2 | | 21 |
| 1 | 3/2 | 1/2 | 21 − 1/2 = 41/2 |
| 2 | 7/3 | 7/6 | 41/2 − 1/42 = 430/21 |
| 3 | 9/4 | 3/2 | 430/21 − 1/6 = 853/42 |

and V(2, 2) = 20. The result of Anisimova and Bula for this equation needs (αB − 1 − γ)² − 4B(1 + γ) < 0. Here the left side is 100 − 8 = 92.
