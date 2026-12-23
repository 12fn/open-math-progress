# Proofs: the generalized harmonic mean can be symmetric without being the harmonic mean

## 1. Setting and result

The setting is that of Theorem 1 of Kahlig and Matkowski (2020). I is an interval in (0, ∞). We assume that it has more than one point. f: I → ℝ and g: I → (0, ∞) are functions such that

f, id − f, g and id/g are strictly increasing.

Here id is the function x ↦ x. The authors define

```math
A_f(x,y)=f(x)+y-f(y),\qquad G_g(x,y)=\frac{g(x)}{g(y)}\,y,\qquad
H_{f,g}(x,y)=g^{-1}\!\left(\frac{g(A_f(x,y))}{A_f(x,y)}\,G_g(x,y)\right).
```

A, G, H without index are the usual arithmetic, geometric and harmonic means.

**What "symmetric" means here.** By Remark 7 of the paper, H_{f,g} is symmetric if and only if

```math
(1)\qquad \frac{g(A_f(x,y))}{A_f(x,y)}\,\frac{g(x)}{g(y)}\,y=\frac{g(A_f(y,x))}{A_f(y,x)}\,\frac{g(y)}{g(x)}\,x\qquad(x,y\in I).
```

We use this equation as the definition. It has a meaning for all f, g as above. (In general the argument of g⁻¹ may lie outside the values of g. An example is I = [1, 100], g(x) = x^(1/10), f(x) = 0.99x: for x = 1, y = 99 the argument is about 33.8, but g ≤ 1.59. So part (i) of Theorem 1 of the paper, which speaks of H_{f,g} on all of I × I, needs a further condition. Condition (2) or (3) of that theorem is enough, so its parts (ii) to (iv) are not affected.)

**Theorem.** Let I, f, g be as above. No other regularity is assumed. Equation (1) holds for all x, y in I if and only if one of these two cases occurs:

- **(a)** f(x) = x/2 + const and g(x) = d√x with a constant d > 0. This is the classical case A_f = A, G_g = G, H_{f,g} = H.
- **(b)** There are constants c, d > 0 with I ⊂ [1/(3c), 1/c] and

```math
g(x)=d\,x\,e^{-cx},\qquad f(x)=\frac{\log x}{2c}-\frac x2+\text{const}.
```

In case (b) H_{f,g} is the quasi-arithmetic mean with the generator log x − cx. It is not H, and A_f ≠ A, G_g ≠ G.

It is even enough that (1) holds for all (x, y) in a neighbourhood of the diagonal of I × I.

**Corollary.** For a given interval I, the answer to Problem 1 is *yes* for all f and g if and only if sup I > 3 inf I.

*Proof of the corollary.* The answer on I is *no* exactly if case (b) occurs for some c. If I ⊂ [1/(3c), 1/c], then sup I ≤ 1/c ≤ 3 inf I. If sup I ≤ 3 inf I, then sup I is finite and c = 1/sup I works. (If inf I = 0 or sup I = ∞, then sup I > 3 inf I, and the answer is yes.) ∎

## 2. The two cases are symmetric

**Case (a).** A_f = A and G_g = G. The argument of g⁻¹ is d√(xy/A) = d√H, so H_{f,g} = H.

**Case (b).** *The hypotheses.* On (1/(3c), 1/c) the number 1/(cx) lies between 1 and 3. So

- f′(x) = (1/(cx) − 1)/2 > 0,
- (id − f)′(x) = (3 − 1/(cx))/2 > 0,
- (log g)′(x) = 1/x − c > 0,
- x/g(x) = e^(cx)/d increases.

The derivatives vanish at most at the ends, so the functions are strictly increasing on the closed interval too.

*The calculation.* We have

```math
A_f(x,y)=\frac{\log x-\log y}{2c}+\frac{3y-x}{2}
```

and g(t)/t = d e^(−ct). So the logarithm of the argument of g⁻¹ is

```math
\log d-c\,A_f(x,y)+\log x-cx+cy=\log d+\frac{\log x+\log y}{2}-\frac{c(x+y)}{2}.
```

That is, the argument is √(g(x)g(y)). It lies between g(x) and g(y), so H_{f,g} is defined everywhere, it is symmetric, and log g(H_{f,g}(x, y)) = (log g(x) + log g(y))/2.

*It is not H.* Put x = s + h, y = s − h with h → 0. The mean with the generator φ = log x − cx is s + (φ″(s)/φ′(s)) h²/2 + … = s − h²/(2s(1 − cs)) + …, and H = s − h²/s. The two terms agree only for cs = 1/2, so not on an interval. Also f′ = 1/2 only for cx = 1/2, so A_f ≠ A, and g is not d√x. ∎

**The conditions of the paper.** The function (x, y) ↦ √(g(x)g(y)) is strictly increasing in both variables. This is condition (3) in Theorem 1 of the paper. So parts (iii) and (iv) of that theorem apply: H_{f,g} is a strict mean, and G_g is invariant under the pair (H_{f,g}, A_f). If I ⊂ [1/(3c), 1/(2c)], then condition (2) of the paper holds as well, since t/g(t)² = e^(2ct)/(d²t) is nonincreasing for t ≤ 1/(2c). So the examples satisfy everything that the paper asks for.

**Why this family exists.** Put u = log(g/id). Then

log g(H_{f,g}(x, y)) = u(A_f(x, y)) + log g(x) − u(y).

If u is an affine function, u(t) = −ct + const, then u(A_f(x, y)) = −c f(x) − c(y − f(y)) + const splits into a function of x and a function of y. So the whole right side splits, and symmetry only asks that the two functions agree up to a constant. This is one equation, and it gives f. In the classical case u = −(log x)/2 + const is not affine. The theorem says that there is nothing else.

## 3. The two cases are the only ones

Now let (1) hold for all (x, y) in a neighbourhood U of the diagonal of I × I.

**Notation.** I° is the interior of I. Put m = id − f and

a = a(x, y) = f(x) + m(y), b = b(x, y) = m(x) + f(y).

Then a = A_f(x, y), b = A_f(y, x) and a + b = x + y. If x ≠ y, then a and b lie strictly between x and y, because f and m increase strictly. Put u = log(g/id) and w = 2u + log. The logarithm of (1) is

(1′) u(a) − u(b) = w(y) − w(x).

f and m are increasing with the sum id. So they are Lipschitz with constant 1. The function u decreases and u + log = log g increases. So |u(x) − u(y)| ≤ |log x − log y|, and u is locally Lipschitz. By a theorem of Lebesgue f and u are differentiable outside a null set N, which we take to be a Borel set. Put

p = u′, q = 2f′ − 1 outside N.

So f′ = (1 + q)/2, m′ = (1 − q)/2 and −1 ≤ q ≤ 1. On N we give p and q any bounded Borel values. We shall see that this choice does not matter, also if N is enlarged by a null set. All intervals V below are open, lie in I° and are so small that V × V ⊂ U.

### Step 1. First order relations

**At one point.** Let s ∉ N, x = s + h, y = s − h. Then a = s + q(s)h + o(h) and b = s − q(s)h + o(h). Divide (1′) by 2h and let h → 0:

pq = −2p − 1/s at s. So almost everywhere

```math
(\ast)\qquad p(x)=-\frac1{x\,(q(x)+2)},\qquad w'=2p+\frac1x=-pq .
```

So p < 0, and at a given x, p is an increasing function of q.

**At two points.** For almost all (x, y) ∈ V × V

```math
(2)\qquad
\begin{aligned}
p(a)\,(1+q(x))-p(b)\,(1-q(x))&=2p(x)q(x),\\
p(a)\,(1-q(y))-p(b)\,(1+q(y))&=-2p(y)q(y).
\end{aligned}
```

*Proof.* For the first equation we fix y and differentiate (1′) with respect to x. The right side has the derivative −w′(x) = p(x)q(x). If a, b, x ∉ N, the chain rule gives p(a)f′(x) − p(b)m′(x) on the left. This is the claim. Now consider the x with a(x, y) ∈ N. For them f(x) lies in the null set N − m(y). A Lipschitz function has the derivative 0 at almost every point of the preimage of a null set. So f′(x) = 0 for almost all these x. Then x ↦ u(a(x, y)) has the derivative 0 at x, because u is Lipschitz, and the factor 1 + q(x) = 2f′(x) of p(a) in (2) is 0. So (2) is right, whatever value p has on N. In the same way m′(x) = 0 for almost all x with b(x, y) ∈ N. For the second equation fix x and differentiate with respect to y. The sets are Borel sets, so "for each y and almost all x" gives "for almost all (x, y)" (Fubini). ∎

If q(x) + q(y) ≠ 0, we can solve (2):

```math
(3)\qquad
\begin{aligned}
p(a)&=\frac{q(x)(1+q(y))\,p(x)+q(y)(1-q(x))\,p(y)}{q(x)+q(y)},\\
p(b)&=\frac{q(x)(1-q(y))\,p(x)+q(y)(1+q(x))\,p(y)}{q(x)+q(y)}.
\end{aligned}
```

In both lines the two weights have the sum 1. If q(x) and q(y) are both positive or both negative, the weights are ≥ 0. **Then p(a) and p(b) lie between p(x) and p(y).** This is the key point of the proof.

### Step 2. A lemma on sets

|F| is the length (Lebesgue measure) of F.

**Lemma.** Let F ⊂ V be measurable with |F| > 0. Let q > 0 almost everywhere on F, or q < 0 almost everywhere on F. Suppose a(x, y) ∈ F for almost all (x, y) ∈ F × F. Then F is an interval, up to a null set.

*Proof.* Let q > 0 on F, so f′ > 1/2 almost everywhere on F. (If q < 0, then m′ > 1/2. Since a(x, y) = m(y) + f(x), we can exchange the roles of f and m.) Let D be the set of all points of V where F has density 1, and let E be the closure of D in V. F and D differ by a null set.

*(i) If x ∈ D and y ∈ E, then z = f(x) + m(y) ∈ D.* Let 0 < ε < 1/4, and let r be so small that B = (x − r, x + r) lies in V and |B∖F| ≤ 2εr. Put σ = r(1 − 2ε)/2. In each half of B the set F has at least the length r − 2εr, and f′ > 1/2 there. So the interval f(B) contains (f(x) − σ, f(x) + σ). Also |f(B∖F)| ≤ 2εr. Since y ∈ E, F has positive measure in every neighbourhood of y. So we find y′ ∈ F with |m(y′) − m(y)| ≤ εr such that a(x′, y′) ∈ F for almost all x′ ∈ F. Then f(F ∩ B) + m(y′) lies in F up to a null set. With z′ = f(x) + m(y′) we see: the part of (z′ − σ, z′ + σ) outside F has at most the length 2εr. Since |z − z′| ≤ εr, the part of (z − σ, z + σ) outside F has at most the length 3εr. The ratio 3εr/(2σ) = 3ε/(1 − 2ε) is as small as we like. So z ∈ D.

*(ii) E is an interval.* Otherwise there are s < t in E with no point of E between them. Then s < f(s) + m(t) < t. For s′ ∈ D close to s the point f(s′) + m(t) is still between s and t. By (i) it lies in D, a contradiction.

*(iii) Every interior point z of E lies in D.* Take x ∈ D close to z. We look for y with m(y) = z − f(x) = m(z) + (f(z) − f(x)). Since m is continuous and strictly increasing, there is such a y, and it is close to z if x is. So y ∈ E, and z = f(x) + m(y) ∈ D by (i).

So D and the interval E differ by at most two points. ∎

**Consequence.** Let F be as in the lemma, now an interval, and suppose that q > 0 almost everywhere on F, or q < 0 almost everywhere on F. If x and y are in F, then a lies between them, so a is in F for almost all such pairs. So by (3), for each number l the sets {p ≥ l} and {p ≤ l} in F satisfy the hypothesis of the lemma, if they are not null sets. So they are intervals up to null sets, and so is {p < l}, the union of the growing sets {p ≤ l − 1/n}. So {p ≥ l} and its complement in F are both intervals: {p ≥ l} is an initial or a final piece of F. Two proper pieces of different kinds cannot occur for l < l′, since {p ≥ l′} ⊂ {p ≥ l}. **So p agrees almost everywhere on F with a monotone function.**

### Step 3. One-sided limits

**Claim.** At each x₀ ∈ I°, p and q have a limit from the right and a limit from the left, if we ignore a null set.

*Proof.* We treat the right side. The left side is the same. Call L a cluster value if for every ε > 0 the set {|q − L| < ε} has positive measure in every interval (x₀, x₀ + r). Since −1 ≤ q ≤ 1, there is a cluster value, and if there is only one, it is the limit. If 0 is the only one, we are done. Suppose that there is a cluster value L > 0. Choose l₀ with

```math
-\frac1{2x_0}<l_0<-\frac1{x_0(L+2)} .
```

Let V = (x₀, x₀ + r) and F = {x ∈ V: p(x) ≥ l₀}. By (∗), on F we have q = −2 + 1/(x|p|) ≥ −2 + 1/(x|l₀|) almost everywhere. For x = x₀ the last expression is positive. So q > 0 on F if r is small. By (∗) again, F has positive measure in every neighbourhood of x₀, because L is a cluster value. By (3), p(a) ≥ l₀ for almost all (x, y) ∈ F × F, so a ∈ F. By Step 2, F is an interval up to a null set. Its left end is x₀. On this interval p is monotone up to a null set. So p has a limit at x₀ from the right, and by (∗) so has q.

If there is a cluster value L < 0, take −1/(x₀(L + 2)) < l₀ < −1/(2x₀) and F = {p ≤ l₀}, and argue in the same way. ∎

### Step 4. No jumps

**Claim.** After a change on a null set p and q are continuous on I°. So f and u are continuously differentiable on I°.

*Proof.* Let L and M be the limits of q at x₀ from the right and from the left. Suppose L ≠ M. The limits of p are P(L) and P(M), where P(t) = −1/(x₀(t + 2)), and P(L) ≠ P(M). We change p and q on a null set, so that they are limits without exceptions. This does not harm (2).

Take pairs (x, y) with x > x₀ > y, both close to x₀. For almost all of them (2) holds and a ≠ x₀ ≠ b. If a > x₀, then p(a) is close to P(L). If a < x₀, it is close to P(M). The same is true for b. Let such pairs tend to (x₀, x₀), always with the same sides for a and for b. In the limit (2) gives, after a short calculation:

| a | b | first equation of (2) | second equation of (2) |
|---|---|---|---|
| right | right | nothing | M (P(L) − P(M)) = 0 |
| left | left | L (P(L) − P(M)) = 0 | nothing |
| right | left | (1 − L)(P(L) − P(M)) = 0 | (1 − M)(P(L) − P(M)) = 0 |
| left | right | (1 + L)(P(L) − P(M)) = 0 | (1 + M)(P(L) − P(M)) = 0 |

The third row gives L = M = 1, and the fourth row L = M = −1. Both are impossible, since L ≠ M. So only the first two rows can occur, for almost all pairs close to (x₀, x₀). They ask for M = 0 and for L = 0. Not both are true, and if neither is true, then no row is possible, a contradiction. If M = 0, then only the first row occurs, so a, b > x₀ and x + y = a + b > 2x₀ for almost all these pairs. But there are pairs with x − x₀ < x₀ − y, and they form a set of positive measure. If L = 0, then x + y < 2x₀ for almost all pairs, which is false in the same way.

So L = M. A function which has at every point a limit up to null sets agrees almost everywhere with the function of these limits, and this is continuous. f and u are integrals of f′ = (1 + q)/2 and of p. So they are continuously differentiable. ∎

From now on p and q are continuous on I°, (∗) and (2) hold everywhere, and (3) holds wherever q(x) + q(y) ≠ 0.

### Step 5. Smoothness

**Claim.** f and u are infinitely often differentiable on the open set O = {x ∈ I°: 0 < |q(x)| < 1}.

*Proof.* Let x₀ ∈ O and let V be an open interval around x₀ on which q has one sign and |q| < 1. By Step 2 (its consequence), applied to F = V, p is monotone on V. Write F₁ = f′ = (1 + q)/2. On V it lies strictly between 0 and 1. By (∗) the right side of the first equation of (2) is −4p(x) − 2/x. Divide this equation by 2 and integrate over y in a closed interval Y ⊂ V with x₀ in its interior:

```math
(4)\qquad F_1\,(\Lambda_1+\Lambda_2)-\Lambda_2+|Y|\left(2p+\frac1x\right)=0,\qquad p=-\frac1{x(1+2F_1)},
```

where p and F₁ are taken at x, and

```math
\Lambda_1(x)=\int_Y p\bigl(f(x)+m(y)\bigr)\,dy,\qquad \Lambda_2(x)=\int_Y p\bigl(m(x)+f(y)\bigr)\,dy .
```

*(i) F₁ is a smooth function of x, Λ₁ and Λ₂.* The derivative of the left side of (4) with respect to F₁, with x, Λ₁, Λ₂ fixed, is Λ₁ + Λ₂ + 4|Y|/(x(1 + 2F₁)²). Take x = x₀, divide by |Y| and let Y shrink to x₀. Then Λ₁/|Y| and Λ₂/|Y| tend to p(x₀), and we get the limit

```math
2p(x_0)+\frac{4}{x_0(1+2F_1)^2}=\frac{2(1-2F_1)}{x_0(1+2F_1)^2}=-\frac{2q(x_0)}{x_0(1+2F_1(x_0))^2}\neq0 .
```

So we can choose Y so small that the derivative is not 0 at x₀. Keep this Y. By the implicit function theorem, and since F₁ is continuous, F₁(x) = Φ(x, Λ₁(x), Λ₂(x)) near x₀ with a smooth function Φ.

*(ii) F₁ is C¹ on O.* Substitute z = m(y), and write t = f(x). Then Λ₁ = ∫ p(t + z) ρ(z) dz over the interval m(Y), with ρ(z) = 1/m′(m⁻¹(z)). This is continuous, since m′ = 1 − F₁ > 0. The function p is continuous and monotone, say increasing (otherwise take −p). So there is a finite measure μ without point masses with p(β) − p(α) = μ((α, β]). For k > 0

```math
\frac1k\int_{m(Y)}\bigl(p(t+k+z)-p(t+z)\bigr)\rho(z)\,dz=\int\left(\frac1k\int_{[s-t-k,\;s-t)\,\cap\, m(Y)}\rho(z)\,dz\right)d\mu(s).
```

The inner bracket is bounded. For k → 0 it tends to ρ(s − t) if s − t is an interior point of m(Y), and to 0 if s − t is outside. The two points s where s − t is an end of m(Y) have μ-measure 0. So the derivative of Λ₁ with respect to t is ∫ρ(s − t) dμ(s) over t + m(Y). (For k < 0 the same is true.) It depends continuously on t, by the same argument. Since t = f(x) is C¹, Λ₁ is C¹ in x. In the same way Λ₂ is C¹: exchange f and m, and use f′ = F₁ > 0. By (i), F₁ is C¹ near x₀.

*(iii) If F₁ is C^k on O with k ≥ 1, then it is C^(k+1) on O.* Now p and ρ are C^k, and f is C^(k+1). With m(Y) = [α, β], integration by parts gives

```math
\frac{d\Lambda_1}{dt}=\int_\alpha^\beta p'(t+z)\rho(z)\,dz=p(t+\beta)\rho(\beta)-p(t+\alpha)\rho(\alpha)-\int_\alpha^\beta p(t+z)\rho'(z)\,dz .
```

This is C^k in t. So Λ₁ is C^(k+1) in t and in x, and so is Λ₂. By (i), F₁ is C^(k+1) near x₀. ∎

### Step 6. The solutions on one piece

Let J be a component of O. So J is an open interval, q has one sign on J, and all functions are smooth there.

**Claim.** There is a constant c > 0 with p = −c and q = −2 + 1/(cx) on J. In particular q is strictly decreasing on J.

*Proof.* **The equations.** Put x = s + h and y = s − h in (1′). Then a = s + K and b = s − K with

K = f(s + h) − f(s − h) − h = qh + q″h³/6 + q⁗h⁵/120 + …

(values at s). In u(s + K) − u(s − K) = w(s − h) − w(s + h) the coefficients of h³ and h⁵ give, with w′ = −pq,

- pq″ + p″q³ = (pq)″,
- pq⁗ + 10p″q²q″ + p⁗q⁵ = (pq)⁗.

Written out:

- (5) p″(q³ − q) = 2p′q′,
- (6) p⁗(q⁵ − q) + 10p″q²q″ − 4p‴q′ − 6p″q″ − 4p′q‴ = 0.

By (5) the derivative of p′q²/(1 − q²) is 0. So p′ = C(1 − q²)/q² on J with a constant C.

**If C = 0,** then p is constant. It is negative, so p = −c with c > 0, and (∗) gives q = −2 + 1/(cx). This is the claim.

**Suppose C ≠ 0.** We show that this is impossible. Put p′ = C(q⁻² − 1) into (6), divide by C and multiply by −q³/2. All terms with p disappear, and we get an equation for q alone:

(7) (1 − q²)² q q‴ + (1 − q²)(9q² − 1) q′q″ + 12q³q′³ = 0.

(The terms with q‴ are −2(q² − q⁻²) − 4(q⁻² − 1) = −2(1 − q²)²/q², those with q′q″ are 18q − 20q⁻¹ + 2q⁻³ = 2(9q² − 1)(q² − 1)/q³, and those with q′³ are −24.)

*q is not constant on J.* Otherwise p′ = C(1 − q²)/q² would be constant, but p′ = 1/(x²(q + 2)) is not. So there is a smaller interval on which q′ ≠ 0. We work there.

*Equation (7) can be solved.* Use q as the variable, and let z(q) = q′²/2. Then q″ = z_q and q‴ = q′ z_qq. After division by q′, (7) becomes linear:

q(1 − q²)² z_qq + (1 − q²)(9q² − 1) z_q + 24q³ z = 0.

Now let ς = q² be the variable. Then z_q = 2q z_ς and z_qq = 4q² z_ςς + 2z_ς. After division by 4q³ we get

(ς − 1)² z_ςς − 4(ς − 1) z_ς + 6z = 0.

This is an equation of Euler's type. (ς − 1)^n is a solution if n(n − 1) − 4n + 6 = (n − 2)(n − 3) = 0. So z is a combination of (1 − ς)² and (1 − ς)³. Hence there are constants A and B (new letters, no longer means) with

```math
q'^2=(1-q^2)^2\,(A+Bq^2),\qquad A+Bq^2>0 .
```

*The condition* (∗). Differentiate x = −1/(p(q + 2)) with respect to x and multiply by p²(q + 2)²:

(8) p²(q + 2)² = p′(q + 2) + pq′.

We now write p as a function of q, using dp/dq = p′/q′. Then (8) becomes an identity in q on an interval. In each of three cases we find a contradiction.

- **A ≠ 0 and B ≠ 0.** Let R = √(A + Bq²) and q′ = σ(1 − q²)R with σ = ±1. Then dp/dq = σC/(q²R). Since the derivative of R/q is −A/(q²R), we get p = eR/q + D with constants D and e = −σC/A ≠ 0. Multiply (8) by q²:

  (eR + Dq)²(q + 2)² = C(1 − q²)(q + 2) + σq(1 − q²)R(eR + Dq).

  A + Bq² is not the square of a polynomial, so R is not a rational function. So the terms with an odd power of R and the others must agree separately, as polynomials in q (after R² = A + Bq²). The odd ones give 2eDq(q + 2)² = σDq²(1 − q²). At q = 1 this is 18eD = 0, so D = 0. What remains is

  e²(A + Bq²)(q + 2)² = C(1 − q²)(q + 2) + σeq(1 − q²)(A + Bq²).

  At q = 1 it gives A + B = 0. At q = −2 it gives 0 = 6σe(A + 4B), so A + 4B = 0. Hence A = B = 0, a contradiction.

- **B = 0.** Then A > 0 and q′ = β(1 − q²) with a constant β ≠ 0. So dp/dq = C/(βq²) and p = e/q + D with e = −C/β ≠ 0. Multiply (8) by q²:

  (e + Dq)²(q + 2)² = C(1 − q²)(q + 2) + βq(1 − q²)(e + Dq).

  At q = 1 we get e + D = 0, and at q = −1 we get e − D = 0. So e = 0, a contradiction.

- **A = 0.** Then B > 0 and q′ = βq(1 − q²) with a constant β ≠ 0. So dp/dq = C/(βq³) and p = e/q² + D with e = −C/(2β) ≠ 0. Multiply (8) by q⁴:

  (e + Dq²)²(q + 2)² = Cq²(1 − q²)(q + 2) + βq³(1 − q²)(e + Dq²).

  At q = 0 we get 4e² = 0, a contradiction.

So C = 0. ∎

(The polynomial identities hold for all q, because they hold on an interval. So we may insert values like 1 or −2, which q does not take on J.)

### Step 7. Putting the pieces together

**|q| < 1 on I°.** The closed set {|q| = 1} contains no interval, because f and id − f increase strictly. Suppose q(x₁) = 1 with x₁ ∈ I°. Then there is y < x₁, close to x₁, with q > 0 on [y, x₁] and q(y) < 1. The component J of O that contains y has a right end r ≤ x₁, and q(r) is 0 or ±1. Since q(r) > 0, q(r) = 1. But on J q is smaller than 1 and decreasing, so q(r) < 1, a contradiction. If q(x₁) = −1, take y > x₁ close to x₁ with q < 0 on [x₁, y] and q(y) > −1. The component of y has a left end r ≥ x₁ with q(r) = −1. But q decreases there, so q(r) > q(y) > −1, a contradiction.

**The zeros of q.** Let Z = {x ∈ I°: q(x) = 0}.

*If Z = I°,* then f′ = 1/2, and p = −1/(2x) by (∗). So f = x/2 + const, u = −(log x)/2 + const and g = d√x on I°, and by continuity on I. This is case (a).

*Otherwise* let J be a component of I°∖Z. It is a component of O, so q decreases strictly on J. If q > 0 on J, the left end of J cannot be a zero of q, so it is inf I. If q < 0 on J, the right end of J is sup I. So there is at most one component of each kind, and Z is empty, or one point, or an interval between them.

*Z is not an interval of positive length.* Suppose it is, and suppose first that there is a component J with q > 0. Let z₁ be its right end, the left end of Z. By Step 6, p = −c on J, and by continuity c = 1/(2z₁). On Z, p(t) = −1/(2t) > −c for t > z₁. Take x < z₁ < y close to z₁ with y ∈ Z. In (3) we have q(y) = 0 and q(x) ≠ 0, so p(a) = p(b) = p(x) = −c. The points a, b lie between x and y, so in J ∪ Z, and there p = −c is true only up to z₁. So a, b ≤ z₁ and x + y = a + b ≤ 2z₁. This is false if y − z₁ > z₁ − x. If there is only a component with q < 0, let z₂ be its left end. In the same way we get x + y ≥ 2z₂ for all y < z₂ < x close to z₂ with y ∈ Z, and this is false too.

*So Z is empty or one point.* If Z is empty, then O = I° is one component. If Z = {z}, then on both sides p is constant, and by continuity both constants are p(z) = −1/(2z). In both cases there is one constant c > 0 with p = −c and q = −2 + 1/(cx) on I°.

Hence u = −cx + const and f′ = (1 + q)/2 = 1/(2cx) − 1/2 on I°. This gives the formulas of case (b). They hold on all of I, since f and g are continuous. Finally |q| ≤ 1 means 1 ≤ 1/(cx) ≤ 3, so I ⊂ [1/(3c), 1/c]. ∎

## 4. Remarks

**If f and g are five times continuously differentiable,** Steps 2 to 5 are not needed. Relation (∗) and equations (2) and (3) follow by differentiation, and the proof consists of Steps 6 and 7.

**A second way through Step 6.** The case C ≠ 0 can also be excluded by elimination. Put Y = Cx²(q + 2)(q² − 1)/q² and T = x·d/dx. From (∗) and p′ = C(1 − q²)/q² we get

- Tq = −(q + 2)(1 + Y),
- TY = Y(2 − (1 + Y)(1 + 2(q + 2)/(q(q² − 1)))).

Put this into x³·(7). The result is −(2(q + 2)/q)·S(Y, q) = 0 with the cubic polynomial

```math
\begin{aligned}
S={}&6(q^2-1)^2(q+4)\,Y^3+(3q^6+36q^5+73q^4-34q^3-96q^2+14q+40)\,Y^2\\
&+(3q^6+36q^5+79q^4+2q^3-48q^2+2q+16)\,Y+2q\,(3q^4+14q^3+10q^2+q-1).
\end{aligned}
```

So S = 0 and q(q² − 1)·TS = 0 on J. The resultant of these two polynomials with respect to Y is a polynomial in q which vanishes on J. It is not zero at q = 2 (exact calculation in [check.py](check.py)). So q takes only finitely many values on J and is constant, a contradiction as before. The program confirms both ways.

**"Strictly" is needed.** If id − f may be constant, there is a very simple example on every interval: f(x) = x and g(x) = x^(2/3). Then A_f(x, y) = x, the argument of g⁻¹ is (xy)^(1/3), and H_{f,g}(x, y) = √(xy) = G. This is not an answer to Problem 1, because Theorem 1 of the paper asks for strict monotonicity. It only shows that in Proposition 4 of the paper, with t = 2/3, the word "increasing" has to be read as "strictly increasing". We did not classify the functions that are only weakly increasing.
