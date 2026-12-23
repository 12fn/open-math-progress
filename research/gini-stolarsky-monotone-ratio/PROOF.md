# Proofs

The [README](README.md) has the question, the credits and the checking status. Nothing here is checked in Lean and no human expert has reviewed it. "The paper" is Hästö, JIPAM 3 (2002), no. 5, Article 71.

For x > 1, $`G_{s,t}`$ and $`E_{p,q}`$ are the means of x and 1 as in the README, with limits for p = q, s = t and for zero parameters. $`F\succeq H`$ means that F/H is increasing (weakly) on [1, ∞).

**Theorem 1.** Let s, t ≥ 0, not both 0, and let p, q be real numbers with p + q = 3(s + t). Then

```math
G_{s,t}\succeq E_{p,q}\quad\Longleftrightarrow\quad s^2+t^2-18st\le(p-q)^2 .
```

Three facts from the paper are used:

- *Theorem 1.1:* for nonnegative parameters, $`E_{s,t}\succeq E_{p,q}`$ if and only if s + t ≥ p + q and min{s, t} ≥ min{p, q}.
- *Lemma 5.1:* $`G_{s,t}\succeq G_{s+t,0}`$ for s, t ≥ 0.
- The relation $`\succeq`$ is transitive, and it does not change if all four parameters are multiplied by the same positive number.

## 1. Reduction to a power series

By the last fact we may take s + t = 1 and p + q = 3. By symmetry let

```math
d=s-t\in[0,1],\qquad e=p-q\ge0,\qquad D=d^2,\qquad E=e^2 .
```

Since 4st = 1 − D, the condition in Theorem 1 becomes **5D ≤ 4 + E.** If p, q ≥ 0, then e ≤ 3.

Put $`x=e^{2W}`$ with W > 0. From the definitions,

```math
2x(\log G)'-1=\frac{s\tanh sW-t\tanh tW}{s-t}=\frac{\sinh W+\frac1d\sinh dW}{\cosh W+\cosh dW}=:\Phi,
```

```math
2x(\log E)'-1=\frac{p\coth pW-q\coth qW}{p-q}=\frac{\sinh3W-\frac3e\sinh eW}{\cosh3W-\cosh eW}=:R .
```

So $`G\succeq E`$ means Φ ≥ R for all W > 0.

**Let e < 3.** Both denominators are positive. Multiply by them and use sinh W cosh 3W − cosh W sinh 3W = −sinh 2W. The claim becomes P(W) ≥ 0 for

```math
\begin{aligned}
P(W)=&-\sinh2W-\sinh W\cosh eW+\tfrac1d\sinh dW\,(\cosh3W-\cosh eW)\\
&-\sinh3W\cosh dW+\tfrac3e\sinh eW\,(\cosh W+\cosh dW).
\end{aligned}
```

P is an odd function. For odd n the coefficient of $`W^n/n!`$ is

```math
\begin{aligned}
a_n=&\ \tfrac12\left(\tfrac1d-1\right)(3+d)^n-\tfrac12\left(\tfrac1d+1\right)(3-d)^n-2^n\\
&+\left(\tfrac3{2e}-\tfrac12\right)(1+e)^n-\left(\tfrac3{2e}+\tfrac12\right)(1-e)^n
+\left(\tfrac3{2e}-\tfrac1{2d}\right)(d+e)^n-\left(\tfrac3{2e}+\tfrac1{2d}\right)(d-e)^n .
\end{aligned}
```

This is a polynomial in D and E, so d = 0 and e = 0 are included as limits. Expanding gives

```math
a_1=a_3=0,\qquad a_5=4\,(9-E)\,(4+E-5D).
```

**The condition is necessary.** Suppose 5D > 4 + E. As D ≤ 1, this gives E < 1. So $`a_5<0`$, and P(W) < 0 for small W. (This is the argument of Lemma 5.8 of the paper.)

## 2. The condition is sufficient: reduction to the boundary

Let 0 ≤ e ≤ 3 and 5D ≤ 4 + E. Among Stolarsky means with p + q = 3, Theorem 1.1 says that a smaller e gives a larger mean in the sense of $`\succeq`$. So by transitivity it is enough to treat, for the given d, the smallest e that the condition allows:

```math
e^2=\max(0,\,5D-4).
```

For d = 1 this is e = 1. Then the means are $`G_{1,0}`$ and $`E_{2,1}`$. Both are (x + 1)/2, and nothing is to be shown. **So let d < 1.** Then e < d, because E = 0 or E − D = 4(D − 1) < 0, and for d = 0 there is only the case e = 0 below. We show $`a_n\ge0`$ for all odd n ≥ 5. This gives P ≥ 0.

**A lower bound.** For 0 ≤ e < d < 1,

```math
a_n\ge B_n:=\tfrac12\left(\tfrac1d-1\right)(3+d)^n-\tfrac12\left(\tfrac1d+1\right)(3-d)^n-2^n .
```

*Proof.* We must show that the last four terms of $`a_n`$ have a sum that is not negative. Let 0 < c ≤ 1 and u = (1 − c)/(1 + c). Then 1 − u = 2c/(1 + c) ≥ c. So 3(1 − uⁿ) ≥ 3c ≥ c(1 + uⁿ), that is

```math
\tfrac3c\left[(1+c)^n-(1-c)^n\right]\ge(1+c)^n+(1-c)^n .
```

With c = e this is the claim for the two terms with 1 ± e. With c = e/d, after multiplication by $`d^{n-1}`$, it is the claim for the two terms with d ± e. For e = 0 the four terms have the sum $`3n-1+(3n-1)d^{n-1}>0`$. ∎

$`B_n`$ **is positive for n ≥ 7 and 2/√5 ≤ d ≤ 0.96.** The quotient $`B_n/(3-d)^n`$ increases with n, because 3 − d ≥ 2. So n = 7 is enough. The function (1/d − 1)(3 + d)⁷ decreases in d, because its logarithmic derivative is −1/(d(1 − d)) + 7/(3 + d) ≤ −4 + 7/3. The function (1/d + 1)(3 − d)⁷ decreases too. So for a ≤ d ≤ b

```math
B_7\ge\tfrac12\left(\tfrac1b-1\right)(3+b)^7-\tfrac12\left(\tfrac1a+1\right)(3-a)^7-128 .
```

This is larger than 200 on [0.894, 0.93] and larger than 20 on [0.93, 0.96]. As 0.894 < 2/√5, this covers the interval.

### Case 1: D ≤ 4/5, so e = 0

As a polynomial in D, $`a_n`$ has the coefficients

- $`(n-3)3^{n-1}+3n-1-2^n`$ for $`D^0`$, which is positive for n ≥ 5,
- $`\binom{n}{2i}3^{n-2i-1}\left(\frac{n-2i}{2i+1}-3\right)`$ for $`D^i`$ with 1 ≤ i ≤ (n − 3)/2,
- 0 for $`D^{(n-1)/2}`$.

The bracket decreases when i grows. So the coefficients change sign at most once, from + to −. By Descartes' rule $`a_n`$ has at most one zero D > 0, and it is positive before this zero. So it is enough to show $`a_n\ge0`$ at the end point D = 4/5. There $`a_5=0`$, and $`a_n\ge B_n>0`$ for n ≥ 7. (The bound $`B_n`$ was shown for e = 0 too.)

### Case 2: 4/5 < D < 1, so E = 5D − 4

Here $`a_5=0`$ and 0 < e < d. For d ≤ 0.96 and n ≥ 7 we have $`a_n\ge B_n>0`$. Let d > 0.96. Then e > 0.77. Read $`a_n`$ as a function f(y) of a real variable y = n. It is a sum of seven terms $`c\,\lambda^y`$ with the bases, in decreasing order,

| base | 3 + d | 3 − d | 2 | 1 + e | d + e | 1 − e and d − e |
|---|---|---|---|---|---|---|
| sign of c | + | − | − | + | + | − |

The order is right, because 3 − d > 2 > 1 + e > d + e > 1.7, and 1 − e and d − e are below 0.23. The signs of 1 + e and d + e are positive because e < d < 1. The two smallest bases have the same sign, so their order does not matter. The signs change three times. By Descartes' rule for sums of exponentials (Laguerre), f has at most three real zeros, counted with multiplicity. We know three: 1, 3 and 5. So f has no zero above 5, and its sign there is the sign of the term with the largest base, which is positive. Hence $`a_n>0`$ for n ≥ 7. ∎

This proves Theorem 1 for p, q ≥ 0. (For e = 3 the condition holds always, and the reduction to the boundary covers this case.)

## 3. Negative p or q

Let q < 0, so e > 3. The condition 5D ≤ 4 + E holds always, because D ≤ 1. We must show that the ratio is increasing. By Lemma 5.1 and transitivity it is enough to do this for $`G_{1,0}`$, that is for d = 1. Then Φ = tanh W. The denominator of R is now negative, and tanh W ≥ R becomes

```math
\sinh2W+\sinh W\cosh eW-\tfrac3e\cosh W\sinh eW\ \ge\ 0 .
```

For odd n the coefficient of $`W^n/n!`$ is

```math
2^n+\tfrac12\left[\left(1-\tfrac3e\right)(e+1)^n-\left(1+\tfrac3e\right)(e-1)^n\right].
```

As a function of real n this is a sum of three exponentials with bases e + 1 > e − 1 > 2 and signs +, −, +. So it has at most two real zeros. They are n = 1 and n = 3. So it is positive for n ≥ 5. ∎

## 4. The corollaries

**Corollary 2.** $`G_{s,t}\succeq E_{p,q}`$ holds for all real p, q with p + q = 3(s + t) if and only if $`9-4\sqrt5\le s/t\le9+4\sqrt5`$.

*Proof.* The condition of Theorem 1 is hardest for p = q. Then it is s² − 18st + t² ≤ 0. For t = 0 or s = 0 it fails. Otherwise s/t lies between the zeros $`9\pm\sqrt{80}`$ of z² − 18z + 1. ∎

**Corollary 3.** Let s + t = 1, p, q ≥ 0 and p + q ≤ 3. If $`\min(p,q)\le\frac12\bigl(3-\sqrt{\max(0,1-20st)}\bigr)`$, then $`G_{s,t}\succeq E_{p,q}`$.

*Proof.* Let q′ be the right-hand side and p′ = 3 − q′. Then q′ ≤ p′ and (p′ − q′)² = max(0, 1 − 20st). With s + t = 1 we have s² + t² − 18st = 1 − 20st. So Theorem 1 gives $`G_{s,t}\succeq E_{p',q'}`$. Theorem 1.1 of the paper gives $`E_{p',q'}\succeq E_{p,q}`$. ∎

*A remark on the route proposed in the paper.* Remark 5.10 proposes to combine Lemma 5.2 with Lemma 5.4. Lemma 5.4 is stated for 11/189 ≤ s/t ≤ 189/11, a constant chosen for the printed bound. As 11/189 = 0.0582 is larger than 9 − 4√5 = 0.0557, the lemma as it stands does not reach the corrected bound.

## 5. Remark 5.3, read as a statement in x

For s + t = 2 let, as in the paper, $`g_{s,t}(x)=x(\log G_{s,t})'(x)-1`$.

**Theorem 4.** Let 0 < d < 1. The function $`x\mapsto\partial g_{1+d,1-d}(x)/\partial d`$, x > 1, is negative up to one point and positive after it. For d = 1 it is negative everywhere.

*Proof.* We have $`g_{1+d,1-d}(x)=(\Phi-1)/2`$ with W = log x. So the sign is that of ∂Φ/∂d. With α = 1 + d and β = 1 − d, the numerator of ∂Φ/∂d, multiplied by 2d², is

```math
dW\,[\beta\cosh\alpha W+\alpha\cosh\beta W+2]-\sinh\alpha W+\sinh\beta W-\sinh2dW .
```

The coefficient of W is 0. For odd n ≥ 3 the coefficient of $`W^n/n!`$ is

```math
b_n=dn\,(\beta\alpha^{n-1}+\alpha\beta^{n-1})-\alpha^n+\beta^n-(2d)^n,\qquad b_3=-16d^3<0 .
```

*For d = 1* we have β = 0 and $`b_n=-2^{n+1}<0`$ for all n.

*For 0 < d < 1* we claim that $`r_n=b_n/\alpha^{n-1}`$ increases over the odd numbers n ≥ 5. As $`r_n`$ tends to infinity, the sequence $`b_3,b_5,b_7,\dots`$ then changes sign exactly once, from − to +. By Descartes' rule for power series the sum has exactly one zero W > 0 and changes there from − to +. This is the theorem.

*Proof of the claim.* Let ρ = β/α and σ = 2d/α < 1. Then

```math
r_n=dn\beta-\alpha+\rho^{n-1}(dn\alpha+\beta)-2d\,\sigma^{n-1} .
```

With $`1-\rho^2=4d/\alpha^2`$ one finds

```math
\frac{r_{n+2}-r_n}{2d\beta}=1+\rho^n-\frac{2\rho^{n-2}(dn\alpha+\beta)}{\alpha^3}+\frac{\sigma^{n-1}(1-\sigma^2)}{\beta}.
```

The last term is positive, and $`1+\rho^n\ge2\rho^{n/2}`$. So it is enough to show $`\rho^{2-n/2}\alpha^3\ge dn\alpha+\beta`$. Put z = 1/ρ ≥ 1. Then d = (z − 1)/(z + 1), α = 2z/(z + 1), β = 2/(z + 1), and the inequality becomes

```math
4z^{n/2}\ \ge\ n(z^2-1)+z+2+\frac1z .
```

*For n = 5:* both sides and their first derivatives agree at z = 1. The difference of the second derivatives is $`15\sqrt z-10-2/z^3\ge3`$.

*For larger n:* the derivative of the difference with respect to n is $`2z^{n/2}\log z-(z^2-1)`$. As log z ≥ 2(z − 1)/(z + 1) and $`4z^{5/2}\ge(z+1)^2`$ for z ≥ 1, it is not negative. ∎

*Numbers* (from the program): the change of sign is at x ≈ 31.06 for d = 0.01, at x ≈ 65.1 for d = 0.5 and at x ≈ 277 for d = 0.7. So for x = 100 the derivative is positive for d = 0.1 and 0.5 and negative for d = 0.7 and 0.9, and **the pattern in the variable d is not − or −|+.**
