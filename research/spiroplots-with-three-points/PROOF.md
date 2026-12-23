# Proofs: spiroplots with three points

## 1. Setting

We use complex numbers for the points of the plane. A step (p, q, α) turns the points $`v_p`$ and $`v_q`$ by the angle α about their midpoint. The steps of a round, r of them, are repeated in the same order. After each step the new places of the two moved points are plotted. S is the sum of the r angles.

A step does not change $`v_p+v_q`$. So the centre of mass is fixed, and we put it at 0. Then the state $`(v_1,v_2,v_3)`$ lies in the two-dimensional complex space

```math
W=\{v\in\mathbb C^3:\ v_1+v_2+v_3=0\}.
```

**Lemma 1.** A step with the angle α is a unitary linear map of W with determinant $`e^{i\alpha}`$.

*Proof.* The step fixes $`v_p+v_q`$ and the third point, and multiplies $`v_p-v_q`$ by $`e^{i\alpha}`$. So on ℂ³ it is the map $`1+(e^{i\alpha}-1)\Pi`$, where Π is the orthogonal projection onto the line of $`d=(e_p-e_q)/\sqrt2`$. The vector d lies in W. So the map keeps W, multiplies d by $`e^{i\alpha}`$ and fixes the vectors of W orthogonal to d. ∎

Fix j ∈ {1, …, r}. Let $`U_j`$ be the product of the first j steps and M the product of all r steps. After t full rounds and j more steps the state is $`U_jM^tv`$, where v is the start. By Lemma 1 the map M is unitary with determinant $`e^{iS}`$. So W is the orthogonal sum of two eigenlines, with eigenvalues $`\lambda_1,\lambda_2`$ of modulus 1 (if $`\lambda_1=\lambda_2`$, take any two orthogonal lines), and

```math
\lambda_1\lambda_2=e^{iS}.
```

Write v = v′ + v″ with v′, v″ in the two eigenlines. Then

```math
U_jM^tv=\lambda_1^t\,U_jv'+\lambda_2^t\,U_jv''.\qquad(1)
```

So the places of a fixed point after step j of the rounds t = 0, 1, 2, … are

```math
z_t=A\lambda_1^t+B\lambda_2^t,\qquad(2)
```

where A and B are the entries of $`U_jv'`$ and $`U_jv''`$ that belong to this point. There are 2r such sequences, one for each step and each of its two points. Together they contain all plotted points. The start itself adds at most three points. For a point that moves, (2) covers the start too: take the sequence of its last step in the round, and t = −1. A point that never moves stays where it is.

For m points instead of three everything is the same with a space W of dimension m − 1, and (2) becomes a sum of m − 1 terms.

**Lemma 2.** Let v′ ≠ 0 and v″ ≠ 0. Then after every step at least one of the two moved points has A ≠ 0 and B ≠ 0.

*Proof.* Let x = $`U_jv'`$ and y = $`U_jv''`$. They are not 0, orthogonal, and in W. Let p and q be the moved points and k the third one. Suppose $`x_py_p=0`$ and $`x_qy_q=0`$. If $`x_p=x_q=0`$, then x = 0, as the sum is 0. This is impossible, and so is $`y_p=y_q=0`$. So, after exchanging p and q if necessary, $`x_p=0`$ and $`y_q=0`$. Then $`x_q=-x_k\ne0`$ and $`y_p=-y_k\ne0`$, and the inner product of x and y is $`x_k\overline{y_k}\ne0`$. This is a contradiction. ∎

If v′ = 0 or v″ = 0, then every sequence (2) has the form $`C\lambda^t`$ and lies on one circle around 0 (or is 0).

## 2. Rational sum

**Theorem 1.** Let S be a rational number of degrees, and N the denominator of S/360 in lowest terms. Then every sequence (2) lies on at most N ellipses centred at 0, which are turned copies of each other. If A ≠ 0 and B ≠ 0, there are exactly N of them, and they are different. (Ellipses may be circles or segments.)

*Proof.* Let $`\delta=e^{iS/2}`$ and $`\mu=\lambda_1/\delta`$. Then |μ| = 1, $`\lambda_1=\delta\mu`$ and $`\lambda_2=\delta\mu^{-1}`$, so

```math
z_t=\delta^t(A\mu^t+B\mu^{-t})\in\delta^tE,\qquad E=\{Aw+B/w:\ |w|=1\}.
```

E is an ellipse centred at 0: the map $`w\mapsto Aw+B\overline w`$ is real linear, and E is the image of the unit circle. As E = −E, the set $`\delta^tE`$ depends only on $`\delta^{2t}=e^{iSt}`$, and this number takes exactly N values.

Let A ≠ 0 and B ≠ 0. The largest value of |Aw + B/w| is |A| + |B|. It is reached exactly for the two values ±w for which Aw and B/w have the same direction. So E has one major axis. Turning E by the angle St/2 turns this axis. Two such angles give the same axis only if they differ by a multiple of 180°, that is, if the numbers $`e^{iSt}`$ agree. So the N ellipses are different. ∎

There are 2r sequences, so at most 2rN ellipses. Ellipses of different sequences may coincide.

## 3. The exact criterion

**Lemma 3.** Let $`\lambda_1^a\lambda_2^b=1`$ with integers (a, b) ≠ (0, 0), and let d > 0 be the greatest common divisor of a and b. Put p = b/d and q = −a/d. Then there is a number ν with |ν| = 1 and $`\lambda_1^d=\nu^p`$, $`\lambda_2^d=\nu^q`$.

*Proof.* Let $`x_1=\lambda_1^d`$ and $`x_2=\lambda_2^d`$. The relation says $`x_1^{-q}x_2^{p}=1`$. As p and q have no common divisor, there are integers k, l with kp + lq = 1. Let $`\nu=x_1^kx_2^l`$. Since $`x_2^p=x_1^q`$, we get $`\nu^p=x_1^{kp}x_2^{pl}=x_1^{kp+lq}=x_1`$ and $`\nu^q=x_1^{qk}x_2^{lq}=x_2^{pk+lq}=x_2`$. ∎

So if there is a relation, the points (2) with t ≡ j mod d lie on the curve

```math
\Gamma_j=\{A_jw^p+B_jw^q:\ |w|=1\},\qquad A_j=A\lambda_1^j,\quad B_j=B\lambda_2^j,\qquad(3)
```

namely at the places w = 1, ν, ν², …. If ν is not a root of unity, these w are all different and dense in the unit circle.

**Theorem 2.** Let A ≠ 0 and B ≠ 0. The points (2) lie

1. on finitely many ellipses centred at 0 if and only if $`\lambda_1\lambda_2`$ or $`\lambda_1/\lambda_2`$ is a root of unity,
2. on finitely many ellipses with any centres if and only if one of $`\lambda_1\lambda_2`$, $`\lambda_1/\lambda_2`$, $`\lambda_1`$, $`\lambda_2`$ is a root of unity,
3. on finitely many algebraic curves if and only if $`\lambda_1^a\lambda_2^b=1`$ for some integers (a, b) ≠ (0, 0). Otherwise they are dense in the ring

```math
R=\{z:\ \bigl||A|-|B|\bigr|\le|z|\le|A|+|B|\}.
```

*Proof.* **No relation.** By Kronecker's theorem the pairs $`(\lambda_1^t,\lambda_2^t)`$, t ≥ 0, are dense in the torus of all (x, y) with |x| = |y| = 1. So the points $`z_t`$ are dense in the set of all Ax + By. This set is R: the modulus of Ax + By takes all values between the two bounds, and one can turn x and y together. R has inner points, as A and B are not 0. A finite union of algebraic curves is closed and has no inner points. So it does not contain all $`z_t`$. The same holds for ellipses.

**A relation.** By Lemma 3 all $`z_t`$ lie on d curves (3). Real and imaginary part of $`A_jw^p+B_jw^q`$ are rational functions of one real parameter (for w ≠ −1 write w = (1 + iτ)/(1 − iτ)). Two rational functions of one parameter satisfy a polynomial equation. So $`\Gamma_j`$ lies on an algebraic curve. This proves part 3.

**The direction "if" in parts 1 and 2.** Suppose that $`\lambda_1\lambda_2`$, $`\lambda_1/\lambda_2`$, $`\lambda_1`$ or $`\lambda_2`$ is a root of unity. This is a relation with (a, b) = d · (1, 1), d · (1, −1), d · (1, 0) or d · (0, 1). Then (p, q) is (1, −1), (−1, −1), (0, −1) or (1, 0). The curves (3) are, in this order, ellipses centred at 0, circles with the centre 0, circles with the centres $`A_j`$ and radius |B|, and circles with the centres $`B_j`$ and radius |A|.

**The direction "only if".** Let the points lie on finitely many ellipses. Then there is a relation, as shown above. If both $`\lambda_1`$ and $`\lambda_2`$ are roots of unity, there is nothing to prove. Otherwise ν in Lemma 3 is not a root of unity. One of the ellipses contains infinitely many of the points of $`\Gamma_0`$ with w = $`\nu^k`$. The points z of an ellipse, and in fact of any conic (also of a segment or a pair of lines), satisfy an equation

```math
\mathrm{Re}(\kappa z^2)+\gamma|z|^2+\mathrm{Re}(\eta z)+\varepsilon=0\qquad(4)
```

with κ, η complex, γ, ε real, and (κ, γ, η) ≠ (0, 0, 0). Put $`z=Aw^p+Bw^q`$. The left side becomes a sum of powers of w with positive and negative exponents. It is 0 for infinitely many w, so all its coefficients are 0. With

```math
z^2=A^2w^{2p}+2AB\,w^{p+q}+B^2w^{2q},\qquad |z|^2=|A|^2+|B|^2+2\,\mathrm{Re}(A\overline B\,w^{p-q})
```

we compare frequencies, where the frequency of $`\mathrm{Re}(Cw^n)`$ is |n|.

*Suppose that pq ≠ 0 and |p| ≠ |q|.* We may assume |p| > |q| > 0. The frequency 2|p| is larger than |p + q|, 2|q|, |p − q|, |p| and |q|. So it occurs only in $`\kappa z^2`$, and κA² = 0, so κ = 0. If p ≠ 2q, then |p − q| is different from |p| and |q|, because |p − q| = |p| means q = 0 or q = 2p, and |p − q| = |q| means p = 0 or p = 2q. So $`\gamma A\overline B=0`$, so γ = 0, and then the frequency |p| gives η = 0. If p = 2q, then |p − q| = |q|, and the frequency |p| occurs only in ηz. So η = 0, and then γ = 0. In both cases (κ, γ, η) = 0, a contradiction.

So pq = 0 or |p| = |q|. As p and q have no common divisor, (p, q) is one of ±(1, −1), ±(1, 1), ±(0, 1), ±(1, 0). By the relation $`\lambda_1^{-qd}\lambda_2^{pd}=1`$ this means that $`\lambda_1\lambda_2`$, $`\lambda_1/\lambda_2`$, $`\lambda_1`$ or $`\lambda_2`$ is a root of unity. This proves part 2.

*Centred ellipses.* Here η = 0 in (4). It remains to exclude pq = 0. Let p = 0 and q = ±1. The frequency 2 occurs only in $`\kappa z^2`$, so κ = 0. The frequency 1 then gives γ = 0. This is a contradiction. The case q = 0 is the same with A and B exchanged. This proves part 1. ∎

## 4. Two steps

Let a round consist of the steps $`(v_1,v_2,\alpha)`$ and $`(v_2,v_3,\beta)`$. (Any two different pairs of three points have one point in common, so this is the general case of two steps with different pairs.)

**Lemma 4.** The eigenvalues are $`e^{i(\sigma+\varphi)}`$ and $`e^{i(\sigma-\varphi)}`$ with σ = (α + β)/2 and

```math
\cos\varphi=\cos\frac{\alpha-\beta}2-\frac12\sin\frac\alpha2\sin\frac\beta2 .
```

*Proof.* Let x = $`e^{i\alpha}-1`$ and y = $`e^{i\beta}-1`$. On ℂ³ the round is (1 + yΠ₂)(1 + xΠ₁), with the projections onto the lines of $`d_1=(1,-1,0)/\sqrt2`$ and $`d_2=(0,1,-1)/\sqrt2`$. The trace of Π₂Π₁ is $`\langle d_1,d_2\rangle^2=1/4`$. So the trace on ℂ³ is 3 + x + y + xy/4, and on W it is 1 less, because the vector (1, 1, 1) is fixed:

```math
\lambda_1+\lambda_2=2+x+y+\tfrac14xy=e^{i\alpha}+e^{i\beta}+\tfrac14(e^{i\alpha}-1)(e^{i\beta}-1).
```

Divide by $`e^{i\sigma}`$ and use $`e^{i\alpha}-1=2i\sin(\alpha/2)\,e^{i\alpha/2}`$:

```math
e^{-i\sigma}(\lambda_1+\lambda_2)=2\cos\frac{\alpha-\beta}2-\sin\frac\alpha2\sin\frac\beta2=2\cos\varphi .
```

The product is $`e^{2i\sigma}`$. So $`e^{-i\sigma}\lambda_1`$ and $`e^{-i\sigma}\lambda_2`$ have modulus 1, the product 1 and the sum 2 cos φ. They are $`e^{\pm i\varphi}`$. ∎

For α = β the formula is cos φ = (3 + cos α)/4.

In the following examples α = β. We use a well-known fact: **if ζ is a root of unity and ζ + 1/ζ is rational, then ζ + 1/ζ is an integer**, because it is an algebraic integer.

**Example 1: cos α = 3/5. There is no relation.** Here cos φ = 9/10. Suppose $`\lambda_1^a\lambda_2^b=1`$, and let m = a + b and n = a − b. Then $`e^{im\alpha}e^{in\varphi}=1`$. Now $`e^{\pm i\alpha}=(3\pm4i)/5`$ lies in the field ℚ(√−1), and $`e^{\pm i\varphi}=(9\pm\sqrt{-19})/10`$ lies in ℚ(√−19). The two fields have only the rational numbers in common. So $`e^{im\alpha}`$ is rational with modulus 1, that is, ±1. If m ≠ 0, then $`e^{i\alpha}`$ is a root of unity, but 2 cos α = 6/5 is not an integer. So m = 0. Then $`e^{in\varphi}=1`$, and as 2 cos φ = 9/5 is not an integer, n = 0. So a = b = 0.

By Theorem 2 every sequence with A ≠ 0 and B ≠ 0 is dense in a ring. For the start (0, 0), (0, 10), (10, 10) this is true for $`v_1`$ after the first step: the squares of its distances from the centre of mass in the first two rounds are 200/9 and 68/9. If A = 0 or B = 0, the distance would not change.

**Example 2: cos α = −1/4. Curves with three lobes.** Here cos φ = 11/16. Also cos 3α = 4 cos³ α − 3 cos α = −1/16 + 3/4 = 11/16. As α = 104.47…°, the angle 3α is between 180° and 360°, so 3α = 360° − φ. So the eigenvalues are

```math
e^{i(\alpha+\varphi)}=e^{-2i\alpha},\qquad e^{i(\alpha-\varphi)}=e^{4i\alpha}.
```

With $`w=e^{-2i\alpha t}`$ the points are $`z_t=Aw+Bw^{-2}`$. As 2 cos α = −1/2 is not an integer, $`e^{i\alpha}`$ is not a root of unity. So the points are dense in the closed curve of all $`Aw+Bw^{-2}`$, |w| = 1. A turn by 120° maps this curve to itself: replace w by $`we^{2\pi i/3}`$. If A ≠ 0 and B ≠ 0, then by Theorem 2 the points do not lie on finitely many ellipses, because the product $`e^{2i\alpha}`$, the quotient $`e^{-6i\alpha}`$ and the two eigenvalues are not roots of unity.

**Example 3: cos α = −(3 + 8√2)/17. Circles that are not centred.** Let c = cos α. It is a solution of 17c² + 6c − 7 = 0. This is the same as (3 + c)² = 16(1 − c²). Take α between 90° and 180°. Then sin α = (3 + c)/4 = cos φ, so φ = α − 90°. The eigenvalues are

```math
e^{i(\alpha-\varphi)}=i,\qquad e^{i(\alpha+\varphi)}=e^{i(2\alpha-90^\circ)}=:\lambda .
```

The number 2c is a root of 17x² + 12x − 28. This polynomial has integer coefficients without a common divisor, and it has no rational root, since its discriminant 2048 is not a square. So it is the minimal polynomial of 2c, up to the factor 17, and 2c is not an algebraic integer. Hence $`e^{i\alpha}`$ is not a root of unity, and neither is λ. Also iλ and i/λ are not. So by Theorem 2, if A ≠ 0 and B ≠ 0, the points do not lie on finitely many centred ellipses. Here A belongs to i and B to λ. The points

```math
z_t=A\,i^t+B\lambda^t
```

are dense in four circles of radius |B| with the centres A, iA, −A, −iA. The centre of mass, 0, is not among the centres. By Lemma 2 this happens after every step for at least one of the moved points, if the start has a component for both eigenvalues.

## 5. Almost all angles

**Theorem 3.** For all pairs (α, β) outside a set of area 0 there is no relation between the eigenvalues of Section 4. So every sequence (2) with A ≠ 0 and B ≠ 0 is dense in a ring. For α = β the same holds for all α outside a set of length 0.

*Proof.* For integers (a, b) ≠ (0, 0) let

```math
F(\alpha,\beta)=(\lambda_1^a\lambda_2^b-1)(\lambda_2^a\lambda_1^b-1).
```

This does not change if $`\lambda_1`$ and $`\lambda_2`$ are exchanged. So it is a polynomial in $`\lambda_1+\lambda_2`$, $`\lambda_1\lambda_2`$ and $`(\lambda_1\lambda_2)^{-1}`$. These are analytic functions of (α, β) by Lemma 4. So real and imaginary part of F are analytic on the whole plane. By Example 1, F is not 0 if cos α = cos β = 3/5 and α = β. The zeros of an analytic function that is not identically 0 form a set of area 0, and on the line α = β a set of length 0. There are countably many pairs (a, b), and countably many sets of measure 0 together have measure 0. ∎
