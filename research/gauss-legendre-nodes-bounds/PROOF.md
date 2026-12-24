# Two bounds for Gauss-Legendre nodes: the proofs

This page belongs to [README.md](README.md). Section 1 has the notation and the two conjectures. Section 2 is the case of two nodes. Section 3 proves that the bound of Conjecture 3 fails for every even n. Section 4 is a formal computation of the next term, **not a proof**. Section 5 has the possible repair, which is **only computed**.

## 1. Notation and the two conjectures

We use the notation of O. López Pouso and J. Segura, arXiv 2305.19128v3. Let x₁ < … < x_n be the nodes and w₁, …, w_n the weights of Gauss-Legendre quadrature with n nodes on [−1, 1]. So the x_i are the zeros of the Legendre polynomial P_n, and

w_i = 2/((1 − x_i²)P_n′(x_i)²), w₁ + … + w_n = 2.

Put κ = n + 1/2, and

- z̄₀ = −1 and z̄_i = z̄_{i−1} + w_i (the secondary intermediate nodes); z̄_n = 1;
- z_i = (z̄_{i−1} + z̄_i)/2 (the secondary nodes);
- α₀ = 0 and α_i = α_{i−1} − 2x_iw_i (the partial moments).

> **Conjecture 3.** "The primary and secondary nodes of Gauss-Legendre quadrature of degree n are such that 0 < x_i/z_i − 1 < π²/(12κ²), i = 1, …, n, with π²/12 the best possible asymptotic constant."

> **Conjecture 7.** "The following holds for all the secondary intermediate nodes and partial moments: 0 < α_i/(1 − (z̄_i)²) − 1 < π²/(12κ²), where the constant π²/12 is the best possible."

No range of n is given. By Remark 2 of the paper the node x_i = z_i = 0 is left out (n odd). In Conjecture 7 the ends i = 0 and i = n must be left out, because there the quotient is 0/0.

## 2. Two nodes

Let n = 2. Then P₂(x) = (3x² − 1)/2, the nodes are ∓1/√3, both weights are 1, and κ = 5/2. So z̄₀, z̄₁, z̄₂ = −1, 0, 1 and z₂ = 1/2. Hence

- x₂/z₂ − 1 = 2/√3 − 1 = 0.15470…;
- α₁/(1 − z̄₁²) − 1 = 2/√3 − 1 as well, since α₁ = 2/√3 and z̄₁ = 0;
- the conjectured bound is π²/(12κ²) = π²/75 = 0.13159….

**So both upper bounds fail for n = 2.** (π < 3.15 gives π²/75 < 0.1324, and 2/√3 > 1.154 because 1.154² < 4/3.) This section is in Lean 4, see [lean/README.md](lean/README.md).

For n = 3 the nodes are 0 and ±√(3/5), the weights 8/9 and 5/9. So z₃ = 1 − 5/18 = 13/18, and x₃/z₃ − 1 = (18/13)√(3/5) − 1 = 0.07252…. The bound is π²/147 = 0.06714…. Conjecture 7 fails for n = 3 as well: for i = n − 1 the quotient α_i/(1 − z̄_i²) is always equal to x_n/z_n, as the paper notes.

## 3. Every even n

**Theorem.** Let n ≥ 2 be even, let x be the smallest positive node and z its secondary node. Then

**x/z − 1 > π²/(12κ²) + 0.15/κ⁴.**

So the upper bound in Conjecture 3 fails for every even n.

*Proof.* For n = 2 the difference of x/z − 1 and π²/75 is above 0.023, and 0.15/κ⁴ = 0.00384. Now let n ≥ 4 be even. Since n is even, 0 is one of the numbers z̄_i. So z = w/2, where w is the weight of x.

**Step 1: an exact formula and an energy bound.** Write x = sin ψ with 0 < ψ < π/2, and v(t) = √(cos t) · P_n(sin t) for |t| < π/2. Legendre's differential equation becomes

v″ + qv = 0 with q(t) = κ² + 1/(4cos² t).

The function v is even, so v′(0) = 0. Its smallest positive zero is ψ. There v′(ψ) = (cos ψ)^{3/2} P_n′(x). So w = 2/(cos² ψ · P_n′(x)²) = 2cos ψ/v′(ψ)², and

x/z = 2x/w = tan ψ · v′(ψ)². (1)

Let E = v′² + qv². Then E′ = 2v′(v″ + qv) + q′v² = q′v² ≥ 0 for t ≥ 0. Therefore v′(ψ)² = E(ψ) ≥ E(0) = q(0)v(0)² = (κ² + 1/4)P_n(0)². With (1),

x/z ≥ tan ψ · (κ² + 1/4) · P_n(0)². (2)

**Step 2: P_n(0)² > (2/(πκ))(1 − 1/(8κ²)).** Let n = 2j. Then P_n(0)² = a_j with a_j = (C(2j, j)/4^j)². Put f(κ) = (1 − 1/(8κ²))/κ. If j grows by 1, then κ grows by 2, and

a_{j+1}/a_j = ((2j + 1)/(2j + 2))² = ((κ + 1/2)/(κ + 3/2))².

This is smaller than f(κ + 2)/f(κ). Indeed, after multiplication by the positive denominators the claim is

(8(κ + 2)² − 1)κ³(κ + 3/2)² − (8κ² − 1)(κ + 2)³(κ + 1/2)² > 0,

and the left side is equal to 11κ²/2 + 11κ + 2. So a_j/f(κ) is strictly decreasing in j. By Wallis' product, πj·a_j → 1, so κa_j → 2/π, and a_j/f(κ) → 2/π. Hence a_j > (2/π)f(κ).

**Step 3: bounds for ψ.** We use comparison with cos(ct). Choose the sign so that v > 0 on [0, ψ).

- *Upper bound.* Let m² = κ² + 1/4, so q ≥ m². Suppose ψ > T = π/(2m). With c(t) = cos(mt) we have (v′c − vc′)′ = (m² − q)vc ≤ 0 on [0, T], and v′c − vc′ = 0 at t = 0. But at T it is v(T)m > 0. This is a contradiction. So ψ ≤ π/(2m).
- *Lower bound.* Let Q = q(ψ) = κ² + 1/4 + tan² ψ/4, so q ≤ Q on [0, ψ]. Suppose ψ < π/(2√Q). With c(t) = cos(√Q t) we have (v′c − vc′)′ = (Q − q)vc ≥ 0 on [0, ψ]. So v′(ψ)c(ψ) ≥ 0. But c(ψ) > 0 and v′(ψ) < 0. This is a contradiction. So ψ ≥ π/(2√Q).

Put u = 1/κ². For n ≥ 4 we have u ≤ 4/81. The number y = π/(2m) is at most π/(2√20.5) < 0.347. The function tan(y)/y is increasing on (0, π/2), and (tan(0.347)/0.347)² < 1.087. So

tan² ψ ≤ tan² y < 1.087y² < 1.087 · π²u/4.

Hence Q ≤ κ²(1 + s) with s = u/4 + 1.087π²u²/16. Since (1 + s)^{−1/2} ≥ 1 − s/2 and 1.087π²/32 < 0.336, we get

ψ ≥ πR/(2κ), where **R = 1 − u/8 − 0.336u²**.

Here R > 0.

**Step 4: putting things together.** We have tan y ≥ y + y³/3 + 2y⁵/15 for 0 ≤ y < π/2. With y = πR/(2κ), (2) and Step 2 give

x/z > (1 + u/4)(1 − u/8) · R · (1 + π²uR²/12 + π⁴u²R⁴/120) = A · B,

where A = (1 + u/8 − u²/32)R and B = 1 + π²uR²/12 + π⁴u²R⁴/120.

- *A.* Multiplying out, A = 1 − (3/64 + 0.336)u² − (0.336/8 − 1/256)u³ + 0.0105u⁴. With u ≤ 4/81 this gives **A ≥ 1 − 0.385u²**.
- *B.* With u ≤ 4/81 we have R ≥ 1 − 0.142u. So R² ≥ 1 − 0.284u and R⁴ ≥ 1 − 0.568u. Let b = π²/12 < 0.8225, and π⁴/120 > 0.8117. Then B ≥ 1 + bu + u²(0.8117(1 − 0.568 · 4/81) − 0.284 · 0.8225), so **B ≥ 1 + bu + 0.555u²**.

Both lower bounds are positive. So

x/z > 1 + bu + 0.555u² − 0.385u²(1 + bu + 0.555u²).

For u ≤ 4/81 the last bracket is below 1.043, and 0.555 − 0.385 · 1.043 > 0.153. So x/z > 1 + π²u/12 + 0.15u². ∎

**What this says about the constant.** By Lemma 1 of the paper, κ²(x/z − 1) → π²/12 for the smallest positive node. This is not touched. The theorem says that for even n the limit is approached from above. So with κ² in the denominator, no bound with the constant π²/12 can hold, not even for all large n only.

**What is not proved here.** For odd n > 3, and for Conjecture 7 with n > 3, the failure is computed only (Section 5), together with the formal expansion of Section 4.

## 4. The next term: a formal computation

*This section is not a proof. The expansions are used without a bound for the remainder.*

**Smallest positive node.** For even n and for odd n,

x/z − 1 = π²/(12κ²) + π⁴/(120κ⁴) + …, π⁴/120 = 0.81174….

*Derivation.* Write the solutions of v″ + qv = 0 as φ′^{−1/2} times cos φ or sin φ, with a phase φ(t). Then w = π cos t/φ′(t) at a node x = sin t, and

φ′ = κ(1 + S/κ² + V/κ⁴ + …), S = 1/(8cos² t), V = −S²/2 − S″/4.

So S = 1/8 + t²/8 + … and V(0) = −9/128. The phase grows by π from one zero of v to the next. For n odd, t = 0 is a zero of v. For n even, t = 0 lies in the middle between two zeros.

- *n even.* The phase grows by π/2 from 0 to ψ. This gives ψ = (π/(2κ))(1 − u/8 + (11/128 − π²/96)u² + …) and φ′(ψ) = κ(1 + u/8 + (π²/32 − 9/128)u² + …). Now x/z = (2/π) tan ψ · φ′(ψ). Multiplying out, the terms with π²u² cancel, and 1 + π²u/12 + π⁴u²/120 is left.
- *n odd.* The phase grows by π from 0 to ψ. Here z is half the sum of the weights of the nodes 0 and x, that is z = (π/2)(1/φ′(0) + cos ψ/φ′(ψ)). Now ψ = (π/κ)(1 − u/8 + (11/128 − π²/24)u² + …). One gets
  x = (π/κ)(1 − (1/8 + π²/6)u + (11/128 + π²/48 + π⁴/120)u² + …),
  z = (π/κ)(1 − (1/8 + π²/4)u + (11/128 + π²/32 + π⁴/48)u² + …).
  The quotient is again 1 + π²u/12 + π⁴u²/120.

**Conjecture 7 at the centre.** Let i = n/2 for n even and i = (n + 1)/2 for n odd. Then

α_i/(1 − z̄_i²) − 1 = π²/(12κ²) + (7π⁴/720 − π²/48)/κ⁴ + …, 7π⁴/720 − π²/48 = 0.74142….

*Derivation.* Let g(s) = π sin t cos t/φ′(t), where t = t(s) is the point at which the phase has grown by πs from t = 0. Then ∫₀^∞ g ds = ∫₀^{π/2} sin t cos t dt = 1/2, where the upper limit stands for t = π/2. Further g′(0) = π²u(1 − u/4) + … and g‴(0) = −4π⁴u² + ….

- *n even.* α = 2(g(1/2) + g(3/2) + …), and z̄ = 0. The Euler-Maclaurin formula for midpoints gives α = 2(1/2 + g′(0)/24 − 7g‴(0)/5760 + …) = 1 + π²u/12 + (7π⁴/720 − π²/48)u² + ….
- *n odd.* α = 2(g(1) + g(2) + …) = 2(1/2 − g′(0)/12 + g‴(0)/720 + …), and z̄ is half the weight of the node 0, so z̄² = π²u(1 − u/4)/4 + …. The quotient has the same two terms.

**Numerics.** κ²(κ²(x/z − 1) − π²/12), and the same for Conjecture 7 at the centre:

| n | 10 | 20 | 40 | 100 | 101 | 200 | 400 | formal value |
|---|---|---|---|---|---|---|---|---|
| Conjecture 3 | 0.81591 | 0.81282 | 0.81202 | 0.81179 | 0.81179 | 0.81175 | 0.81175 | 0.81174 |
| Conjecture 7 | 0.74963 | 0.74357 | 0.74197 | 0.74151 | 0.74149 | 0.74144 | 0.74142 | 0.74142 |

The differences to the formal values fall like 1/κ², for even and for odd n.

## 5. What is computed, and a possible repair

All of this was computed with about 40 decimal digits for n = 2, …, 200 and n = 400. The nodes are not enclosed in intervals, but the rounding errors are far below the differences.

- Both upper bounds fail for each of these n. The largest value is always at the centre: at the smallest positive node in Conjecture 3, at z̄_i = 0 or the smallest positive z̄_i in Conjecture 7.
- They do not fail at every node. For n = 100 the bound of Conjecture 3 fails at 48 of the 50 positive nodes, and the bound of Conjecture 7 at 41 of the 50 values i = 50, …, 99. Near the ends of the interval both bounds hold.
- The two lower bounds "0 <" hold.
- **A possible repair:** with n² in place of κ² the bounds hold in all these cases, 0 < x_i/z_i − 1 < π²/(12n²), and the same for Conjecture 7. The slightly stronger bounds with κ² − 1 in place of κ² hold as well. One can also keep κ² and enlarge the constant from 0.82247 to 25(2/√3 − 1)/4 = 0.96688, the value for n = 2. We have no proof for any of these.
- The interlacing in Conjecture 4 and the bounds 0 < 1 − x̄_i/z̄_i < π²/(6κ²) in Conjecture 6 hold in all these cases.
