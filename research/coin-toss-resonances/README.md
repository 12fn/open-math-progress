# The toss of an uneven coin: exact resonances have probability 0

**In short.** A coin with uneven weight flies through the air. Its normal, the arrow that stands on the heads side, turns round an axis that is fixed in space. At the same time the coin wobbles: seen from the coin, this axis runs round the normal. Let W be the number of turns of the normal in one round of the wobble. Take a flat oval coin with moments of inertia 2, 3, 5. If the angle between normal and axis is 28.18° at the start, with φ₀ = 0 (defined below), then W = 5/2. After two rounds and five turns this coin is back in its first position, and the motion repeats for ever. Such an exact fit, a **resonance**, can spoil the long-time average. In a paper of 2023 on the probability of heads, Shilun Li assumed that resonances have probability 0, and left the proof as an open problem. **The assumption is true in the case where the paper uses it.** The idea: W grows strictly with the energy, so it meets each fraction only once.

> **Status (23 December 2026):** the core is proved in [Lean 4](lean/README.md), starting from the formula for W. The derivation of this formula from mechanics is by hand. A separate AI session refereed the page: it derived the formula again, compared it with its own simulation of the coin in 16 cases, and compiled the Lean file. Its corrections are included. No human expert has checked the page. The picture of two frequencies is classical, and the monotonicity of W may be known. More: [checking](#checking), [prior work](#prior-work).

![W as a function of the energy. Below b it increases, above b it decreases, and near b it grows without bound. The levels 5/2, 3 and 4 are each met once on either side.](picture.svg)

## The statement

The moments of inertia are I_x < I_y < I_z, the last one about the normal. Put a = 1/I_x > b = 1/I_y > c = 1/I_z > 0. Let l be the direction of the angular momentum L; it is fixed in space. In the frame of the coin l has the coordinates

(x, y, z) = (cos φ sin θ, sin φ sin θ, cos θ).

So θ is the angle between l and the normal. Let ψ be the angle by which the normal has turned round l. We take ‖L‖ = 1; this only changes the unit of time. Put

q(φ) = a cos²φ + b sin²φ, e = ax² + by² + cz² = c + sin²θ₀ (q(φ₀) − c). (1)

The energy e is constant, and b ≤ q ≤ a. If e < b, then z is never 0, because z = 0 gives e = q ≥ b. So the tilt θ never crosses 90°. This is the acute or obtuse case of the paper (θ < π/2 or θ > π/2 all the time). It does not mean that the same side stays up: if l is not vertical, heads can still turn into tails. If e > b, then θ swings to and fro across 90°, and we say that the coin tumbles. On the borderline e = b the motion has no period. This happens for at most four φ₀ in [0, 2π) for each θ₀ in (0, π), so it has measure 0 too.

After a time T the vector (x, y, z) returns for the first time. In this time φ grows by h and ψ by g. A **resonance** means m₁h + m₂g = 0 for some (m₁, m₂) ≠ (0, 0) in (1/2π)ℤ², that is, m₁ and m₂ are integers divided by 2π. Put W = g/2π.

**Theorem.** Let a > b > c > 0 and c < e < b.

1. h = ±2π, and W(e) = (1/2π) ∫₀^{2π} q dφ / √((q − c)(q − e)). It is continuous and strictly increasing in e. It tends to 1 + c/√((a − c)(b − c)) for e → c and to infinity for e → b.
2. There is a resonance exactly if W(e) is rational.
3. For every such coin and every tilt θ₀ in (0, π), only countably many φ₀ with e < b are resonant. So the resonant pairs (φ₀, θ₀) have area 0 for every coin, and the resonant (φ₀, θ₀, I_x, I_y, I_z) with e < b have measure 0 in ℝ⁵.

## The proof

**Step 1: the equations of motion.** The angular velocity in the frame of the coin is ω = (ax, by, cz). As l is fixed in space, Euler's equations are

x′ = (c − b)yz, y′ = (a − c)zx, z′ = (b − a)xy.

So φ′ = (xy′ − yx′)/(x² + y²) = z(q − c). The normal n moves with n′ = ω × n. It turns round l at the rate l·(n × n′)/(1 − z²) = (e − cz²)/(1 − z²). By e = (1 − z²)q + cz² this is q:

φ′ = z(q − c), ψ′ = q. (2)

**Step 2: the formula for W.** Solve e = (1 − z²)q + cz² for z² = (q − e)/(q − c). As q ≥ b > e > c, it lies strictly between 0 and 1. Let z > 0. Then φ′ = √((q − c)(q − e)) is positive and bounded below, so φ increases steadily, and z is a function of φ. The vector (x, y, z) returns when φ has grown by 2π. So h = 2π, and dψ = q dφ/φ′ gives the formula for W. If z < 0, then φ runs backwards: h = −2π, with the same W.

**Step 3: W is strictly increasing.** For every φ the factor q − e is positive and gets smaller when e grows, while q > 0 and q − c > 0 stay the same. So the integrand grows strictly, and so does W. For e in a compact part of (c, b) the integrand is bounded, so W is continuous.

*Limits.* As the integrand is monotone in e, limit and integral can be exchanged. For e → c the integrand tends to q/(q − c) = 1 + c/(q − c), and ∫₀^{2π} dφ/(A cos²φ + B sin²φ) = 2π/√(AB). For e → b it grows to q/√((q − c)(a − b)cos²φ), which has an infinite integral.

**Step 4: resonance.** Write m₁ = j/2π and m₂ = k/2π. Then m₁h + m₂g = ±j + kW. For k = 0 this is ±j ≠ 0. For k ≠ 0 it is 0 exactly if W = ∓j/k. Every rational number has this form.

**Step 5: counting.** By Step 3 each rational number is W(e) for at most one e. So only countably many energies are resonant. Fix θ₀ in (0, π). By (1), e = c + sin²θ₀ (b − c + (a − b)cos²φ₀), and it takes each value for at most four φ₀ in [0, 2π). So only countably many φ₀ are resonant, and they have length 0. The resonant set is a Borel set, because W is a measurable function of (a, b, c, e). By Fubini its measure is 0, in the plane and in ℝ⁵. ∎

## Remarks (by hand, partly in Lean)

1. **The exceptions are real.** In every open set of starting angles with e < b the energy fills an interval, and there W takes rational values.
2. **The tumbling case, b < e < a.** Here x is never 0. Let p(χ) = b cos²χ + c sin²χ, where χ is the angle about the x-axis of the coin. Steps 1 and 2 for this axis, instead of the normal, show that it turns round l by 2πV in the time T, with V = (1/2π) ∫₀^{2π} p dχ / √((a − p)(e − p)). After the time T the whole coin has been turned round l by one angle, so W − V is an integer. (It is 1: the area on the sphere inside the curve of l can be computed about either axis.) V is strictly **decreasing** in e, by the argument of Step 3. So again, for each θ₀ in (0, π), W is irrational for all but countably many φ₀.
3. **Read literally, for all parameters, the statement fails.** In the tumbling case φ comes back to its old value: h = 0. So m₁h + m₂g = 0 for m₂ = 0 and every m₁. The paper does not use the condition in this case.

## What follows for the paper

Lemma 4.2 of the paper needs the condition (24): m₁h(T) + m₂g(T) ≠ 0 for all (m₁, m₂) ≠ (0, 0). The theorem proves it for almost all parameters of the lemma with I_x < I_y < I_z. Equation (33) is meant to say that (24) fails, and this is the statement we answer. We do not treat (33) with its printed coefficients. In print, formulas (27), (30) and (31) lack a shift by 1/I_z, and the number under the root in (33) can be negative. With B = 2(a − c)(b − c) − a₀(a + b − 2c) and C = −(a₀ − (a − c))(a₀ − (b − c)), where a₀ = e − c, the integral in (33) is a quarter of m₁h + m₂g. (The factor 2 in (32) belongs to half a period. This does not matter for the question whether the value is 0.)

One more change is needed, and it has nothing to do with resonances. The lemma concludes that (ψ, φ) becomes uniform on the square. For I_x < I_y this is not so, because φ does not move at a constant speed. The description of Google DeepMind's formal version of the paper points out both this and the missing shift. It says that the right statement is proved there if W is irrational: ψ becomes uniform and independent of the phase of the wobble. By the theorem above, W is irrational for almost all parameters. So the plan of the paper works after some corrections. The true distribution of θ takes the place of formula (35). The description also notes that the factor 1/π² in (42) and (47) should be 1/π, as in the proof there, and that the argument of the arcsine must be cut off at −1 as well as at 1. The value 50.45 % was computed with formula (47), which contains (35). It should be computed again; we have not done this.

## Prior work

- **The source:** Shilun Li, *Dynamics and Probability in the Toss of a Coin with Symmetric Inhomogeneous Density*, [arXiv 2310.02662](https://arxiv.org/abs/2310.02662) (version 1, 2023). On page 8, after (33):

  > We will assume that the set of (φ₀, θ₀, I_x, I_y, I_z) such that (33) has a solution for some (m₁, m₂) ∈ (1/2π)ℤ² \ {0} has Lebesgue measure 0 in ℝ⁵. The proof will be left as an open problem.

- **Google DeepMind's formal version** (repository google-deepmind/formal-papers-2023): we read only its description. It lists the measure 0 statement as open. It also says that a weaker statement is proved there: every coin with I_x < I_y < I_z has some starting angles, with θ₀ < π/2, for which W is irrational.
- **Classical:** the free motion of a rigid body with its two frequencies and its elliptic integrals.
- **Two papers where a text search found neither the monotonicity of W nor the measure 0 statement:** K. Hamraoui, L. Van Damme, P. Mardešić, D. Sugny, *Classical and quantum rotation numbers of asymmetric top molecules*, [arXiv 1803.07356](https://arxiv.org/abs/1803.07356) (it has a formula for W, plots, and the logarithmic growth near e = b), and S. Bharadwaj, N. Duignan, H. R. Dullin, K. Leung, W. Tong, *The diver with a rotor*, [arXiv 1510.02978](https://arxiv.org/abs/1510.02978).

**Not read, and it could matter:** L. Bates, R. Cushman, E. Savev, *The rotation number and the herpolhode angle in Euler's top* (Z. Angew. Math. Phys. 56, 2005); H. R. Dullin, W. Tong, *Twisting somersault* (SIAM J. Appl. Dyn. Syst. 15, 2016); M. Mazzocco, *KAM theorem for generic analytic perturbations of the Euler system* (Z. Angew. Math. Phys. 48, 1997; only a review was read). The monotonicity may be stated there. We know only the abstracts of the first two. The first describes the relation between the rotation number (our W) and another angle of the motion. The second counts somersaults and twists of a diver by a rational rotation number, which is a resonance in our sense.

We found no earlier answer on 23 December 2026 in a small search (web, zbMATH, DataCite, and some public lists of results by other AI-assisted projects).

## Checking

Lean proves Step 3 (without continuity and limits), Step 4 and Step 5, and the monotonicity and the counting in Remark 2. Steps 1 and 2 and the rest are by hand.

```sh
sh check.sh        # a few seconds, needs Python 3.9
```

[check.py](check.py) integrates Euler's equations and counts the turns of the normal in space. In 15 random cases this agrees with the formulas for W to 7 decimals. It also tests the monotonicity and the limits, the example at the top, and the corrected formulas of the source ([check.out](check.out)). These are tests, not a proof. The picture is made by [picture.py](picture.py).

## Use of AI

The proof, the Lean file, the programs, the search for prior work and the text of this page were made by Claude models (Anthropic). The work was directed by Finnegan Norris. Please cite Shilun Li for the problem.
