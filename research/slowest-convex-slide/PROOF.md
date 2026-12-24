# The slowest and the fastest convex slide: the proof

This page belongs to [README.md](README.md), which has the question, the references and the status. A further AI session refereed the proof on 24 December 2026; no human expert has read it. The theorem is also proved in Lean 4 ([lean/](lean/)); Section 7 says which parts. Section 1 has the statement, Section 2 describes a slide by its depth, Section 3 has the upper bound, Section 4 the lower bound, Section 5 the strict inequalities for smooth slides, and Section 6 remarks.

## 1. The statement

Let b > 0. The start is A = (0, 1), the end is B = (b, 0). A particle starts at rest and moves without friction. In units with 2g = 1 its speed at the height y is √(1 − y).

A **slide** is a continuous convex function y on [0, b] with y(0) = 1, y(b) = 0 and y ≥ 0. By convexity it lies below the chord y₀(x) = 1 − x/b. Its time is

T(y) = ∫₀ᵇ √(1 + y′(x)²) / √(1 − y(x)) dx.

A convex function has a derivative at all but countably many places, so this makes sense. The slope at the start may be infinite.

The **corner** P goes straight down from A to (0, 0) and then along the ground to B. It is not the graph of a function, so it is not a slide. It is a limit of slides, and its time is T(P) = 2 + b: the drop takes 2, and on the ground the speed is 1. For the chord, T(y₀) = 2√(1 + b²).

**Theorem.**

1. *Upper bound.* For every slide, T(y) ≤ max(2√(1 + b²), 2 + b). The first number is the larger one for b > 4/3, the second one for b < 4/3, and for b = 4/3 both are 10/3. The bound is the supremum for every b.
2. *Equality.* For b < 4/3 no slide reaches the bound. For b ≥ 4/3 the chord reaches it, and no other slide does.
3. *Lower bound for b ≤ π/2.* There is exactly one angle θ with 0 < θ ≤ π and b = (θ − sin θ)/(1 − cos θ). For every slide, T(y) ≥ θ / sin(θ/2). Equality holds only for the arc of the cycloid x = (α − sin α)/(1 − cos θ), 1 − y = (1 − cos α)/(1 − cos θ), 0 ≤ α ≤ θ.
4. *Lower bound for b ≥ π/2.* For every slide, T(y) ≥ b + π/2. Equality holds only for the curve P_br: the cycloid with θ = π from A to (π/2, 0), and then the ground.
5. If b > π/2 and y has a continuous second derivative on (0, b), then T(y) > b + π/2.

## 2. A slide as a function of the depth

Let h = 1 − y be the depth, and let a be the first zero of y, so 0 < a ≤ b. On [0, a] the function y is strictly decreasing, because it is convex and y > 0 before a. On [a, b] it is 0. So h maps [0, a] onto [0, 1], and it is concave and strictly increasing. Its inverse function x(h) is convex and strictly increasing, with x(0) = 0 and x(1) = a. Let u(h) be the right derivative of x(h), for 0 ≤ h < 1. It is finite, ≥ 0 and non-decreasing. Put J = b − a, the length of the level part.

On (0, a] the concave function h is locally Lipschitz. So we may substitute h = h(x). At all but countably many places u(h(x)) = 1/h′(x). This gives

T(y) = ∫₀¹ √(1 + u(h)²) dh/√h + J, with ∫₀¹ u(h) dh = b − J. (1)

On the level part the speed is 1, so it takes the time J.

We use (1) as the definition of the time for all **depth functions**: pairs (u, J) with u ≥ 0 non-decreasing and right-continuous on [0, 1), J ≥ 0 and ∫₀¹ u + J = b. If u = 0 for h < s, the particle falls straight down to the depth s. So the corner is a depth function too: u = 0 and J = b. A depth function belongs to a slide exactly if u > 0 on (0, 1).

**The two-piece slides.** For 0 ≤ s < 1 let e_s be the depth function that falls straight down to the depth s and then goes straight to B. (Only e_0, the chord, is a slide in the sense of Section 1. The others are limits of slides, like the corner.) Here u(h) = 0 for h < s, u(h) = b/(1 − s) for h ≥ s, and J = 0. Let e_1 be the corner. With t = √s and 1 − s = (1 − t)(1 + t),

T(e_s) = 2√s + √(1 + b²/(1 − s)²) (2 − 2√s) = g(t), g(t) = 2t + 2 √( (1 − t)² + b²/(1 + t)² ). (2)

For s = 1 the formula gives 2 + b = T(e_1), so (2) holds for all s in [0, 1]. The values at the ends are g(0) = T(y₀) and g(1) = T(P).

## 3. The upper bound

**Step 1: every slide is an average of two-piece slides.** Let ν be the measure on [0, 1) with ν([0, h]) = u(h) for all h. Then

∫₀¹ u(h) dh = ∫₀¹ ∫ 1[s ≤ h] dν(s) dh = ∫ (1 − s) dν(s),

because everything is non-negative (Tonelli). So ∫ (1 − s) dν(s) + J = b. Define the measure m on [0, 1] by dm(s) = (1 − s) dν(s)/b on [0, 1) and m({1}) = J/b. Then m has the total mass 1. Write u_s for the function u of e_s, with u_1 = 0. Then for all h in [0, 1)

∫ u_s(h) dm(s) = ∫ 1[s ≤ h] b/(1 − s) · (1 − s)/b dν(s) = ν([0, h]) = u(h). (3)

*The picture behind it.* Draw the tangent to the slide at the depth h. It meets the ground at X(h) = x(h) + (1 − h) u(h). Where u is smooth, dX = (1 − h) du. So m is the law of the depth that we get as follows: choose a point of the ground between 0 and b at random, with equal chances for equal lengths, and draw the tangent from this point to the slide. The depth of the point of contact has the law m.

**Step 2: Jensen's inequality.** The function v ↦ √(1 + v²) is convex. By (3), √(1 + u(h)²) ≤ ∫ √(1 + u_s(h)²) dm(s) for each h. Divide by √h and integrate over h. The order of the integrals can be changed (Tonelli). For s < 1 the integral over h is T(e_s). For s = 1 it is ∫₀¹ dh/√h = 2, and the term J in (1) is b m({1}). Together,

T(y) ≤ ∫ T(e_s) dm(s) = ∫ g(√s) dm(s). (4)

**Step 3: the two-piece slides.** For 0 ≤ t ≤ 1,

1/(1 + t) ≤ 1 − t/2 = (1 − t) + t/2, (5)

because (1 + t)(1 − t/2) = 1 + t(1 − t)/2 ≥ 1. Equality holds only for t = 0 and t = 1. So the vector (1 − t, b/(1 + t)) is not longer than (1 − t)(1, b) + t (0, b/2). By the triangle inequality

g(t) ≤ 2t + 2(1 − t)√(1 + b²) + t b = (1 − t) T(y₀) + t T(P), (6)

and for 0 < t < 1 this is strict. By (4) and (6), T(y) ≤ max(T(y₀), T(P)).

**The switch.** 2 + b > 2√(1 + b²) means 4 + 4b + b² > 4 + 4b², that is b < 4/3.

**The bound is the supremum.** The chord is a slide. For 0 < a < b go straight from A to (a, 0) and then along the ground. This is a slide, and its time is 2√(1 + a²) + b − a. It tends to 2 + b as a tends to 0. With smooth slides one comes as close: take the depth h(x) = (b + c)x/(b(x + c)) with c > 0. It is concave and smooth on [0, b], with h(0) = 0 and h(b) = 1. For 0 < d < b the part over [0, d] takes at least ∫ h′/√h dx = 2√h(d), and the rest takes at least b − d, because the speed is at most 1. For fixed d, h(d) tends to 1 as c tends to 0. So the times come as close to 2 + b as we like, or exceed it. The chord is smooth anyway. So the bound is also the supremum for the class of the paper.

**Equality.** Let M be the maximum, and T(y) = M. By (4) and (6), m gives no mass to 0 < s < 1. So m = p δ₀ + (1 − p) δ₁. If 0 < p < 1, then u_0(h) = b and u_1(h) = 0 are different and both have positive mass, and √(1 + v²) is strictly convex. So Jensen's inequality is strict for all h, and T(y) < M. So m = δ₀, which is the chord, or m = δ₁, which is the corner. The corner is not a slide. The chord has the time M only if b ≥ 4/3. This proves parts 1 and 2. ∎

## 4. The lower bound

Let 0 ≤ c ≤ 1. For 0 < h ≤ 1 and p ≥ 0, Cauchy's inequality for the unit vector (√(ch), √(1 − ch)) and the vector (1, p) gives

√(1 + p²)/√h ≥ √c + p √(1 − ch)/√h, with equality exactly if c h (1 + p²) = 1. (7)

Take p = −y′(x) = h′(x) and h = h(x), and integrate over x from 0 to b. The last term is the derivative of Φ(h(x)), with Φ(h) = ∫₀ʰ √(1 − cz)/√z dz. So for every slide and every c in [0, 1]

T(y) ≥ √c b + ∫₀¹ √(1 − cz)/√z dz. (8)

**The integral.** Put c = sin²(θ/2) with 0 < θ ≤ π, and w = √(cz). The derivative of w√(1 − w²) + arcsin w is 2√(1 − w²). So the integral is (sin(θ/2) cos(θ/2) + θ/2)/sin(θ/2) = cos(θ/2) + (θ/2)/sin(θ/2).

**The curves with equality.** Take the cycloid of part 3, continued along the ground if θ = π. Note that 1 − cos θ = 2c. With m = α/2 we have c h = sin² m and p = cot m. So c h (1 + p²) = 1. On the ground, h = 1, p = 0 and c = 1, so equality holds there too. The function p = cot m decreases along the curve, so the curve is convex, and it is a slide.

**Part 4.** For b ≥ π/2 take θ = π, so c = 1. The right side of (8) is b + π/2, and P_br reaches it.

**Part 3.** Let β(θ) = (θ − sin θ)/(1 − cos θ). It is continuous on (0, π], β(π) = π/2, and it tends to 0 as θ tends to 0. So every b in (0, π/2] is a value of β. For this θ the right side of (8) is

sin(θ/2) (θ − sin θ)/(2 sin²(θ/2)) + cos(θ/2) + (θ/2)/sin(θ/2) = θ/sin(θ/2),

because sin θ = 2 sin(θ/2) cos(θ/2). The arc of the cycloid reaches it.

**Equality.** Suppose T(y) equals the right side of (8), with the c of part 3 or part 4. Then c h (1 + p²) = 1 for almost all x. In the language of Section 2 this is u(h) = √(ch/(1 − ch)) for almost all h, so u is determined. Then x(h) and a are determined, and also the slide. This proves the uniqueness of the fastest slide.

**The angle is unique.** Suppose that θ and θ′ belong to the same b ≤ π/2, with the numbers c and c′. Both arcs are fastest slides for this b, so they are the same slide. For it, c h (1 + p²) = 1 = c′ h (1 + p²) for almost all x. So c = c′ and θ = θ′. ∎

## 5. Smooth slides for b > π/2

By part 4 it is enough to see that P_br has no continuous second derivative. On the cycloid part c = 1, so (1 − y)(1 + y′²) = 1 and y′ = −√(y/(1 − y)). From this y″ = 1/(2(1 − y)²). It tends to 1/2 as x tends to π/2 from the left. On the ground y″ = 0. As π/2 < b, this place is inside (0, b). ∎

So in Ramm's class S (convex, continuous, with two continuous derivatives inside), all three conjectured statements hold as they are written, with "<" where the paper has "<" and "≤" where it has "≤". For b < 4/3 the strict upper bound is part 2. For b ≤ π/2 the arc of the cycloid is itself in S.

## 6. Remarks

- **Convexity is needed for the upper bound.** The speed is at most 1, so the time is at least the length of the curve. Between the chord and the ground there are very long zigzag curves. So without convexity there is no upper bound.
- **Convexity is not needed for the lower bound.** In (7) one can replace the step by (|dx|, |dh|). So (8) holds for every piecewise smooth curve from A to B that stays between the ground and the height of A.
- **The ground matters for b > π/2.** Without the ground the fastest curve is a cycloid that dips below the height of B.
- **The lower bound is classical** apart from the way it is written. See the prior work in the README.

## 7. What is in Lean

[ConvexSlide.lean](lean/ConvexSlide.lean) has parts 1 and 5, part 2 without the words "and no other slide does", the existence of θ, and the bounds in parts 3 and 4 with the curves that reach them. By hand only: the chord is the *only* slowest slide for b ≥ 4/3, the uniqueness of θ, and the uniqueness of the fastest slide. The proof in Lean of the upper bound uses the same average, but it stays with the variable x and needs no measure ν; see [lean/README.md](lean/README.md).
