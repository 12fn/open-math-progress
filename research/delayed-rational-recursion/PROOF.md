# The recursion x_{n+1} = 1 + p x_{n−m}/x_n²: the proofs

This page belongs to [README.md](README.md). Section 1 has the linear recursion at the equilibrium, Section 2 the odd delays, Section 3 the even delays, Section 4 two exact examples. The parts that are in Lean 4 are listed in [lean/README.md](lean/README.md).

## 1. Notation

Let m ≥ 1 and 3/4 < p < 1. A positive constant solution L satisfies L = 1 + p/L, so L² − L − p = 0 and

L = (1 + √(1+4p))/2, p = L(L−1), b := p/L² = (L−1)/L.

If p grows from 3/4 to 1, then L grows from 3/2 to (1+√5)/2, and b grows from 1/3 to (3−√5)/2 = 0.38196….

Let g(x, y) = 1 + p y/x², with x = x_n and y = x_{n−m}. The derivatives at x = y = L are −2p/L² = −2b and p/L² = b. So small deviations follow y_{n+1} = −2b y_n + b y_{n−m}. The characteristic polynomial is

P(z) = z^{m+1} + 2b z^m − b.

As usual, L is locally asymptotically stable if all roots of P have modulus less than 1, and unstable if one root has modulus greater than 1.

## 2. Odd delays

**Theorem 1.** Let m be odd and 3/4 < p < 1. The equilibrium is unstable. There is exactly one solution of period 2, up to a shift, and it is locally asymptotically stable.

**The equilibrium.** As m+1 is even, P(−1) = 1 − 3b < 0. And P(z) → ∞ for z → −∞. So P has a real root below −1.

**The solution of period 2.** Let the values be u ≠ v, both positive. As m is odd, x_{n−m} and x_{n+1} are the same one of the two. So the conditions are

u = 1 + pu/v², v = 1 + pv/u². (1)

That is uv² − pu = v² and u²v − pv = u². Subtract the second from the first and divide by v − u:

uv + p = u + v, that is (u−1)(v−1) = 1 − p. (2)

Multiply the two equations u − 1 = pu/v² and v − 1 = pv/u²: (u−1)(v−1) = p²/(uv). With (2),

uv = p²/(1−p), u + v = p/(1−p). (3)

So u and v are the roots of a quadratic equation with the discriminant p²(4p−3)/(1−p)² > 0:

u, v = p(1 ± √(4p−3))/(2(1−p)).

Both are positive. Conversely, let u and v be these numbers. Then (3) holds, so (2) holds, and uv = p(u+v). By (2), (u−1)v = u − p. So (u−1)v² = uv − pv = pu, which is the first equation of (1). The second one follows in the same way.

**It is stable.** Let c_1 = p/v², c_2 = p/u², a_1 = 2pu/v³ and a_2 = 2pv/u³. Small deviations y_n from the solution follow

- y_{n+1} = −a_1 y_n + c_1 y_{n−m} if x_{n+1} = u,
- y_{n+1} = −a_2 y_n + c_2 y_{n−m} if x_{n+1} = v.

This is a linear recursion with period 2. The solution is locally asymptotically stable if all its multipliers (over two steps) have modulus less than 1. Let 1/w be a multiplier different from 0, and let h = (m+1)/2. There is a solution whose deviations are multiplied by 1/w every two steps. Let Y be a deviation at a place with the value u, and Z the deviation one step later. Then

Y(1 − c_1 w^h) = −a_1 w Z, Z(1 − c_2 w^h) = −a_2 Y,

and Y, Z are not both 0. So

(1 − c_1 w^h)(1 − c_2 w^h) = a_1 a_2 w. (4)

Suppose |w| ≤ 1. By (1), 1 − c_1 = 1/u and 1 − c_2 = 1/v. As 0 < c_1, c_2 < 1, the left side of (4) has modulus at least (1−c_1)(1−c_2) = 1/(uv). The right side has modulus at most a_1 a_2 = 4p²/(uv)². So uv ≤ 4p², and with (3), 1 ≤ 4(1−p). This is false for p > 3/4. So |w| > 1 for every solution of (4), and all multipliers have modulus less than 1. ∎

## 3. Even delays

Let u and φ be the angles in (0, π) with

cos u = (1+3b²)/(4b), cos φ = (5b²−1)/(4b²).

By the law of cosines they are angles of the triangle with the sides 1, b and 2b. The angle u lies opposite to b, and φ opposite to 1. The triangle exists because 1/3 < b < 1.

**Theorem 2.** Let m be even and 3/4 < p < 1. If m < φ/u, all roots of P lie inside the unit circle, and the equilibrium is locally asymptotically stable. If m > φ/u, at least two roots lie outside, and it is unstable.

**Proof.** Fix m and let b grow, starting at b = 1/3. A root satisfies z^m (z + 2b) = b.

*For b = 1/3 all roots are inside.* If |z| ≥ 1, then |z^m (z+2b)| ≥ 1 − 2b = 1/3 = b, with equality only for z = −1. But P(−1) = −1 + 2b − b < 0 for even m.

*Roots on the circle.* Let |z| = 1 and P(z) = 0. Then |z + 2b| = b. The points 0, 2b and −z form the triangle above. The numbers 1 and −1 are not roots. So z = −e^{−iu} or its conjugate, and we may take the first one. Then z + 2b = b e^{iφ}. As m is even, the equation z^m (z+2b) = b becomes

m u − φ = 2πk with an integer k. (5)

For 1/3 < b < (3−√5)/2 we have b < 1/√3. So (1+3b²)/(4b) falls as b grows, and u increases. And (5b²−1)/(4b²) = 5/4 − 1/(4b²) grows, so φ decreases. So m u − φ increases with b. For b = 1/3 it is −π, because then u = 0 and φ = π. So the first time that (5) can hold is at m u − φ = 0.

*Roots only leave.* Let z be a root on the circle and q = z/(z+2b) = 1 − 2b/(z+2b) = 1 − 2e^{−iφ}. Differentiate m ln z + ln(z+2b) = ln b with respect to b:

(m + q) · (1/z) dz/db = 1/b − 2/(z+2b) = q/b. (6)

Here Re q = 1 − 2 cos φ = (1−3b²)/(2b²) > 0. So m + q is not 0, the root is simple, and it moves smoothly with b. The real part of (1/z) dz/db is the rate of change of ln|z|. By (6) it is Re(q/(m+q))/b, and this has the sign of m Re q + |q|² > 0. So a root on the circle moves outwards.

*Conclusion.* The roots depend continuously on b. As long as m u < φ, no root reaches the circle, and all stay inside. When m u = φ, a pair of conjugate roots leaves. No root ever comes back. So for m u > φ at least two roots are outside. ∎

**Theorem 3.** φ/u falls strictly from infinity to 5.9453… as p goes from 3/4 to 1. So for m = 2 and m = 4 the equilibrium is locally asymptotically stable for all p in (3/4, 1). For every even m ≥ 6 there is a number p_m in (3/4, 1), with stability for p < p_m and instability for p > p_m. The numbers p_m decrease and tend to 3/4.

**Proof.** b grows with p, u increases and φ decreases. For p → 3/4, u → 0 and φ → π. For p = 1, b = (3−√5)/2 gives cos u = 0.94098… and cos φ = −0.46352…, so u = 0.34527…, φ = 2.05276… and φ/u = 5.9453…. This lies between 4 and 6. The rest follows from Theorem 2. ∎

At p = p_m two roots lie on the circle, and the linear recursion does not decide.

**Known theorems.** The recursion y_{n+1} = −2b y_n + b y_{n−m} belongs to the family that Kuruklis (1994), Papanicolaou (1996) and Čermák and co-authors (2012) treated completely. So Theorem 2 is a special case of known theorems. The references are in [README.md](README.md#what-is-known-and-what-is-added).

- *Kuruklis, as quoted by Čermák.* For even m put y_n = (−1)^n w_n. Then w_{n+1} − 2b w_n + b w_{n−m} = 0. The condition for stability is here cos ψ < (1+3b²)/(4b) = cos u, that is u < ψ, where ψ is the solution of 2b sin(mψ) = sin((m+1)ψ) between 0 and π/(m+1). The other two conditions, 2b < (m+1)/m and b < 1, always hold. For u = ψ the triangle with the sides b, 1, 2b has the angles u, m u and π − (m+1)u. This is the case φ = m u.
- *Čermák and Tomášek (2014).* For y_{n+2} + 2b y_n − b y_{n−2m} = 0 with even m, 3b > 1 and b < 1, their condition is 2m < 2φ/u. The polynomial is P(z²), so it has all roots inside the unit circle exactly if P has.

## 4. Two exact examples

These need no angles. If f is a polynomial of degree d and f′(a) ≠ 0, then f has a root within d · |f(a)/f′(a)| of a. (If f(a) ≠ 0, then f′(a)/f(a) is the sum of 1/(a − z) over the d roots z.)

- **m = 6, p = 1155/1156.** L = 55/34, b = 21/55 and 55 P(z) = 55z⁷ + 42z⁶ − 21. Take a = −0.9421013 + 0.3365131 i. There is a root within 10⁻⁵ of a, and |a| > 1.00039. So a root lies outside the unit circle.
- **m = 8, p = 24/25.** L = 8/5, b = 3/8 and 8 P(z) = 8z⁹ + 6z⁸ − 3. Take a = −0.9683087 + 0.2779859 i. There is a root within 10⁻⁵ of a, and |a| > 1.0074.

[check.py](check.py) checks both with exact fractions.
