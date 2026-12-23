# Proof: the number of circular light orbits around two extreme black holes

## 1. Setting

The Majumdar–Papapetrou metric of two extreme black holes with masses M₁, M₂ > 0 is

```math
ds^2=-U^{-2}dt^2+U^2(d\rho^2+\rho^2d\varphi^2+dz^2),\qquad U=1+\frac{M_1}{r_1}+\frac{M_2}{r_2},\qquad G=c=1 .
```

Here $`r_1,r_2`$ are the coordinate distances from the two holes on the z-axis, and d is the coordinate distance between the holes. Only M₁/d and M₂/d matter. **We take d = 2,** so the holes are at z = 1 (M₁) and z = −1 (M₂), and M₁, M₂ stand for 2M₁/d, 2M₂/d.

A *circular light orbit* is a light ray outside the holes with constant z and constant ρ > 0. It is a circle around the axis through the holes. The two directions of travel count once. Other closed light rays are not considered.

For light rays

```math
p_\rho^2+p_z^2=E^2U^4-\frac{L^2}{\rho^2}=\frac{E^2h^2-L^2}{\rho^2},\qquad h=\rho\,U^2 .
```

The right side has a double zero exactly where the gradient of h vanishes and h = |L|/E. So **circular light orbits are the critical points of h.** We call an orbit *stable* if h has a strict local maximum there. Then light rays with |L|/E slightly smaller than h stay near the orbit. The conditions for a critical point are

```math
U_z=0,\qquad U+2\rho\,U_\rho=0 .\qquad(1)
```

## 2. The masses as functions of the position

Put s = ρ² + z² + 1. Then $`r_1^2=s-2z`$ and $`r_2^2=s+2z`$.

U_z = 0 says $`M_1(1-z)/r_1^3=M_2(1+z)/r_2^3`$. This forces |z| < 1. So $`M_1=k\,r_1^3/(1-z)`$ and $`M_2=k\,r_2^3/(1+z)`$ with some k > 0. With these masses

```math
U+2\rho\,U_\rho=1+k\,\frac{(1+z)r_1^2+(1-z)r_2^2-4\rho^2}{1-z^2}=1-\frac{2k(s-2)}{1-z^2}.
```

So (1) holds exactly if s > 2 and $`k=(1-z^2)/(2(s-2))`$, that is

```math
M_1=\frac{(1+z)(s-2z)^{3/2}}{2(s-2)},\qquad M_2=\frac{(1-z)(s+2z)^{3/2}}{2(s-2)} .\qquad(2)
```

Let D be the set of all (s, z) with s > 2 and |z| < 1, and let F: D → Q be the map (2) into the open quadrant Q of positive pairs. (For s > 2 we have ρ² = s − 1 − z² > 0.) **The circular light orbits for the masses (M₁, M₂) are the points of D that F sends to (M₁, M₂).** The exchange z → −z exchanges M₁ and M₂.

## 3. Where F is not locally invertible

Let P = log M₁ and R = log(M₁/M₂). From (2)

```math
P_s=\frac{s-6+4z}{2(s-2z)(s-2)},\quad P_z=\frac{s-3-5z}{(1+z)(s-2z)},\quad R_s=\frac{6z}{s^2-4z^2},\quad R_z=\frac2{1-z^2}-\frac{6s}{s^2-4z^2}.
```

Direct algebra gives

```math
P_sR_z-P_zR_s=\frac{N}{(s-2)(1-z^2)(s^2-4z^2)},\qquad N=s^2-9s+18+(9s-22)z^2 .\qquad(3)
```

So F is locally invertible off the set N = 0.

**The set N = 0 in D is a smooth closed curve E.** For s ≤ 22/9 we have 9s − 22 ≤ 0 and z² < 1, so N ≥ s² − 9s + 18 + 9s − 22 = s² − 4 > 0. For 22/9 < s < 3 and for s > 6, N ≥ (s − 3)(s − 6) > 0. For 3 ≤ s ≤ 6, N = 0 says

```math
z^2=f(s)=\frac{(s-3)(6-s)}{9s-22},
```

and f(s) < 1, because 9s − 22 − (s − 3)(6 − s) = s² − 4 > 0. So E consists of the two arcs z = ±√f(s), which meet at (3, 0) and (6, 0). The gradient of N does not vanish on E: N_z = 2z(9s − 22) for z ≠ 0, and N_s = 2s − 9 = ∓3 at the two end points. **N < 0 exactly inside E.**

**The image of E.** On the arc z = √f(s), 3 < s < 6, direct algebra gives

```math
\frac{dR}{ds}=-\frac{4(s-3)(3s-14)}{z\,(s-2)(s+2)(9s-22)} .\qquad(4)
```

So R rises strictly from 0 at s = 3 to its maximum at s = 14/3, and falls strictly to 0 at s = 6. There z² = f(14/3) = 1/9, z = 1/3, and by (2)

```math
M_1=2,\qquad M_2=\frac8{3\sqrt3},\qquad \frac{M_1}{M_2}=q^*=\frac{3\sqrt3}4 .
```

By (3), P_sR_z = P_zR_s on E, so dP/ds = (P_s/R_s) · dR/ds. Here R_s > 0. For P_s we need the sign of s − 6 + 4z. It is positive exactly if 16 f(s) > (6 − s)², that is 16(s − 3) > (6 − s)(9s − 22), that is 3(3s − 14)(s − 2) > 0, that is s > 14/3. So P_s and dR/ds have opposite signs on both sides of 14/3. **P falls strictly along the arc,** from log(3√3/2) at s = 3 through log 2 at s = 14/3 to log(3√6/4) at s = 6.

So F is injective on this arc. Its image lies in M₁ > M₂ except for the two ends, which lie on the diagonal. The other arc has the mirror image. Hence **F maps E one-to-one onto a simple closed curve C,** and C meets the diagonal only in (3√3/2, 3√3/2) and (3√6/4, 3√6/4). This is the curve of the theorem:

```math
\frac{2M_1}d=\frac{(1+z)(s-2z)^{3/2}}{2(s-2)},\quad\frac{2M_2}d=\frac{(1-z)(s+2z)^{3/2}}{2(s-2)},\quad z=\pm\sqrt{\frac{(s-3)(6-s)}{9s-22}},\quad3\le s\le6 .\qquad(5)
```

**Cusps.** On the open arc the velocity (dP/ds, dR/ds) vanishes only at s = 14/3. Near this point, with t = s − 14/3,

```math
R=\log q^*-\tfrac{27}{320}t^2+\dots,\qquad P=\log2-\tfrac{27}{1600}t^3+\dots
```

(dR/ds has a simple zero there and P_s too, so dP/ds has a double zero.) This is an ordinary cusp. At the ends of the arc z is a good parameter for E, and s is even in z. The velocity there is (P_z, R_z) = (1 − 3/s, 2 − 6/s). It is (½, 1) at s = 6, so C is smooth there. It is zero at s = 3, where

```math
P=\log\tfrac{3\sqrt3}2-\tfrac53z^2+\dots,\qquad R=\tfrac{40}{27}z^3+\dots,
```

again an ordinary cusp. So C is smooth except for **exactly three cusps:** (3√3/2, 3√3/2), (2, 8/(3√3)) and (8/(3√3), 2).

## 4. F is proper

**Claim.** If K is a compact subset of Q, the points of D that F sends into K form a compact set.

*Proof.* Let c ≤ M₁, M₂ ≤ C on K. For z ≥ 0 we have s − 2z > s − 2, so M₁ ≥ √(s − 2)/2. For z ≤ 0 in the same way M₂ ≥ √(s − 2)/2. So s ≤ 2 + 4C². Take a sequence of such points (s, z). A part of it converges to some (s', z') with 2 ≤ s' and |z'| ≤ 1. By symmetry let z' ≥ 0. We must exclude that (s', z') lies on the edge of D.

- *z' = 1 and s' > 2.* Then M₂ → 0, which is impossible, as M₂ ≥ c.
- *s' = 2 and z' < 1.* Then the numerator of M₁ stays positive and M₁ → ∞, which is impossible.
- *s' = 2 and z' = 1.* From M₂ ≤ C we get (1 − z)(s + 2z)^{3/2} ≤ 2C(s − 2). As s + 2z → 4, this gives 1 − z ≤ C(s − 2) from some point on. So s − 2z = (s − 2) + 2(1 − z) ≤ (1 + 2C)(s − 2), and M₁ ≤ (1 + 2C)^{3/2}√(s − 2) → 0, which is impossible. ∎

**Consequence.** C divides Q into an inside and an outside (Q is a copy of the plane, and C is a simple closed curve). Over these two open sets F is proper and locally invertible. So **the number of orbits is finite and constant inside C, and constant outside C.** Moreover, by the usual theory of the degree of a proper map, the difference

```math
\#\{\text{orbits with }N>0\}-\#\{\text{orbits with }N<0\}\qquad(6)
```

is the same for all (M₁, M₂) in Q that are not on C.

## 5. Equal masses

It remains to count at one point on each side. The diagonal M₁ = M₂ = M is convenient. (This case was known. N. Tang and Z. Tao, arXiv:2611.24063, Section 4, treat it with proof, with the parameter q = 1/p.)

**In the symmetry plane,** z = 0: M = s^{3/2}/(2(s − 2)), and (log M)' = (s − 6)/(2s(s − 2)). So M falls from ∞ to 3√6/4 = 1.837… at s = 6 and rises to ∞ again. There are 0, 1, 2 orbits for M <, =, > 3√6/4.

**Off the plane,** let z > 0 and write (1 + z)/(1 − z) = p³ with p > 1. M₁ = M₂ in (2) says p²(s − 2z) = s + 2z. This has one solution:

```math
z=\frac{p^3-1}{p^3+1},\qquad s=\frac{2(p^2+p+1)(p^2+1)}{(p^2-p+1)(p+1)^2},\qquad s-2=\frac{4p^2}{(p^2-p+1)(p+1)^2}>0,
```

```math
M=\frac{2p}{(p+1)^2}\Bigl(\frac{p^2+p+1}{p^2-p+1}\Bigr)^{3/2},\qquad\frac{d\log M}{dp}=-\frac{p-1}{p(p+1)}-\frac{3(p^2-1)}{p^4+p^2+1}<0 .
```

M falls strictly from 3√3/2 = 2.598… at p = 1 to 0 for p → ∞. So with the mirror images there are two orbits off the plane for M < 3√3/2, and none otherwise.

*Sum.* 2 orbits for M < 3√6/4, 3 for M = 3√6/4, 4 for 3√6/4 < M < 3√3/2, and 2 for M ≥ 3√3/2.

## 6. The count

**Theorem.** Two extreme black holes with masses M₁, M₂ > 0 at coordinate distance d have

- **four** circular light orbits if (2M₁/d, 2M₂/d) lies inside the curve C given by (5),
- **three** if it lies on C but is not one of the three cusps,
- **two** if it is one of the three cusps, or lies outside C.

*Proof.* *Off C.* The point (1, 1) has two orbits and (2, 2) has four. So they lie on different sides of C. The diagonal from (1, 1) down to the origin does not meet C, so (1, 1) is outside. Hence there are two orbits everywhere outside and four everywhere inside.

*On C.* A point c of C has exactly one orbit e on E, by Section 3. At the other orbits of c, say n of them, F is locally invertible. Let c be a point near c₀ ∈ C but not on C. As F is proper, all orbits of c lie near the orbits of c₀. So their number is n plus the number a of those near e. On the diagonal the count is done in Section 5: three orbits at (3√6/4, 3√6/4), which is not a cusp, and two at the cusp (3√3/2, 3√3/2). So let e have z ≠ 0, say z > 0. Then R_s ≠ 0, and (R, z) can be used as coordinates near e. For a fixed value of R, (3) gives

```math
\frac{\partial P}{\partial z}\Big|_R=-\frac{P_sR_z-P_zR_s}{R_s},
```

so along a curve of constant R, P is monotone where N does not change its sign.

- *s ≠ 14/3.* By (4) R changes along E at e with non-zero speed, so the curve of constant R crosses E at e, and N changes its sign there. So P has a strict local maximum or minimum on this curve. Keep R fixed and change P a little. On one side there are two solutions near e, on the other side none. Off C the number of orbits is 2 or 4. So n + 0 = 2 and n + 2 = 4, and c₀ has n + 1 = **3** orbits.
- *s = 14/3.* Here R has its strict maximum log q* on E. For R slightly larger than log q* the curve of constant R does not meet E near e, N has one sign on it, and P is strictly monotone. So there is exactly one solution near e. Such points lie outside C, since R > log q* never occurs inside or on C. So n + 1 = 2, and c₀ has n + 1 = **2** orbits. ∎

**In terms of the mass ratio.** Let q = M₁/M₂ ≥ 1. The points with a given q form a curve of constant R. By Section 3 it meets the inside of C exactly if q < q*, and then in one interval m₋(q) < 2M₁/d < m₊(q). The function m₋ rises strictly from 3√6/4 to 2, and m₊ falls strictly from 3√3/2 to 2, for q from 1 to q*. So:

- **Four orbits occur at some coordinate distance d exactly if M₁/M₂ < 3√3/4 = 1.299…,** that is, if the smaller mass is more than 4√3/9 = 0.7698… times the larger one.
- If the coordinate distance is equal to the larger mass, then 2M₁/d = 2, and there are four orbits for every such mass ratio.
- In terms of η = (M₁ − M₂)/(M₁ + M₂) the critical value is (43 − 24√3)/11 = 0.13007….

## 7. Stability

**Theorem.** Inside C exactly one of the four orbits is stable, and the other three are saddles of h. Outside C and on C there is no stable orbit. For M₁ > M₂ the stable orbit lies on the side of the larger mass, z > 0.

*Proof.* Let W = log h = log ρ + 2 log U. At an orbit k = (1 − z²)/(2(s − 2)), and from Section 2

```math
U=\frac{2\rho^2}{s-2},\qquad U_\rho=-\frac{\rho}{s-2},\qquad U_z=0 .
```

Put $`g=3\rho^2(s+2z^2)/(s^2-4z^2)`$. Differentiating U twice gives

```math
U_{\rho\rho}=\frac{g-1}{s-2},\qquad U_{zz}=\frac{2-g}{s-2},\qquad U_{\rho z}=-\frac{6\rho z(1-z^2)}{(s-2)(s^2-4z^2)} .
```

Therefore

```math
\rho^2W_{\rho\rho}=g-\tfrac52,\qquad\rho^2W_{zz}=2-g,\qquad\rho^2W_{\rho z}=-\frac{6\rho z(1-z^2)}{s^2-4z^2},
```

```math
W_{\rho\rho}+W_{zz}=-\frac1{2\rho^2}<0,\qquad W_{\rho\rho}W_{zz}-W_{\rho z}^2=-\frac{N}{2(s^2-4z^2)\rho^4} .\qquad(7)
```

(The last equation is direct algebra with ρ² = s − 1 − z².) So no orbit is a local minimum of h. An orbit with N < 0 is a strict local maximum, and an orbit with N > 0 is a saddle.

*Off C.* For M₁ = M₂ = 3 there are two orbits, both in the plane z = 0, one with s < 3 and one with s > 6. For both N = (s − 3)(s − 6) > 0. So the difference (6) is 2. Outside C there are two orbits, so both have N > 0. Inside C there are four, so three have N > 0 and one has N < 0.

*On C.* The n orbits that are not on E have N > 0: near them there are orbits of the points outside C, which all have N > 0. The orbit e on E is an isolated critical point of W. Change the masses slightly, to a point outside C. Then e is replaced by no orbit (at an ordinary point of C) or by one saddle (at a cusp, for the points considered in Section 6; at the cusp on the diagonal, for M slightly larger than 3√3/2, by the orbit in the plane with s slightly less than 3). The index of the gradient of W around e does not change, so it is 0 or −1. An isolated local maximum has the index +1. So e is not a local maximum.

*The side.* Let z < 0 and N < 0. For fixed z the points with N < 0 form an interval of values s between two points of E, as N is a quadratic function of s with leading coefficient 1. At both ends R < 0, by the mirror image of Section 3, and R is monotone in s. So R < 0, that is M₁ < M₂. In the same way z = 0 gives M₁ = M₂. So for M₁ > M₂ the stable orbit has z > 0. ∎

We do not say that the orbits on E are dynamically unstable. We only say that h has no local maximum there.
