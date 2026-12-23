# Proofs: three triangles made from cevians

## 1. The setting

Let ABC be a triangle, let D and K be points on the side BC, E and L on CA, F and M on AB, none of them a corner. Put

|BD|/|DC| = δ₁, |CE|/|EA| = δ₂, |AF|/|FB| = δ₃, |BK|/|KC| = u, |CL|/|LA| = v, |AM|/|MB| = w.

All six ratios are positive. (The paper writes λ₁, λ₂, λ₃ where we write δ₁, δ₂, δ₃.) As in the paper let

- N = AK ∩ EF, Q = BL ∩ DF, P = CM ∩ DE,
- R = DN ∩ EQ, S = FP ∩ EQ, T = FP ∩ DN,
- G₁ = BE ∩ CF, G₂ = AD ∩ CF, G₃ = AD ∩ BE.

By Ceva's theorem the lines AK, BL, CM meet in one point H if and only if uvw = 1.

**Coordinates.** We describe a point by three weights (x, y, z) at A, B, C: it is the centre of mass. Only the ratios of the weights matter. Then a line is given by an equation ax + by + cz = 0. For example D = (0, 1, δ₁) and K = (0, 1, u). We also allow points at infinity, where parallel lines meet.

Put k = uvw. We change the scale of the weights: X = x/(uv), Y = y, Z = z/u. Now

K = (0, 1, 1), L = (1, 0, 1), M = (1, k, 0), and

D = (0, 1, p), E = (q, 0, 1), F = (1, r, 0) with p = δ₁/u, q = δ₂/v, r = kδ₃/w.

So p, q, r > 0 and pqr = δ₁δ₂δ₃. Further D = K means p = 1, E = L means q = 1, and F = M means r = k. The lines are

AK: Y = Z, BL: Z = X, CM: Y = kX,

and the lines AD, BE, CF are the zero lines of

a = pY − Z, b = qZ − X, c = rX − Y.

## 2. The theorem for uvw = 1

**Theorem 1.** Let uvw = 1, D ≠ K, E ≠ L and F ≠ M. If δ₁δ₂δ₃ ≠ 1, then the lines G₁S, G₂T, G₃R form a triangle. Its vertices lie on AK, BL and CM: G₂T ∩ G₃R on AK, G₁S ∩ G₃R on BL, G₁S ∩ G₂T on CM. If δ₁δ₂δ₃ = 1, the three lines coincide.

At most one vertex of the triangle can be a point at infinity. Then "on CM" means that G₁S and G₂T are parallel to CM.

*Proof.* Here k = 1, H = (1, 1, 1), and p, q, r are different from 1. Everything is unchanged under the cyclic shift p → q → r → p, X → Y → Z → X, which moves A → B → C → A, D → E → F → D, N → Q → P → N, R → S → T → R and G₁ → G₂ → G₃ → G₁.

*The lines DN, EQ, FP.* We have N = (1 + qr, r, r): it lies on Y = Z, and it is r·E + F, so it lies on EF. So Q = (p, 1 + rp, p) and P = (q, q, 1 + pq). The lines DN, EQ, FP are the zero lines of

a′ = (1 + qr)a + r(1 − p)X, b′ = (1 + rp)b + p(1 − q)Y, c′ = (1 + pq)c + q(1 − r)Z.

For DN put in D and N: a(D) = 0 and X(D) = 0; a(N) = −r(1 − p) and X(N) = 1 + qr. The others follow by the shift.

*The line G₁S.* Put

L₁ = p(1 − q)c − (1 − r)b.

Since b = c = 0 at G₁, also L₁ = 0 there. Now rb + c = qrZ − Y. With this one finds

(1 + pqr)L₁ = pr(1 − q)c′ − (1 − r)b′. (1)

Indeed the right side is pr(1 − q)(1 + pq)c − (1 − r)(1 + rp)b + p(1 − q)(1 − r)(qrZ − Y). Replace the last bracket by rb + c. Then c has the factor p(1 − q)(r + pqr + 1 − r), and b has the factor −(1 − r)(1 + rp − pr + pqr).

So L₁ = 0 at S too. L₁ is not zero everywhere, because b and c are independent. And b′ is not zero at G₁, because b = 0 and Y > 0 there. So G₁ ≠ S. Also EQ ≠ FP, because otherwise L₁ would be a multiple of b′ by (1), but L₁ is zero at G₁ and b′ is not. So S and the line G₁S are defined, and **G₁S is the zero line of L₁.** By the shift, G₂T and G₃R are the zero lines of

L₂ = q(1 − r)a − (1 − p)c, L₃ = r(1 − p)b − (1 − q)a.

*The key identity.* Put W = r(1 − p)X + p(1 − q)Y + q(1 − r)Z and d = 1 − pqr. Multiplying out gives

```math
L_1=d\,X-W,\qquad L_2=d\,Y-W,\qquad L_3=d\,Z-W .\qquad(2)
```

For L₁: the factor of X is pr(1 − q) + (1 − r) = d − r(1 − p), that of Y is −p(1 − q), that of Z is −q(1 − r). W does not change under the shift. So the other two follow.

*The end.* By (2), L₁ − L₂ = d(X − Y). Let d ≠ 0. If a point lies on G₁S and on G₂T, then X = Y there, so it lies on CM. In the same way G₂T and G₃R meet on Y = Z, that is on AK, and G₁S and G₃R meet on Z = X, that is on BL. The three lines have no common point: it would have X = Y = Z, so it would be H, but

L₁(H) = 1 − pqr − r(1 − p) − p(1 − q) − q(1 − r) = (1 − p)(1 − q)(1 − r) ≠ 0.

So no two of the lines coincide either, and they form a triangle.

If d = 0, then L₁ = L₂ = L₃ = −W, and the three lines coincide.

*At infinity.* If two vertices were at infinity, one of the three lines would be the line at infinity. But G₁, G₂, G₃ are ordinary points, inside the triangle ABC. ∎

**Remark 1 (triangles in perspective).** By (2), the line G₁S meets BC (X = 0) on the line W = 0. In the same way G₂T meets CA, and G₃R meets AB, on the line W = 0. By the theorem of Desargues this is the same as saying that the new triangle and ABC are in perspective from a point. This point is H.

**Remark 2.** By (2) the vertices are

(1 − q + qr, r, r) on AK, (p, 1 − r + rp, p) on BL, (q, q, 1 − p + pq) on CM.

So the vertex on CM does not depend on F, the vertex on AK not on D, and the vertex on BL not on E.

## 3. The condition uvw = 1 is needed

**Theorem 2.** Let uvw ≠ 1, D ≠ K, E ≠ L and F ≠ M. Then G₁S, G₂T, G₃R are three different lines, and none of the three points G₂T ∩ G₃R, G₁S ∩ G₃R, G₁S ∩ G₂T lies on AK, BL, CM, respectively.

So for D ≠ K, E ≠ L, F ≠ M and δ₁δ₂δ₃ ≠ 1 each single one of the three statements holds *if and only if* uvw = 1. (If D = K, then G₂, T, G₃, R all lie on AK, so G₂T and G₃R are not two different lines, and there is no triangle, for any uvw. In the same way G₁, S, G₃, R lie on BL if E = L, and G₁, S, G₂, T lie on CM if F = M.)

*Proof.* Now k ≠ 1, p ≠ 1, q ≠ 1, r ≠ k. There is no cyclic shift any more, so we write everything down.

As before N = (1 + qr, r, r) and Q = (p, 1 + rp, p). The point P is (q, kq, 1 + kpq): it lies on Y = kX, and it is kq·D + E. The forms a′ and b′ are as before, and

c′ = (1 + kpq)c + q(k − r)Z,

because c(F) = 0 and Z(F) = 0, and c(P) = −q(k − r) and Z(P) = 1 + kpq. Put

- L₁ = pk(1 − q)c − (k − r)b,
- L₂ = q(k − r)a − (1 − p)c,
- L₃ = r(1 − p)b − (1 − q)a.

Then

- (1 + pqr)L₁ = pr(1 − q)c′ − (k − r)b′,
- (1 + pqr)L₂ = pq(k − r)a′ − (1 − p)c′,
- (1 + pqr)L₃ = qr(1 − p)b′ − (1 − q)a′.

These identities are proved like (1), with rb + c = qrZ − Y, a + pc = prX − Z and b + qa = pqY − X. As in Section 2 the lines G₁S, G₂T, G₃R are defined, and they are the zero lines of L₁, L₂, L₃. (At G₁, G₂, G₃ the forms b′, c′, a′ in this order have the values p(1 − q)Y, q(k − r)Z, r(1 − p)X. They are not zero.)

*The points on CM.* L₁ is not zero at C, since L₁(C) = −q(k − r). The other points of CM are (1, k, t). Here a = pk − t, b = qt − 1, c = −(k − r). So

- L₁ = −(k − r)(pk(1 − q) + qt − 1) is zero for qt = 1 − pk + pqk,
- L₂ = (k − r)(q(pk − t) + 1 − p) is zero for qt = 1 − p + pqk.

These values are equal only if pk = p, that is k = 1. So the two lines meet CM in different points.

*The points on BL.* L₃ is not zero at B, since L₃(B) = −p(1 − q). The other points are (1, t, 1). Here a = pt − 1, b = −(1 − q), c = r − t. So

- L₁ = (1 − q)(pk(r − t) + k − r) is zero for pkt = pkr + k − r,
- L₃ = −(1 − q)(r(1 − p) + pt − 1) is zero for pt = 1 − r + pr, that is pkt = pkr + k − kr.

These are equal only if k = 1.

*The points on AK.* L₃ is not zero at A, since L₃(A) = −r(1 − p). The other points are (t, 1, 1). Here a = −(1 − p), b = q − t, c = rt − 1. So

- L₂ = −(1 − p)(q(k − r) + rt − 1) is zero for rt = 1 + qr − qk,
- L₃ = (1 − p)(r(q − t) + 1 − q) is zero for rt = 1 + qr − q.

These are equal only if k = 1.

So for k ≠ 1 none of the three points lies on its line. If two of the lines, say G₁S and G₂T, were the same line, they would meet CM in the same point. So the three lines are different. ∎

The calculation also shows once more that the vertices lie on the cevians for k = 1.

## 4. The special cases for uvw = 1

- **δ₁δ₂δ₃ = 1** (AD, BE, CF meet in one point too), D ≠ K, E ≠ L, F ≠ M: the three lines coincide, by Theorem 1. There is no triangle.
- **D = K,** but E ≠ L and F ≠ M: then DN = AK = AD. The points G₂, T, G₃, R lie on this line. We have G₂ ≠ T and G₃ ≠ R, since c′(G₂) = q(1 − r)Z ≠ 0 and b′(G₃) = p(1 − q)Y ≠ 0. So G₂T = G₃R = AK. The formula for L₁ is still right, and L₁(H) = (1 − p)(1 − q)(1 − r) = 0, so G₁S passes through H. All three lines pass through H, and there is no triangle. The cases E = L and F = M are the same.
- **Two of these at once,** say D = K and E = L: then G₃ = R = H, and the line G₃R is not defined.

So for uvw = 1 the three lines are defined and form a triangle exactly if D ≠ K, E ≠ L, F ≠ M and δ₁δ₂δ₃ ≠ 1.
