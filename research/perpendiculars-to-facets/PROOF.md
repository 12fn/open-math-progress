# Perpendiculars to the facets of a polytope: the proof

This page belongs to [README.md](README.md), which has the question, the references and the status. Section 1 has the statement, Section 2 the test for a foot, Section 3 the solid in dimension 3 by hand, Section 4 the step to all higher dimensions, Section 5 what stays true, and Section 6 remarks. A proof of the theorem in Lean 4 is in [lean/](lean/). The program [check.py](check.py) tests the numbers with exact fractions.

## 1. The statement

A *polytope* P in ℝⁿ is a bounded intersection of finitely many closed half-spaces, with interior points. Its *facets* are its faces of dimension n − 1. A point x is *good* for a facet F if a perpendicular can be drawn from x to F. This means that the foot of x, its orthogonal projection to the hyperplane of F, lies in F itself.

**Theorem.** For every n ≥ 3 there is a polytope P in ℝⁿ with exactly n + 2 facets such that

- for every n facets some point of P is good for all of them, and
- no point of P is good for all n + 2 facets.

The points in the first part can be taken inside P, with all n feet in the relative interiors of the facets.

## 2. The test for a foot

Let P be given by d_i(x) ≥ 0 for i = 1, …, m, where d_i(x) = u_i·x + b_i, and let every inequality give a facet F_i. The foot of x on the plane d_i = 0 is y = x − (d_i(x)/|u_i|²) u_i. So |u_i|² d_j(y) = L_ij(x) with

L_ij(x) = |u_i|² d_j(x) − (u_i·u_j) d_i(x). (1)

Hence x is good for F_i exactly if L_ij(x) ≥ 0 for all j. These are linear inequalities. In particular the points that are good for F_i form a convex set. If L_ij(x) > 0 for all j ≠ i, then the foot is in the relative interior of F_i. We call x *strictly good* for F_i in this case.

## 3. Dimension 3

Let P be the solid

| facet | inequality | normal | length squared |
|---|---|---|---|
| 1 | d₁ = x − y + 97 ≥ 0 | (1, −1, 0) | 2 |
| 2 | d₂ = 4x + y + z ≥ 0 | (4, 1, 1) | 18 |
| 3 | d₃ = 3y − z ≥ 0 | (0, 3, −1) | 10 |
| 4 | d₄ = −4x + y + z ≥ 0 | (−4, 1, 1) | 18 |
| 5 | d₅ = −x − y + 39 ≥ 0 | (−1, −1, 0) | 2 |

**It is bounded.** d₁ + d₅ ≥ 0 gives y ≤ 68. Then z ≤ 3y ≤ 204, and d₂ + d₄ ≥ 0 gives y + z ≥ 0, so 4y ≥ y + z ≥ 0. So y ≥ 0 and z ≥ −68, and 4|x| ≤ y + z. All five inequalities give facets, because the feet below lie strictly inside the other four half-spaces.

**No point is good for the facets 1, 2, 3, 4.** Such a point satisfies L₁₂, L₂₃, L₃₄, L₄₅ ≥ 0. By (1) these are

- L₁₂ = 2d₂ − 3d₁ = 5x + 5y + 2z − 291,
- L₂₃ = 18d₃ − 2d₂ = 4 (−2x + 13y − 5z),
- L₃₄ = 10d₄ − 2d₃ = 4 (−10x + y + 3z),
- L₄₅ = 18d₅ − 3d₄ = 3 (−2x − 7y − z + 234).

Multiply the four expressions, without the factors 4, 4, 3, by 152, 41, 30 and 189 and add. The coefficients of x, y, z are

- x: 760 − 82 − 300 − 378 = 0,
- y: 760 + 533 + 30 − 1323 = 0,
- z: 304 − 205 + 90 − 189 = 0,

and the constant is −152·291 + 189·234 = −44232 + 44226 = −6. So 0 ≤ −6, a contradiction. This argument does not use that x is in P. No point of the whole space is good for the facets 1, 2, 3, 4.

**Every three facets have a common good point.** Three of the five facets leave out at least one of 1, 2, 3, 4. So it is enough to have four points, each strictly good for four facets:

| point | left out | feet on the other facets |
|---|---|---|
| (0, 20, 20) | 1 | 2: (−80, 160, 160)/9; 3: (0, 8, 24); 4: (80, 160, 160)/9; 5: (9.5, 29.5, 20) |
| (17, 21, 51) | 2 | 1: (−29.5, 67.5, 51); 3: (17, 17.4, 52.2); 4: (161, 187, 457)/9; 5: (17.5, 21.5, 51) |
| (17.25, 21.5, 48.75) | 3 | 1: (−29.125, 67.875, 48.75); 2: (−986, 991, 2953)/72; 4: (1262, 1543, 3505)/72; 5: (17.375, 21.625, 48.75) |
| (0, 38, 60) | 4 | 1: (−29.5, 67.5, 60); 2: (−196, 293, 491)/9; 3: (0, 21.8, 65.4); 5: (0.5, 38.5, 60) |

Each point is inside P. Each foot is on the plane of its facet, and the other four inequalities hold there with > 0. The values are in [check.out](check.out). ∎

## 4. From dimension n to dimension n + 1

Suppose that P in ℝⁿ has m facets, n ≥ 1, m ≥ 3, and

- (A) for any two facets there is a point inside P that is strictly good for all the other m − 2 facets;
- (B) no point of P is good for all m facets.

We build a polytope P′ in ℝⁿ⁺¹ with m + 1 facets and the same two properties. Since the solid of Section 3 has n = 3 and m = 5 = n + 2, this proves the theorem for all n ≥ 3. By (A), the feet show that every inequality gives a facet.

**The idea.** Put P on the ground and build a very high tower over it, with one side over each facet of P. The horizontal sections change slowly from P to a polytope around a ball, with the same normals. There the centre of the ball is good for all sides. The tower leans over strongly. Near the ground the sections look like P, so no point is good for all sides. Higher up no point is good for the ground, because its foot falls outside P.

**The construction.** The polytope P is bounded, so its normals have a positive relation Σ k_i u_i = 0 with all k_i > 0. With a point inside P we get Σ k_i b_i = Σ k_i d_i(x) > 0. Choose r > 0 with r Σ k_i |u_i| < Σ k_i b_i, and put a_i = r|u_i| − b_i. So Σ k_i a_i < 0. For t ≥ 0 let

P_t = { y ∈ ℝⁿ : u_i·y + b_i + t a_i ≥ 0 for all i }.

P_0 is P. P_1 is given by u_i·y + r|u_i| ≥ 0. The ball with radius r around 0 touches all its facets. For y = 0 formula (1) gives L_ij = r|u_i| (|u_i||u_j| − u_i·u_j) > 0 for i ≠ j, since different facets have different normal directions. So 0 is strictly good for all facets of P_1.

If P_t is not empty, then 0 ≤ Σ k_i (b_i + t a_i). So t ≤ T for some number T. The set K of all pairs (y, t) with t ≥ 0 and y ∈ P_t is closed and bounded.

Now choose a vector s ∈ ℝⁿ and a number ε > 0, both later, and put g_i = a_i + u_i·s. With the coordinates (x, z) in ℝⁿ × ℝ and t = εz let P′ be given by

D_i = u_i·x + b_i + g_i t ≥ 0 (the *sides*, i = 1, …, m), and t ≥ 0 (the *base*).

The section of P′ at the height t is P_t − ts, because D_i is the value of inequality i of P_t at y = x + ts. So P′ is bounded.

**The conditions in P′.** The normals are (u_i, εg_i) and (0, ε). Formula (1) gives, up to the factor ε² for the base,

- from side i to side j: |u_i|² D_j − (u_i·u_j) D_i + ε² (g_i² D_j − g_i g_j D_i),
- from side i to the base: |u_i|² t + ε² (g_i² t − g_i D_i),
- from the base to side j: u_j·x + b_j.

For ε = 0 the first line is the condition for P_t at the point y. So for a fixed point (x, t) with t > 0, all strict inequalities of P_t stay true for all small ε > 0.

**P′ has property (A).**

- *The base is one of the two facets left out.* Take t = 1 and y = 0, that is, x = −s. This point is strictly good for all sides if ε is small.
- *Two sides are left out.* Take a point x inside P that is strictly good for the other sides of P. For a small t > 0 it is still inside P′ and strictly good in the sense of ε = 0. Fix this t and take ε small. For the base the condition is u_j·x + b_j > 0, and this holds.

These are finitely many conditions, so one bound for ε is enough, for every fixed s.

**P′ has property (B).** For (y, t) ∈ K let ℓ_ij(y, t) be the value of (1) for P_t at y, and let

ψ(y, t) = t + Σ_{i,j} max(0, −ℓ_ij(y, t)).

This function is continuous, and it is positive on K. For t > 0 this is clear, and for t = 0 it is property (B) of P. So there is c > 0 with ψ ≥ c on K. Let |y| ≤ M for all (y, t) ∈ K. Choose s with |s| > 4M/c. Let C be a bound on K for the sum over i, j of |g_i² D_j − g_i g_j D_i|, and let ε² C < c/2.

Suppose that a point (x, z) of P′ is good for all facets. Let t = εz and y = x + ts, so (y, t) ∈ K.

- It is good for the base. So u_j·x + b_j ≥ 0 for all j, that is, x ∈ P and |x| ≤ M. Also |y| ≤ M. So t|s| = |y − x| ≤ 2M and t < c/2.
- It is good for all sides. So ℓ_ij + ε² (g_i² D_j − g_i g_j D_i) ≥ 0 for all i, j. The sum of all max(0, −ℓ_ij) is then at most ε² C < c/2.

Together ψ(y, t) < c, a contradiction. ∎

## 5. What stays true

**With n + 1 in place of n the statement is true for all polytopes.** This is Theorem 1 of the paper. By Section 2 the points of P that are good for a facet form a convex set, and Helly's theorem applies. The theorem above shows that n + 1 cannot be replaced by n for polytopes with n + 2 facets, if n ≥ 3.

**Simplices.** A polytope with n + 1 facets is a simplex. Its insphere touches every facet in a point of the facet. So the centre of the insphere is good for all facets, and nothing has to be assumed.

**Small n.** For n = 1 the statement is trivial. For n = 2 (triangles and quadrilaterals) the authors proved it, according to the review.

So the conjecture holds for n = 1 and n = 2 and fails for every n ≥ 3. For n ≥ 3 it fails only for polytopes with exactly n + 2 facets.

## 6. Remarks

**Only one set of four.** In the solid of Section 3 every four facets other than 1, 2, 3, 4 have a common good point.

**The numbers 97 and 39.** With the same normals and with p in place of 97 and q in place of 39, the constant in Section 3 is 189·6q − 152·3p. It is negative exactly if p/q > 189/76 = 2.48684…. For p/q = 5/2 the example still works. But then the facets 1, 2, 4 have just one good point, and it is on the surface. For p = 50 and q = 20 four possible points are (0, 10, 10), (10, 10, 30), (9, 11, 25) and (0, 20, 30), and the constant is −120. The numbers 97 and 39 lie between these limits, so that all feet can be inside the facets.

**Dimensions 4 and 5.** Small examples can be found directly. In ℝ⁴ let these six expressions be ≥ 0:

x − y + 97, 4x + y + z − 3w/5, 3y − z − w/5, −4x + y + z, −x − y + 39 + w/5, w.

The section w = 0 is the solid of Section 3. The polyhedron is bounded: four times the first expression plus the third and the fourth is 388 − w/5, so 0 ≤ w ≤ 1940. For each w the normals in (x, y, z) are those of Section 3, so the sections are bounded.

In ℝ⁵ add the terms −v/10 to the fourth and 3v/10 to the sixth expression, and add the condition v ≥ 0. Now the same sum is 388 − w/5 − v/10 ≥ 0. With w ≥ −3v/10 it gives v ≤ 9700, so w is bounded too.

The program checks both with an exact linear programme. For every n facets it finds a strictly good point, and it finds multipliers as in Section 3 that exclude a point for all facets, inside or outside.

**Points outside P.** The theorem stays true if its second part says that no point of the whole space ℝⁿ is good for all facets. Call this property (B*). The solid of Section 3 has it. We show that the construction of Section 4 keeps it, if s is long enough and ε is then small enough. (This remark is not in the Lean proof.)

Let P have (A) and (B*). Let K* be the set of all pairs (y, t) with −1 ≤ t ≤ T + 1 and ℓ_ij(y, t) ≥ −1 for all i, j. It is closed. It is also bounded. For the foot y_i of y on plane i of P_t satisfies all inequalities of P_t up to a fixed error, so it stays in a bounded region. Take two normals that are not parallel, say u_1 and u_2. Then y lies on the line through y_1 in the direction u_1 and on the line through y_2 in the direction u_2. So y stays in a bounded region too.

By (B*) the function |t| + Σ max(0, −ℓ_ij) is positive on K*. So it is ≥ c* there for some c* with 0 < c* ≤ 1. Let |y| ≤ M* for all (y, t) ∈ K* and |x| ≤ M* for all x ∈ P. Choose s with |s| > 4M*/c*.

Suppose that a point (x, z) of ℝⁿ⁺¹ is good for all facets of P′, and let t = εz and y = x + ts.

- The foot on the base lies in P′, so x ∈ P and |x| ≤ M*.
- The foot on side i is (x, z) − λ_i (u_i, εg_i), and it lies in P′. The coordinates x of the points of P′ have a bound that does not depend on ε. So the numbers λ_i have such a bound as well. The height of the foot, t − λ_i ε² g_i, is between 0 and T. And D_i = λ_i (|u_i|² + ε² g_i²).
- So for small ε we have −1 ≤ t ≤ T + 1, and the terms with ε² in the conditions from side to side have a sum below c*/2. Then Σ max(0, −ℓ_ij) < c*/2, and so (y, t) ∈ K*.
- Now |t||s| = |y − x| ≤ 2M*, so |t| < c*/2.

Together |t| + Σ max(0, −ℓ_ij) < c*, a contradiction. ∎
