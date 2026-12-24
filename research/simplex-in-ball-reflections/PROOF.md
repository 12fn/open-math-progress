# A simplex in a ball, and mirror images in its facets: the proof

This page belongs to [README.md](README.md), which has the question, the references and the status. Section 1 has the statements, Section 2 one formula, Section 3 the main inequality, Section 4 the proofs, Section 5 examples that show that the constants are best possible, and Section 6 the way from Egan's inequality to the same conjecture. The theorem of Section 1 is also proved in Lean 4 ([lean/](lean/)), by the proof of Sections 2 to 4. The remark on boundary points at the end of Section 4, and Sections 5 and 6, are not in Lean. The program [check.py](check.py) tests the formulas with exact fractions.

## 1. The statements

Let n ≥ 2, and let Δ be a simplex in ℝⁿ with the vertices v₀, …, v_n, not flat. The *facet* f_i is the side opposite to v_i, and r_i is the mirror reflection in the hyperplane of f_i. Let B be a closed ball with centre c and radius R that contains Δ. The centre c need not lie in Δ.

**Theorem.**

- (a) For every x ∈ Δ there is an i with |r_i(x) − c|² ≤ |x − c|² + (4/n²)(R² − |x − c|²). As n ≥ 2, the right side is at most R². So **r_i(x) ∈ B**.
- (b) There is a point x ∈ Δ with r_i(x) ∈ B for all i.
- (c) The feet of the perpendiculars from c to the n + 1 hyperplanes lie in one ball of radius R/2.
- (d) Let x be an interior point of Δ. Then some vertex v_i can be replaced by x such that the sphere through the vertices of the new simplex is not smaller than the sphere through v₀, …, v_n.

These are the four statements of A. Vince, as the review quotes them: (a) contains statement (2), (b) is (3), and (d) is (4). If B is the smallest ball that contains Δ, then (c) is (1): R(Δ) ≥ 2R(Δ̄), where Δ̄ has the feet as vertices.

## 2. One formula

For a point y let ℓ_i(y) be its signed distance to the hyperplane of f_i, positive on the side of v_i. Let u_i be the unit normal vector on this side, and H_i = ℓ_i(v_i) > 0 the height of the simplex over f_i. The numbers ℓ_i(y)/H_i are the barycentric coordinates of y: their sum is 1, and Σ (ℓ_i(y)/H_i) v_i = y. A point y lies in Δ exactly if ℓ_i(y) ≥ 0 for all i.

Fix x ∈ Δ and write d_i = ℓ_i(x) ≥ 0 and h_i = ℓ_i(c). We have r_i(x) = x − 2d_i u_i and (x − c)·u_i = d_i − h_i. So |r_i(x) − c|² = |x − c|² − 4d_i(d_i − h_i) + 4d_i², that is

|r_i(x) − c|² = |x − c|² + 4 d_i h_i. (1)

As R² − |x − c|² ≥ 0, the image r_i(x) is certainly in B if h_i ≤ 0.

## 3. The main inequality

**Lemma.** Suppose that h_i > 0 for all i, and let m be the smallest of the numbers d_i h_i. Then n² m ≤ R² − |x − c|².

*Proof.* Write λ_i = d_i/H_i ≥ 0 and μ_i = h_i/H_i > 0. Both have the sum 1, and Σ λ_i v_i = x. All vertices are in B, so

R² ≥ Σ λ_i |v_i − c|² = |x − c|² + Σ λ_i |v_i − x|². (2)

In the direction u_i the vector v_i − x has the component H_i − d_i = H_i(1 − λ_i). So |v_i − x|² ≥ H_i²(1 − λ_i)². Further λ_i H_i² = d_i h_i/μ_i ≥ m/μ_i. This gives

R² − |x − c|² ≥ Σ λ_i H_i² (1 − λ_i)² ≥ m Σ (1 − λ_i)²/μ_i ≥ m (Σ (1 − λ_i))² / Σ μ_i.

The last step is the inequality of Cauchy and Schwarz. The sum of the n + 1 numbers 1 − λ_i is n, and Σ μ_i = 1. ∎

## 4. The proofs

**(a)** If some h_i ≤ 0, then (1) gives |r_i(x) − c|² ≤ |x − c|². Otherwise take an i with the smallest d_i h_i and use the Lemma in (1).

**(b)** *Suppose first that some h_j ≤ 0.* Then x = v_j will do. For i ≠ j the point v_j lies in the hyperplane of f_i, so r_i(v_j) = v_j ∈ B. For i = j use (1) with h_j ≤ 0.

*Now let h_i > 0 for all i.* We choose x such that all products d_i h_i are equal. Let x be the point with the barycentric coordinates λ_i = t/(H_i h_i), where t > 0 is chosen such that their sum is 1. It lies in Δ, and d_i h_i = λ_i H_i h_i = t for all i. By the Lemma 4t ≤ n² t ≤ R² − |x − c|². So (1) gives |r_i(x) − c| ≤ R for all i.

**(c)** Take x from (b). A reflection does not change distances, and r_i(r_i(x)) = x. So |r_i(c) − x| = |c − r_i(x)| ≤ R. The foot of the perpendicular from c is p_i = (c + r_i(c))/2. Let z = (c + x)/2. Then p_i − z = (r_i(c) − x)/2, and |p_i − z| ≤ R/2.

**(d)** Now let B be the ball whose sphere goes through all vertices, and let x be an interior point of Δ. Then d_i > 0 for all i. Let i be the index from (a). The points v_j (j ≠ i) and x are the vertices of a simplex that is not flat. The centre of its sphere has the same distance from all v_j with j ≠ i, so it is c + s u_i for some real s. Let R′ be its radius. For j ≠ i we have (v_j − c)·u_i = −h_i, so

R′² = |v_j − c − s u_i|² = R² + 2s h_i + s², and R′² = |x − c − s u_i|² = |x − c|² − 2s(d_i − h_i) + s².

The difference of the two is R² − |x − c|² = −2s d_i. So s ≤ 0. By (a) and (1), 4d_i h_i ≤ R² − |x − c|² = −2s d_i, so 2h_i + s ≤ 0. Therefore R′² − R² = s(2h_i + s) ≥ 0. ∎

*Points on the boundary in (d).* If x is not a vertex and lies on a facet, some of the new simplices are flat. The statement stays true if a flat simplex counts as one with infinite radius. If flat ones are left out, it can fail: for the triangle (−1, 0), (1, 0), (0, 2) and x = (0, 0), the old radius is 5/4, and the two triangles that are not flat have the radius √5/2 < 5/4.

## 5. The constants

**The constant 4/n² in (a) cannot be smaller.** Let Δ be regular with centre x = c, and let B be the ball through the vertices. Then d_i = h_i = R/n for all i. So |r_i(x) − c|² = 4R²/n², which is the right side of (a).

**The factor 2 in statement (1) cannot be larger, in any dimension.** For n = 2 take the triangle (1, 0), (−1, 0), (0, 1). The smallest ball has centre 0 and radius 1. Two of the feet are (−1/2, 1/2) and (1/2, 1/2), at distance 1. For n ≥ 3 let 0 < ε < 1 and β² = 1 − ε², and let w₃, …, w_{n+1} be the vertices of a regular simplex in ℝⁿ⁻² with centre 0 and |w_j| = 1. Take the vertices (1, 0, 0), (−1, 0, 0) and (0, β, εw_j). They have distance 1 from 0, and the first two are opposite to each other. So the smallest ball has centre 0 and radius 1. The hyperplanes that miss one of the first two vertices are {±y₁ + y₂/β = 1}. The feet of 0 on them are s(±1, 1/β, 0) with s = β²/(1 + β²). Their distance is 2s, and it tends to 1 for ε → 0. So the smallest ball around the feet has radius at least s, which tends to 1/2.

## 6. The conjecture follows from Egan's inequality

**Egan's inequality.** Let n ≥ 2, and let T be a simplex in ℝⁿ that is not flat. Let its inscribed sphere have centre I and radius r, and the sphere through its vertices centre O and radius ρ. Then

|OI|² ≤ (ρ − nr)(ρ + (n − 2)r) = ρ² − 2ρr − n(n − 2)r².

For n = 2 this holds with equality (Chapple 1746, Euler 1765). For n = 3 it was proved by Grace (1918) and Danielsson (1952). Greg Egan conjectured it for all n in 2014, and Sergei Drozdov proved it in 2023 ([arXiv:2310.10816v2](https://arxiv.org/abs/2310.10816v2), Theorem 3.2). This is a preprint. We quote the theorem and did not check its proof. Sections 1 to 5 do not depend on it. We use only the weaker inequality

|OI|² ≤ ρ² − 2ρr. (3)

If some h_i ≤ 0, then statement (2) is clear by formula (1). So in all three steps let c be an interior point of Δ.

**Step 1: statement (3) of Vince, if all vertices lie on the sphere of B.** Let x be the point of Section 4(b), with d_i h_i = t for all i. Let a > 0 be given by a² = t + |x − c|²/4, and let S be the set of all points y with |y − c| + |y − x| ≤ 2a. This is an ellipsoid of revolution with the foci c and x (a ball if x = c). Its half axes are a in the direction of the foci and √t in the other directions. A hyperplane with both foci on the same side is tangent to S exactly if the product of its distances from the foci is t. So S is tangent to the hyperplanes of all facets.

Now take the polar bodies with respect to c: the polar body of M is the set of all z with (z − c)·(y − c) ≤ 1 for all y ∈ M.

- The polar body of Δ is a simplex T, because c is an interior point of Δ. Its facets have the distance 1/|v_i − c| = 1/R from c. So the inscribed sphere of T has centre c and radius r = 1/R.
- As c is a focus of S, the polar body of S is a ball. Its radius is ρ = a/t, and its centre O has the distance |x − c|/(2t) from c. (Put c = 0 and m = x/2. The largest value of z·y for y ∈ S is z·m + √(t|z|² + (z·m)²). It is 1 exactly if t|z|² + 2z·m = 1, that is |z + m/t|² = (t + |m|²)/t² = a²/t².) As S is tangent to the hyperplanes of the facets of Δ, the vertices of T lie on the sphere of this ball.

So ρ² − |Oc|² = (a² − |x − c|²/4)/t² = 1/t, and (3) says 1/t ≥ 2ρr = 2a/(tR). So 2a ≤ R, that is 4t ≤ R² − |x − c|². By (1), r_i(x) ∈ B for all i.

**Step 2: statement (2), if all vertices lie on the sphere of B.** Let x₀ be the point from Step 1, and let B_i be the ball with radius R around r_i(c). A point y is in B_i exactly if r_i(y) ∈ B. So x₀ is in all B_i. The facet f_i is in B_i, because r_i(y) = y ∈ B for its points y. As B_i is convex, it contains the convex hull of x₀ and f_i. These n + 1 sets cover Δ. So every x ∈ Δ lies in some B_i.

**Step 3: statement (2) for every ball B that contains Δ.** Assume that r_i(x) ∉ B for all i. Then by (1) d_i h_i > K for all i, where K = (R² − |x − c|²)/4. So all d_i are positive, x is an interior point of Δ, and K > 0. Let S be the ellipsoid of the points y with |y − c| + |y − x| ≤ R. It has the half axes R/2 and √K. As all products are larger than K, no hyperplane of a facet meets S, and S lies in the interior of Δ. Now move every vertex v_i away from c on the ray from c through v_i, until it is on the sphere of B. The new simplex Δ′ contains Δ, because c is in both. So S lies in the interior of Δ′ too, and for Δ′ all products are also larger than K. By (1), all mirror images of x in the facets of Δ′ are outside B. This contradicts Step 2. ∎

By the theorem of Vince, the other three statements are equivalent to statement (2). (They also have direct proofs in Section 4.)

**Remark: the constant 4/n² from Egan's inequality.** The full inequality gives also part (a) of the theorem. Write q = n(n − 2). In Step 1 it says 1/t ≥ 2a/(tR) + q/R², that is 2aR ≤ R² − qt. As a ≥ √t, this gives qt + 2R√t − R² ≤ 0, that is (n√t − R)((n − 2)√t + R) ≤ 0. So n²t ≤ R². Now square 2aR ≤ R² − qt and use 4a² = 4t + |x − c|². The result is

R² − |x − c|² ≥ (4 + 2q)t − q²t²/R² = n²t + (n − 2)² t (1 − n²t/R²) ≥ n²t.

Steps 2 and 3 then work in the same way. By (1), the inequality in (a) for a point y and the index i says n² ℓ_i(y) h_i + |y − c|² ≤ R². The set of these y is convex and contains f_i. In Step 3 take K = (R² − |x − c|²)/n² and the ellipsoid with the half axes √(K + |x − c|²/4) and √K.
