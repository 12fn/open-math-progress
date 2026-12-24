# How many points build a point of a p-convex hull: the proof

This page belongs to [README.md](README.md), which has the question, the references and the status. A second AI session refereed the proof on 24 December 2026; no human expert has read it. Lemmas 1 and 2, Theorem 1 with its corollary, and Theorems 2, 3 and 4 are also proved in Lean 4, see [lean/](lean/). Section 1 has the statement, Section 2 describes the hull by coefficients, Section 3 is the proof, Section 4 shows that n + 1 is sharp, Section 5 treats sets without 0 in the hull, and Section 6 has remarks.

Throughout, 0 < p < 1, and A is a non-empty subset of ℝⁿ, finite or infinite.

## 1. The statement

A set B in ℝⁿ is *p-convex* if λx + μy lies in B for all x, y in B and all λ, μ ≥ 0 with λᵖ + μᵖ = 1. The *p-convex hull* p-conv(A) is the intersection of all p-convex sets that contain A. A *p-convex combination* of the **different** points P₁, …, P_m is a sum λ₁P₁ + … + λ_mP_m with λ_i ≥ 0 and λ₁ᵖ + … + λ_mᵖ = 1.

**Theorem 1.** Let 0 lie in p-conv(A). Then every point of p-conv(A) is a p-convex combination, with positive coefficients, of affinely independent points of A.

**Corollary.** If 0 lies in p-conv(A), every point of p-conv(A) is a p-convex combination of at most n + 1 points of A.

The corollary follows, because ℝⁿ has at most n + 1 affinely independent points. More exactly, the number is at most d + 1, where d is the dimension of the affine hull of A.

## 2. The hull by coefficients

Lemma 1 is known: it is part of Proposition 3 in the paper of J. Bastero, J. Bernués and A. Peña (1995), see the [README](README.md#what-was-asked). We give a proof to be complete.

**Lemma 1.** p-conv(A) is the set H of all sums λ₁P₁ + … + λ_mP_m with different points P_i of A, λ_i ≥ 0, not all λ_i = 0, and λ₁ᵖ + … + λ_mᵖ ≤ 1.

*Proof.* (a) *p-conv(A) ⊆ H.* H contains A. It is p-convex: let x = Σ a_iP_i and y = Σ b_iP_i be in H, written with the same points (add coefficients 0), and let λᵖ + μᵖ = 1. Then λx + μy has the coefficients λa_i + μb_i. They are not all 0. For s, t ≥ 0 we have (s + t)ᵖ ≤ sᵖ + tᵖ. So the sum of their p-th powers is at most λᵖ Σ a_iᵖ + μᵖ Σ b_iᵖ ≤ λᵖ + μᵖ = 1.

(b) *Every p-convex set B ⊇ A contains all p-convex combinations of points of A.* This goes by induction on the number m of points. For m = 1 the coefficient is 1. For the step let r = (λ₂ᵖ + … + λ_mᵖ)^(1/p). If r = 0, the sum is P₁. If r > 0, then y = Σ_{i≥2} (λ_i/r) P_i is in B by induction, and λ₁P₁ + ry is in B, because λ₁ᵖ + rᵖ = 1.

(c) *If x is in the p-convex set B and 0 < t ≤ 1, then tx is in B.* The numbers a + (1 − aᵖ)^(1/p) for 0 ≤ a ≤ 2^(−1/p) go continuously from 1 to q = 2^(1−1/p) < 1. So for q ≤ t ≤ 1 there are λ, μ ≥ 0 with λᵖ + μᵖ = 1 and λ + μ = t, and tx = λx + μx is in B. Any t in (0, 1] is a product of finitely many numbers in [q, 1].

(d) *H ⊆ p-conv(A).* Let x = Σ λ_iP_i be in H, s = Σ λ_iᵖ and r = s^(1/p). Then 0 < r ≤ 1. By (b) the point x/r is in every p-convex set B ⊇ A, and by (c) so is x. ∎

**Lemma 2.** 0 lies in p-conv(A) if and only if 0 lies in the ordinary convex hull of A.

*Proof.* Both mean that 0 = Σ c_iP_i with c_i ≥ 0, not all 0. Multiply the coefficients by a positive number to get Σ c_i = 1 or Σ c_iᵖ = 1. ∎

## 3. The proof of Theorem 1

Let x be in p-conv(A). By Lemma 1 there are different points P₁, …, P_m of A and coefficient vectors l, c with

- x = Σ l_iP_i, l_i ≥ 0, and f(l) ≤ 1, where f(l) = Σ l_iᵖ;
- 0 = Σ c_iP_i, c_i ≥ 0, and Σ c_i > 0.

(Take the points used for x and those used for 0 together, and add coefficients 0.) Only these m points are needed from now on. For a vector e in ℝᵐ write Pe = Σ e_iP_i and u(e) = Σ e_i. The *support* of e is the set of all i with e_i ≠ 0. Points P_i, i ∈ S, are affinely independent exactly if the only e with support in S, Pe = 0 and u(e) = 0 is e = 0. In this case we call S *independent*. Subsets of independent sets are independent.

Let G be the set of all l ∈ ℝᵐ with l_i ≥ 0, Pl = x, f(l) ≤ 1, and independent support. We show that G is compact and not empty, and that a point of G where u is largest has f = 1. This proves the theorem.

We use this step several times.

> **(S)** Let D be a set of indices, let a_i > 0 for i ∈ D, and let e_j > 0 for some j ∈ D. Let r be the smallest of the numbers a_i/e_i over all i ∈ D with e_i > 0. Then r > 0, a_i − re_i ≥ 0 for all i ∈ D, and one of these numbers is 0.

**Step 1: G is not empty.** Among all l with l_i ≥ 0, Pl = x and f(l) ≤ 1 take one with the smallest support. Suppose that its support D is not independent. Then there is e ≠ 0 with support in D, Pe = 0 and u(e) = 0. So e has a positive and a negative coordinate. By (S), for e and for −e, there are r, s > 0 such that l − re and l + se have no negative coordinate, and both have a smaller support than l. Now l lies between them: l = (s/(r+s)) (l − re) + (r/(r+s)) (l + se). Each t ↦ tᵖ is concave on [0, ∞), so f is concave there, and

(s/(r+s)) f(l − re) + (r/(r+s)) f(l + se) ≤ f(l) ≤ 1.

So f is at most 1 at one of the two points. This contradicts the choice of l.

**Step 2: G is compact.** If l is in G, then l_iᵖ ≤ 1 and so 0 ≤ l_i ≤ 1. G is also closed: the conditions l_i ≥ 0, Pl = x and f(l) ≤ 1 are closed, because f is continuous. The vectors with independent support form the union of the finitely many subspaces {l : l_i = 0 for all i ∉ S} with S independent.

**Step 3: a direction that increases u.** *Let l be in G. Then there is d with Pd = 0, u(d) > 0, d_i ≥ 0 whenever l_i = 0, and such that the union of the supports of l and d is independent.*

The vector c has the first three properties. Among all d with these three properties take one with the smallest set D = {i : l_i = 0, d_i ≠ 0}. Then d_i > 0 on D. Suppose that the union of the supports of l and d is not independent. Then there is e ≠ 0 with support in this union, Pe = 0 and u(e) = 0. The support of l is independent, so e_i ≠ 0 for some i ∈ D. Replace e by −e if necessary, so that e_i > 0. By (S) there is r > 0 such that d' = d − re is ≥ 0 on D and has a zero there. Then Pd' = 0 and u(d') = u(d) > 0. At indices outside D with l_i = 0, both d_i and e_i are 0. So d' has the three properties, and its set D is smaller. This is a contradiction.

**Step 4: the end.** The continuous function u has a largest value on the compact set G, say at l. Suppose that f(l) < 1. Take d from Step 3 and look at l + sd for small s > 0. If l_i > 0, then l_i + sd_i > 0 for small s. If l_i = 0, then l_i + sd_i = sd_i ≥ 0. Further P(l + sd) = x, f(l + sd) < 1 for small s, and the support is contained in an independent set. So l + sd is in G, but u(l + sd) = u(l) + s u(d) > u(l). This is a contradiction. So f(l) = 1, and x = Σ l_iP_i, over the indices with l_i > 0, is the required combination. ∎

**Where the condition on 0 is used.** Only in Step 3, to have one direction c at all. If 0 is not in the hull, there is no such c. Then u is bounded on the set of all l ≥ 0 with Pl = x, and f may stay below 1.

**A picture of the proof.** The representations l ≥ 0 of x form a polyhedron. Its corners use linearly independent points. On an edge the points in use have only one linear relation up to a factor, so there are at most n + 1 of them. (They are affinely independent if u is not constant on the edge. Three points on a line that misses 0 can give an edge where u is constant.) The concave function f is at most 1 at some corner. The polyhedron is unbounded, because multiples of c can be added, and f grows beyond all bounds on an unbounded edge. A walk along edges from the corner to an unbounded edge must reach the value 1. This was the first form of the proof, and it gives the corollary. The form above avoids facts about polyhedra and also gives the affine independence. Its last step, along an edge that increases a linear function, is the step of the simplex method in linear programming.

## 4. The number n + 1 is sharp

**Theorem 2.** For every n ≥ 1 there is a set A of n + 1 points in ℝⁿ with 0 in p-conv(A), such that 0 is no p-convex combination of fewer than n + 1 points of A.

*Proof.* Let A consist of the unit vectors e₁, …, e_n and of v = (−1, …, −1). Their sum is 0, so 0 is in p-conv(A) by Lemma 2. Let 0 = Σ λ_ie_i + λv with coefficients ≥ 0. The i-th coordinate says λ_i = λ. So all coefficients are equal. They are not all 0, so all are positive. ∎

The same holds for the vertices of any simplex with 0 in its interior.

## 5. Without 0 in the hull

**Theorem 3.** Suppose that a linear function φ satisfies φ(P) ≥ δ > 0 for all P in A. Then for every m there is a point of p-conv(A) that is no p-convex combination of m or fewer points of A.

*Proof.* Consider a p-convex combination x of k ≤ m points of A. Some coefficient has λ_iᵖ ≥ 1/k ≥ 1/m. So φ(x) ≥ δλ_i ≥ δ m^(−1/p). But for P in A the hull contains tP for all t in (0, 1], by (c) in Section 2, and φ(tP) = tφ(P) is as small as we like. ∎

A closed set A that is bounded and does not have 0 in its convex hull has such a φ. So **for a finite or compact set A there is a bound on the number of points if and only if 0 lies in p-conv(A)**, and then n + 1 is a bound. For other sets this can be different: the interval A = (0, 1] on the line is its own hull, 0 is not in it, and one point is always enough.

In Theorem 3 the point itself may be no p-convex combination of different points of A at all. The simplest example is A = {1} on the line (the paper of 1995 has this remark for any single point). The hull is (0, 1], but the only p-convex combination of one point is 1. One can ask about the points that do have such a combination. Here too n + 1 is not enough.

**Theorem 4.** For every m ≥ 1 there are m + 1 positive numbers and a p-convex combination of all of them that is no p-convex combination of fewer of them.

*Proof.* If k numbers λ_i ≥ 0 have Σ λ_iᵖ = 1, then Σ λ_i ≥ k^(1−1/p). This is the inequality between the mean and the power mean for the numbers λ_iᵖ and the exponent 1/p > 1. The bound k^(1−1/p) decreases in k. Take the numbers 1, 1 + ε, …, 1 + mε and the coefficients λ_i = (m + 1)^(−1/p). Their combination is at most (1 + mε)(m + 1)^(1−1/p). For small ε this is smaller than m^(1−1/p). But a p-convex combination of at most m of the numbers is at least Σ λ_i ≥ m^(1−1/p). ∎

For p = 1/2 and m = 2 the numbers 1, 1.1, 1.2 are an example: with the coefficients 1/9, 1/9, 1/9 they give 11/30, and two of them give at least 1/2.

## 6. Remarks

**If sums below 1 are allowed.** By Lemma 1 one can also use coefficients with Σ λ_iᵖ ≤ 1. Then n points are enough for every x ≠ 0 of the hull, for every set A. This is Theorem 1 of J. Bastero, J. Bernués and A. Peña (1995), who prove it with Jacobians. Here is a shorter argument. *Proof.* Take a representation of x with f ≤ 1 and the smallest support D. If the points P_i, i ∈ D, are linearly dependent, there is e ≠ 0 with support in D and Pe = 0. If e has coordinates of both signs, continue as in Step 1. If not, let e_i ≥ 0 for all i. Then l − re with r from (S) has a smaller support, and f does not grow. Both contradict the choice of l. ∎ If one splits a coefficient λ > 0 into k parts, the sum of the p-th powers takes every value from λᵖ to k^(1−p) λᵖ, and this grows beyond all bounds with k. So the sum can be made exactly 1. So the bound also means: if points may be repeated in the combination, the points of the hull other than 0 need only n different points. The question of this page is about different points and Σ λ_iᵖ = 1.

**Small dimensions.** The review quotes the bound 2n − 1. For n = 2 this is 3 = n + 1. So, if the review quotes the bound rightly, the question was open only for n ≥ 3. For n = 1 the bound 2n − 1 = 1 cannot be right as printed: for A = {−1, 1} the point 0 needs two points. The bound 2n + 1 is easy: take at most n points for x ≠ 0 with a sum at most 1, and add a multiple of a combination of at most n + 1 points that gives 0.

**Other functions.** Section 3 uses only this about t ↦ tᵖ: it is continuous and concave on [0, ∞), it is 0 at 0 and not negative, and it is larger than 1 somewhere. So the same proof works for any such φ: if x = Σ l_iP_i with l_i ≥ 0 and Σ φ(l_i) ≤ 1, and if 0 lies in the convex hull of the P_i, then x also has such a representation with affinely independent points and Σ φ(l_i) = 1. For φ(t) = t it gives the theorem of Carathéodory for convex hulls that contain 0. This remark is not in Lean.
