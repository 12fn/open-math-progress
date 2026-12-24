import Mathlib

/-!
# A simplex in a ball, and reflections in its facets

A. Vince (A simplex contained in a sphere, J. Geom. 89 (2008) 169-178) stated four equivalent
conjectures about a simplex `Δ` with vertices `v₀, …, v_n` in `ℝⁿ`, `n ≥ 2`, and proved them for
`n = 2`. They are proved here for all `n ≥ 2`. `B` is a closed ball with centre `c` and radius `R`
that contains `Δ`, and `r_i` is the reflection in the facet opposite to `v_i`.

* `exists_reflection_mem`: for every `x ∈ Δ` some `r_i x` lies in `B` (statement 2).
* `exists_forall_reflection_mem`: for one `x ∈ Δ` all `r_i x` lie in `B` (statement 3).
* `feet_mem_closedBall`: the feet of the perpendiculars from `c` to the facets lie in a ball of
  radius `R / 2` (statement 1).
* `circumradius_le_replace`: if `x` is an interior point of `Δ`, then a vertex can be replaced by `x`
  such that the circumradius does not become smaller (statement 4).

The first one follows from a stronger inequality, `exists_dist_reflection_sq_le`: some `i` has
`|r_i x - c|² ≤ |x - c|² + 4 (R² - |x - c|²) / n²`.
-/

open Set Finset EuclideanGeometry
open scoped RealInnerProductSpace
noncomputable section
namespace SimplexInBall

variable {n : ℕ} [NeZero n]

/-- `n`-dimensional Euclidean space. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The hyperplane through all vertices except `v_i`. -/
abbrev facet (s : Affine.Simplex ℝ (E n) n) (i : Fin (n + 1)) : AffineSubspace ℝ (E n) :=
  affineSpan ℝ (Set.range (s.faceOpposite i).points)

/-- The vertices as an affine basis; `(basis s).coord i` is the `i`-th barycentric coordinate. -/
def basis (s : Affine.Simplex ℝ (E n) n) : AffineBasis (Fin (n + 1)) ℝ (E n) :=
  ⟨s.points, s.independent, by
    rw [s.independent.affineSpan_eq_top_iff_card_eq_finrank_add_one]; simp⟩

omit [NeZero n] in
@[simp] lemma basis_apply (s : Affine.Simplex ℝ (E n) n) (i : Fin (n + 1)) :
    basis s i = s.points i := rfl

omit [NeZero n] in
lemma mem_hull (s : Affine.Simplex ℝ (E n) n) (x : E n) :
    x ∈ convexHull ℝ (Set.range s.points) ↔ ∀ i, 0 ≤ (basis s).coord i x := by
  have := (basis s).convexHull_eq_nonneg_coord
  change convexHull ℝ (Set.range s.points) = _ at this
  rw [this]; rfl

/-- The altitude vector `a` from the facet to `v_i`: reflection and projection move a point along `a`. -/
lemma frame (s : Affine.Simplex ℝ (E n) n) (i : Fin (n + 1)) : ∃ a : E n, a ≠ 0 ∧
    (∀ y, reflection (facet s i) y = y - (2 * (basis s).coord i y) • a) ∧
    (∀ y, (orthogonalProjection (facet s i) y : E n) = y - (basis s).coord i y • a) ∧
    (∀ y z, ⟪y - z, a⟫ = ((basis s).coord i y - (basis s).coord i z) * ‖a‖ ^ 2) := by
  set S := facet s i with hS
  set f : E n := (orthogonalProjection S (s.points i) : E n) with hf
  have hfS : f ∈ S := orthogonalProjection_mem _
  set a : E n := s.points i - f with ha
  have haS : a ∈ S.directionᗮ := by
    have := vsub_orthogonalProjection_mem_direction_orthogonal S (s.points i)
    simpa [ha, hf] using this
  have hv : ∀ j, j ≠ i → s.points j ∈ S := fun j hj => by
    apply subset_affineSpan
    rw [Affine.Simplex.range_faceOpposite_points]
    exact ⟨j, hj, rfl⟩
  have ha0 : a ≠ 0 := by
    intro h0
    have h1 : s.points i ∈ S := by rw [sub_eq_zero.mp h0]; exact hfS
    rw [hS, facet, Affine.Simplex.range_faceOpposite_points] at h1
    have h2 := s.independent.notMem_affineSpan_sdiff i Set.univ
    rw [← Set.compl_eq_univ_sdiff] at h2
    exact h2 h1
  have hp : ∀ y, y - (basis s).coord i y • a ∈ S := by
    intro y
    have h1 := (basis s).linear_combination_coord_eq_self y
    have h2 := (basis s).sum_coord_apply_eq_one y
    have h3 : y - (basis s).coord i y • a
        = (∑ j, (basis s).coord j y • ((if j = i then f else s.points j) - f)) + f := by
      have e1 : ∀ j, (basis s).coord j y • ((if j = i then f else s.points j) - f)
          = (basis s).coord j y • s.points j - (basis s).coord j y • f
            - (if j = i then (basis s).coord i y • a else 0) := by
        intro j
        split_ifs with h
        · subst h; simp [ha, smul_sub]
        · simp [smul_sub]
      simp_rw [e1, Finset.sum_sub_distrib, ← Finset.sum_smul, h2]
      simp only [basis_apply] at h1
      rw [h1, one_smul, Finset.sum_ite_eq' Finset.univ i, if_pos (Finset.mem_univ i)]
      abel
    rw [h3]
    refine AffineSubspace.vadd_mem_of_mem_direction (Submodule.sum_mem _ fun j _ => ?_) hfS
    refine Submodule.smul_mem _ _ ?_
    split_ifs with h
    · simp
    · exact AffineSubspace.vsub_mem_direction (hv j h) hfS
  have hd : ∀ y, y = ((basis s).coord i y • a) +ᵥ (y - (basis s).coord i y • a) := by
    intro y; simp
  refine ⟨a, ha0, fun y => ?_, fun y => ?_, fun y z => ?_⟩
  · conv_lhs => rw [hd y]
    rw [reflection_orthogonal_vadd (hp y) (Submodule.smul_mem _ _ haS)]
    simp only [vadd_eq_add, two_mul, add_smul]; abel
  · conv_lhs => rw [hd y]
    rw [orthogonalProjection_vadd_eq_self (hp y) (Submodule.smul_mem _ _ haS)]
  · have h1 := AffineSubspace.vsub_mem_direction (hp y) (hp z)
    have h2 := (Submodule.mem_orthogonal _ _).mp haS _ h1
    have h3 : y - z = ((y - (basis s).coord i y • a) -ᵥ (z - (basis s).coord i z • a))
        + ((basis s).coord i y - (basis s).coord i z) • a := by
      simp only [vsub_eq_sub, sub_smul]; abel
    rw [h3, inner_add_left, h2, real_inner_smul_left, real_inner_self_eq_norm_sq, zero_add]

omit [NeZero n] in
/-- The distance of a mirror image from `c`. -/
lemma dist_sq {a x c : E n} {l m : ℝ} (h : ⟪x - c, a⟫ = (l - m) * ‖a‖ ^ 2) :
    ‖x - (2 * l) • a - c‖ ^ 2 = ‖x - c‖ ^ 2 + 4 * (l * m * ‖a‖ ^ 2) := by
  have : x - (2 * l) • a - c = (x - c) - (2 * l) • a := by abel
  rw [this, norm_sub_sq_real, real_inner_smul_right, h, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

omit [NeZero n] in
/-- The main inequality. `l`, `m` are the barycentric coordinates of `x`, `c`, and `a i` is the
altitude vector at `v i`. -/
lemma main_ineq {v a : Fin (n + 1) → E n} {l m : Fin (n + 1) → ℝ} {x c : E n} {R K : ℝ}
    (hl : ∀ i, 0 ≤ l i) (hl1 : ∑ i, l i = 1) (hx : ∑ i, l i • v i = x)
    (hm : ∀ i, 0 < m i) (hm1 : ∑ i, m i = 1) (hR : ∀ i, ‖v i - c‖ ≤ R)
    (ha : ∀ i, a i ≠ 0) (hva : ∀ i, ⟪v i - x, a i⟫ = (1 - l i) * ‖a i‖ ^ 2)
    (hK : ∀ i, K ≤ l i * m i * ‖a i‖ ^ 2) (hK0 : 0 ≤ K) :
    (n : ℝ) ^ 2 * K ≤ R ^ 2 - ‖x - c‖ ^ 2 := by
  have h1 : ∑ i, l i * ‖v i - x‖ ^ 2 ≤ R ^ 2 - ‖x - c‖ ^ 2 := by
    have e : ∀ i, l i * ‖v i - x‖ ^ 2
        = l i * ‖v i - c‖ ^ 2 - 2 * ⟪l i • v i - l i • c, x - c⟫ + l i * ‖x - c‖ ^ 2 := by
      intro i
      have : v i - x = (v i - c) - (x - c) := by abel
      rw [this, norm_sub_sq_real, ← smul_sub, real_inner_smul_left]; ring
    have e2 : ∑ i, ⟪l i • v i - l i • c, x - c⟫ = ‖x - c‖ ^ 2 := by
      rw [← sum_inner, Finset.sum_sub_distrib, hx, ← Finset.sum_smul, hl1, one_smul,
        real_inner_self_eq_norm_sq]
    have e3 : ∑ i, l i * ‖v i - c‖ ^ 2 ≤ R ^ 2 := by
      calc _ ≤ ∑ i, l i * R ^ 2 := Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hR i) 2) (hl i)
        _ = R ^ 2 := by rw [← Finset.sum_mul, hl1, one_mul]
    simp_rw [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, e2,
      ← Finset.sum_mul, hl1]
    linarith
  have h2 : ∀ i, K * ((1 - l i) ^ 2 / m i) ≤ l i * ‖v i - x‖ ^ 2 := by
    intro i
    have ha' : 0 < ‖a i‖ ^ 2 := by have := norm_pos_iff.mpr (ha i); positivity
    have c1 : (1 - l i) ^ 2 * ‖a i‖ ^ 2 ≤ ‖v i - x‖ ^ 2 := by
      have := abs_real_inner_le_norm (v i - x) (a i)
      have h3 := pow_le_pow_left₀ (abs_nonneg _) this 2
      rw [sq_abs, hva i, mul_pow, mul_pow] at h3
      have h4 : ((1 - l i) ^ 2 * ‖a i‖ ^ 2) * ‖a i‖ ^ 2 ≤ ‖v i - x‖ ^ 2 * ‖a i‖ ^ 2 := by
        nlinarith
      exact le_of_mul_le_mul_right h4 ha'
    calc K * ((1 - l i) ^ 2 / m i)
        ≤ (l i * m i * ‖a i‖ ^ 2) * ((1 - l i) ^ 2 / m i) :=
          mul_le_mul_of_nonneg_right (hK i) (div_nonneg (sq_nonneg _) (hm i).le)
      _ = l i * ((1 - l i) ^ 2 * ‖a i‖ ^ 2) := by field_simp [(hm i).ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left c1 (hl i)
  have h3 : (n : ℝ) ^ 2 ≤ ∑ i, (1 - l i) ^ 2 / m i := by
    have := Finset.sq_sum_div_le_sum_sq_div Finset.univ (fun i => 1 - l i) (fun i _ => hm i)
    simpa [hm1, hl1, Finset.sum_sub_distrib] using this
  calc (n : ℝ) ^ 2 * K ≤ (∑ i, (1 - l i) ^ 2 / m i) * K := mul_le_mul_of_nonneg_right h3 hK0
    _ = ∑ i, K * ((1 - l i) ^ 2 / m i) := by rw [mul_comm, Finset.mul_sum]
    _ ≤ _ := (Finset.sum_le_sum fun i _ => h2 i).trans h1

omit [NeZero n] in
/-- The main inequality for a simplex: if every coordinate of `c` is positive, then the products
`d_i h_i` cannot all be larger than `(R² - |x - c|²) / n²`. -/
lemma main_simplex (s : Affine.Simplex ℝ (E n) n) {x c : E n} {R K : ℝ} {a : Fin (n + 1) → E n}
    (hB : ∀ i, s.points i ∈ Metric.closedBall c R) (hx : ∀ i, 0 ≤ (basis s).coord i x)
    (hc : ∀ i, 0 < (basis s).coord i c) (ha : ∀ i, a i ≠ 0)
    (h : ∀ i, ∀ y z, ⟪y - z, a i⟫ = ((basis s).coord i y - (basis s).coord i z) * ‖a i‖ ^ 2)
    (hK0 : 0 ≤ K) (hK : ∀ i, K ≤ (basis s).coord i x * (basis s).coord i c * ‖a i‖ ^ 2) :
    (n : ℝ) ^ 2 * K ≤ R ^ 2 - ‖x - c‖ ^ 2 := by
  have hR : ∀ i, ‖s.points i - c‖ ≤ R := fun i => by simpa [dist_eq_norm] using hB i
  refine main_ineq (v := s.points) (a := a) hx ((basis s).sum_coord_apply_eq_one x)
    ((basis s).linear_combination_coord_eq_self x) hc ((basis s).sum_coord_apply_eq_one c) hR
    ha (fun i => ?_) hK hK0
  rw [h i]
  have : (basis s).coord i (s.points i) = 1 := (basis s).coord_apply_eq i
  rw [this]

omit [NeZero n] in
lemma norm_le_of_mem_hull (s : Affine.Simplex ℝ (E n) n) {x c : E n} {R : ℝ}
    (hB : ∀ i, s.points i ∈ Metric.closedBall c R) (hx : x ∈ convexHull ℝ (Set.range s.points)) :
    ‖x - c‖ ^ 2 ≤ R ^ 2 := by
  have h1 : x ∈ Metric.closedBall c R :=
    convexHull_min (by rintro _ ⟨i, rfl⟩; exact hB i) (convex_closedBall c R) hx
  have h2 : ‖x - c‖ ≤ R := by simpa [dist_eq_norm] using h1
  exact pow_le_pow_left₀ (norm_nonneg _) h2 2

/-- **The inequality behind statement 2**, with the best constant `4 / n²`. -/
theorem exists_dist_reflection_sq_le (s : Affine.Simplex ℝ (E n) n) {c : E n} {R : ℝ}
    (hB : ∀ i, s.points i ∈ Metric.closedBall c R)
    {x : E n} (hx : x ∈ convexHull ℝ (Set.range s.points)) :
    ∃ i, dist (reflection (facet s i) x) c ^ 2
      ≤ dist x c ^ 2 + 4 * (R ^ 2 - dist x c ^ 2) / (n : ℝ) ^ 2 := by
  choose a ha hr _ hin using fun i => frame s i
  have hn : (0 : ℝ) < (n : ℝ) ^ 2 := by have := NeZero.pos n; positivity
  have hx' := (mem_hull s x).mp hx
  have hxR := norm_le_of_mem_hull s hB hx
  have key : ∀ i, dist (reflection (facet s i) x) c ^ 2 = dist x c ^ 2
      + 4 * ((basis s).coord i x * (basis s).coord i c * ‖a i‖ ^ 2) := fun i => by
    rw [hr i, dist_eq_norm, dist_eq_norm, dist_sq (hin i x c)]
  simp_rw [key, dist_eq_norm]
  by_cases hc : ∀ i, 0 < (basis s).coord i c
  · obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ
      (fun i => (basis s).coord i x * (basis s).coord i c * ‖a i‖ ^ 2) Finset.univ_nonempty
    refine ⟨i, ?_⟩
    have := main_simplex s hB hx' hc ha hin
      (mul_nonneg (mul_nonneg (hx' i) (hc i).le) (sq_nonneg _)) (fun j => hi j (Finset.mem_univ _))
    rw [mul_div_assoc]
    have := (le_div_iff₀' hn).mpr this
    linarith
  · push Not at hc
    obtain ⟨i, hi⟩ := hc
    refine ⟨i, ?_⟩
    have h1 : (basis s).coord i x * (basis s).coord i c * ‖a i‖ ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (hx' i) hi) (sq_nonneg _)
    have h2 : 0 ≤ 4 * (R ^ 2 - ‖x - c‖ ^ 2) / (n : ℝ) ^ 2 := by
      apply div_nonneg _ hn.le; linarith
    linarith

/-- **Statement 2.** For every point `x` of the simplex some mirror image lies in the ball. -/
theorem exists_reflection_mem (hn : 2 ≤ n) (s : Affine.Simplex ℝ (E n) n) {c : E n} {R : ℝ}
    (hB : ∀ i, s.points i ∈ Metric.closedBall c R)
    {x : E n} (hx : x ∈ convexHull ℝ (Set.range s.points)) :
    ∃ i, reflection (facet s i) x ∈ Metric.closedBall c R := by
  obtain ⟨i, hi⟩ := exists_dist_reflection_sq_le s hB hx
  refine ⟨i, ?_⟩
  have hR : 0 ≤ R := dist_nonneg.trans (hB 0)
  have hxR := norm_le_of_mem_hull s hB hx
  rw [← dist_eq_norm] at hxR
  have h4 : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  have : 4 * (R ^ 2 - dist x c ^ 2) / (n : ℝ) ^ 2 ≤ R ^ 2 - dist x c ^ 2 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  exact Metric.mem_closedBall.mpr (abs_le_of_sq_le_sq' (by linarith) hR).2

/-- **Statement 3.** For some point `x` of the simplex all mirror images lie in the ball. -/
theorem exists_forall_reflection_mem (hn : 2 ≤ n) (s : Affine.Simplex ℝ (E n) n) {c : E n} {R : ℝ}
    (hB : ∀ i, s.points i ∈ Metric.closedBall c R) :
    ∃ x ∈ convexHull ℝ (Set.range s.points),
      ∀ i, reflection (facet s i) x ∈ Metric.closedBall c R := by
  choose a ha hr _ hin using fun i => frame s i
  have hR : 0 ≤ R := dist_nonneg.trans (hB 0)
  have key : ∀ x i, dist (reflection (facet s i) x) c ^ 2 = dist x c ^ 2
      + 4 * ((basis s).coord i x * (basis s).coord i c * ‖a i‖ ^ 2) := fun x i => by
    rw [hr i, dist_eq_norm, dist_eq_norm, dist_sq (hin i x c)]
  have fin : ∀ x i, dist x c ^ 2 + 4 * ((basis s).coord i x * (basis s).coord i c * ‖a i‖ ^ 2) ≤ R ^ 2
      → reflection (facet s i) x ∈ Metric.closedBall c R := fun x i h =>
    Metric.mem_closedBall.mpr (abs_le_of_sq_le_sq' (by rw [key]; exact h) hR).2
  by_cases hc : ∀ i, 0 < (basis s).coord i c
  · -- all products `d_i h_i` are equal at this point
    have hp : ∀ i, 0 < 1 / ((basis s).coord i c * ‖a i‖ ^ 2) := fun i => by
      have := norm_pos_iff.mpr (ha i); have := hc i; positivity
    set T := ∑ i, 1 / ((basis s).coord i c * ‖a i‖ ^ 2) with hT
    have hT0 : 0 < T := Finset.sum_pos (fun i _ => hp i) Finset.univ_nonempty
    set l : Fin (n + 1) → ℝ := fun i => 1 / ((basis s).coord i c * ‖a i‖ ^ 2) / T with hl
    have hl1 : ∑ i, l i = 1 := by rw [hl, ← Finset.sum_div, ← hT, div_self hT0.ne']
    set x := Finset.univ.affineCombination ℝ (basis s) l with hx
    have hco : ∀ i, (basis s).coord i x = l i := fun i =>
      (basis s).coord_apply_combination_of_mem (Finset.mem_univ i) hl1
    have hx0 : ∀ i, 0 ≤ (basis s).coord i x := fun i => by
      rw [hco]; exact (div_pos (hp i) hT0).le
    have heq : ∀ i, (basis s).coord i x * (basis s).coord i c * ‖a i‖ ^ 2 = 1 / T := fun i => by
      rw [hco, hl]
      have h1 := (hc i).ne'; have h2 := norm_ne_zero_iff.mpr (ha i)
      field_simp
    have hxh := (mem_hull s x).mpr hx0
    refine ⟨x, hxh, fun i => fin x i ?_⟩
    have := main_simplex s hB hx0 hc ha hin (one_div_pos.mpr hT0).le (fun i => (heq i).ge)
    rw [heq, dist_eq_norm]
    have h4 : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    nlinarith [one_div_pos.mpr hT0]
  · -- a vertex will do
    push Not at hc
    obtain ⟨j, hj⟩ := hc
    refine ⟨s.points j, subset_convexHull _ _ ⟨j, rfl⟩, fun i => fin _ i ?_⟩
    have h1 : dist (s.points j) c ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ dist_nonneg (hB j) 2
    have h2 : (basis s).coord i (s.points j) * (basis s).coord i c * ‖a i‖ ^ 2 ≤ 0 := by
      by_cases hij : i = j
      · subst hij
        have : (basis s).coord i (s.points i) = 1 := (basis s).coord_apply_eq i
        rw [this, one_mul]
        exact mul_nonpos_of_nonpos_of_nonneg hj (sq_nonneg _)
      · have : (basis s).coord i (s.points j) = 0 := (basis s).coord_apply_ne hij
        rw [this]; simp
    linarith

/-- **Statement 1.** The feet of the perpendiculars from the centre `c` to the facets lie in a ball of
half the radius. -/
theorem feet_mem_closedBall (hn : 2 ≤ n) (s : Affine.Simplex ℝ (E n) n) {c : E n} {R : ℝ}
    (hB : ∀ i, s.points i ∈ Metric.closedBall c R) :
    ∃ z, ∀ i, (orthogonalProjection (facet s i) c : E n) ∈ Metric.closedBall z (R / 2) := by
  obtain ⟨x, _, hx⟩ := exists_forall_reflection_mem hn s hB
  refine ⟨midpoint ℝ c x, fun i => ?_⟩
  obtain ⟨a, _, hr, hp, _⟩ := frame s i
  have h1 : dist (reflection (facet s i) c) x ≤ R := by
    rw [← (reflection (facet s i)).dist_map, reflection_reflection, dist_comm]
    exact hx i
  have h2 : (orthogonalProjection (facet s i) c : E n) - midpoint ℝ c x
      = (1 / 2 : ℝ) • (reflection (facet s i) c - x) := by
    have : midpoint ℝ c x = (1 / 2 : ℝ) • (c + x) := by simp [midpoint_eq_smul_add]
    rw [hr, hp, this]
    module
  rw [Metric.mem_closedBall, dist_eq_norm, h2, norm_smul, ← dist_eq_norm]
  norm_num
  linarith

/-- **Statement 4.** An interior point `x` can take the place of some vertex such that the
circumradius does not become smaller. -/
theorem circumradius_le_replace (hn : 2 ≤ n) (s : Affine.Simplex ℝ (E n) n) {x : E n}
    (hx : x ∈ interior (convexHull ℝ (Set.range s.points))) :
    ∃ (i : Fin (n + 1)) (t : Affine.Simplex ℝ (E n) n),
      t.points = Function.update s.points i x ∧ s.circumradius ≤ t.circumradius := by
  have hx1 : ∀ i, 0 < (basis s).coord i x := by
    have := (basis s).interior_convexHull
    change interior (convexHull ℝ (Set.range s.points)) = _ at this
    rw [this] at hx; exact hx
  set c := s.circumcenter with hcdef
  set R := s.circumradius with hRdef
  have hd : ∀ i, dist (s.points i) c = R := fun i => s.dist_circumcenter_eq_circumradius i
  have hR0 : 0 ≤ R := dist_nonneg.trans (hd 0).le
  obtain ⟨i, hi⟩ := exists_reflection_mem hn s (fun i => (hd i).le) (interior_subset hx)
  obtain ⟨a, ha, hr, hp, hin⟩ := frame s i
  have hH : 0 < ‖a‖ ^ 2 := by have := norm_pos_iff.mpr ha; positivity
  set w := (basis s).coord i x with hw
  set m := (basis s).coord i c with hm
  have hw0 : 0 < w := hx1 i
  -- the inequality of statement 2 for the facet `i`
  have h2 : ‖x - c‖ ^ 2 + 4 * (w * m * ‖a‖ ^ 2) ≤ R ^ 2 := by
    rw [← dist_sq (hin x c), ← hr, ← dist_eq_norm]
    exact pow_le_pow_left₀ dist_nonneg hi 2
  -- the new simplex
  have hnot : x ∉ affineSpan ℝ (s.points '' {j | j ≠ i}) := by
    intro h
    have h' : x ∈ facet s i := by
      rw [facet, Affine.Simplex.range_faceOpposite_points]; exact h
    have h1 : (orthogonalProjection (facet s i) x : E n) = x :=
      orthogonalProjection_eq_self_iff.mpr h'
    rw [hp, sub_eq_self, smul_eq_zero] at h1
    exact h1.elim hw0.ne' ha
  have hind : AffineIndependent ℝ (Function.update s.points i x) :=
    s.independent.affineIndependent_update_of_notMem_affineSpan hnot
  refine ⟨i, ⟨_, hind⟩, rfl, ?_⟩
  set t : Affine.Simplex ℝ (E n) n := ⟨Function.update s.points i x, hind⟩ with ht
  set e := t.circumcenter - c with he
  have ht1 : ∀ j, j ≠ i → ‖(s.points j - c) - e‖ = t.circumradius := fun j hj => by
    have h := t.dist_circumcenter_eq_circumradius j
    have h5 : t.points j = s.points j := by simp [ht, hj]
    rw [h5, dist_eq_norm] at h
    rw [← h, he]; congr 1; abel
  have ht2 : ‖(x - c) - e‖ = t.circumradius := by
    have h := t.dist_circumcenter_eq_circumradius i
    have h5 : t.points i = x := by simp [ht]
    rw [h5, dist_eq_norm] at h
    rw [← h, he]; congr 1; abel
  have hd' : ∀ j, ‖s.points j - c‖ = R := fun j => by rw [← dist_eq_norm]; exact hd j
  -- the inner product with `e` is constant on the facet
  obtain ⟨k, hk⟩ : ∃ k : ℝ, ∀ j, j ≠ i → ⟪s.points j - c, e⟫ = k := by
    refine ⟨(R ^ 2 + ‖e‖ ^ 2 - t.circumradius ^ 2) / 2, fun j hj => ?_⟩
    have h := congrArg (· ^ 2) (ht1 j hj)
    simp only [norm_sub_sq_real (s.points j - c) e, hd' j] at h
    linarith
  set q := ⟪s.points i - c, e⟫ - k with hq
  have hlin : ∀ y, ⟪y - c, e⟫ = k + (basis s).coord i y * q := by
    intro y
    have h3 := (basis s).linear_combination_coord_eq_self y
    have h4 := (basis s).sum_coord_apply_eq_one y
    simp only [basis_apply] at h3
    have h5 : y - c = ∑ j, (basis s).coord j y • (s.points j - c) := by
      simp_rw [smul_sub, Finset.sum_sub_distrib, h3, ← Finset.sum_smul, h4, one_smul]
    have h6 : ∀ j, (basis s).coord j y * ⟪s.points j - c, e⟫
        = (basis s).coord j y * k + (if j = i then (basis s).coord i y * q else 0) := by
      intro j
      split_ifs with h
      · subst h; rw [hq]; ring
      · rw [hk j h, add_zero]
    rw [h5, sum_inner]
    simp_rw [real_inner_smul_left, h6]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, h4, Finset.sum_ite_eq' Finset.univ i,
      if_pos (Finset.mem_univ i), one_mul]
  have hc0 : k + m * q = 0 := by rw [hm, ← hlin c]; simp
  have hae : ⟪a, e⟫ = q := by
    have hvi : (basis s).coord i (s.points i) = 1 := (basis s).coord_apply_eq i
    have h3 := hin (s.points i) (s.points i - a)
    rw [sub_sub_cancel, real_inner_self_eq_norm_sq, hvi] at h3
    have h4 : (basis s).coord i (s.points i - a) = 0 := by
      have : (basis s).coord i (s.points i - a) * ‖a‖ ^ 2 = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_right hH.ne'
    have h5 : a = (s.points i - c) - (s.points i - a - c) := by abel
    rw [h5, inner_sub_left, hlin, hlin, hvi, h4]; ring
  have hcs : q ^ 2 ≤ ‖a‖ ^ 2 * ‖e‖ ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm a e) 2
    rwa [sq_abs, hae, mul_pow] at this
  obtain ⟨j, hj⟩ : ∃ j : Fin (n + 1), j ≠ i := by
    have : Nontrivial (Fin (n + 1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
    exact exists_ne i
  have e1 := congrArg (· ^ 2) (ht1 j hj)
  have e2 := congrArg (· ^ 2) ht2
  simp only [norm_sub_sq_real (s.points j - c) e, hd' j, hk j hj] at e1
  simp only [norm_sub_sq_real (x - c) e, hlin x, ← hw] at e2
  -- `R² - |x - c|² = -2 w q`
  have h7 : R ^ 2 - ‖x - c‖ ^ 2 = -(2 * (w * q)) := by linarith
  have h8 : 2 * m * ‖a‖ ^ 2 ≤ -q := by
    have : w * (2 * m * ‖a‖ ^ 2) ≤ w * (-q) := by linarith
    exact le_of_mul_le_mul_left this hw0
  have h9 : 0 ≤ -q := by
    have h10 := norm_le_of_mem_hull s (fun i => (hd i).le) (interior_subset hx)
    have : w * 0 ≤ w * (-q) := by linarith
    exact le_of_mul_le_mul_left this hw0
  have h11 : ‖a‖ ^ 2 * 0 ≤ ‖a‖ ^ 2 * (‖e‖ ^ 2 + 2 * (m * q)) := by
    nlinarith [mul_le_mul_of_nonneg_right h8 h9]
  have h12 := le_of_mul_le_mul_left h11 hH
  exact (abs_le_of_sq_le_sq' (by linarith) t.circumradius_nonneg).2

/-- **Statement 1.** If the closed ball with centre `c` and radius `R` contains the vertices, and `r` is
at most the radius of every ball that contains the feet from `c`, then `2 r ≤ R`. For statement 1 of
Vince take the smallest ball around the simplex, and for `r` the smallest radius for the feet. -/
theorem two_mul_minRadius_feet_le (hn : 2 ≤ n) (s : Affine.Simplex ℝ (E n) n) {c : E n} {R r : ℝ}
    (hR : ∀ i, s.points i ∈ Metric.closedBall c R)
    (hr : ∀ z ρ, (∀ i, (orthogonalProjection (facet s i) c : E n) ∈ Metric.closedBall z ρ) → r ≤ ρ) :
    2 * r ≤ R := by
  obtain ⟨z, hz⟩ := feet_mem_closedBall hn s hR
  linarith [hr z _ hz]

end SimplexInBall

#print axioms SimplexInBall.exists_dist_reflection_sq_le
#print axioms SimplexInBall.exists_reflection_mem
#print axioms SimplexInBall.exists_forall_reflection_mem
#print axioms SimplexInBall.feet_mem_closedBall
#print axioms SimplexInBall.two_mul_minRadius_feet_le
#print axioms SimplexInBall.circumradius_le_replace
