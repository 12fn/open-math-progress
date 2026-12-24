import Mathlib

/-!
# Inscribed triangles that are smaller than all three corners

`X`, `Y`, `Z` lie inside the sides `BC`, `CA`, `AB` of a triangle. They cut it into the inner triangle
`X Y Z` and three corners. A measure `μ` is a symmetric function of the three sides. A `μ`-minimal
configuration is a choice of `X`, `Y`, `Z` for which the inner triangle has a smaller value of `μ` than
each corner. `F` is the area and `U` the perimeter.

* `minimal_configuration_near_midpoints`: if `i`, `j`, `i + j` are not 0, then for `F^i U^j` every
  triangle with three different sides has minimal configurations as near to the midpoints as one likes.
* `conjecture_false`: the conjecture of C. Schütz (Elem. Math. 60 (2005), p. 171) is false in both
  directions. The examples are in `powerProduct_counterexample`, `longestPlus_counterexample` and
  `shortest_counterexample`.
* `area_no_minimal_configuration`: the classic fact that the area has no minimal configuration.

The proof of the main theorem moves the three points from the midpoints with constant speeds `x`, `y`,
`z`. The derivatives of `log μ(corner) - log μ(inner triangle)` are linear in the speeds (`rate`), and
the determinant is not 0 (`exists_speeds`). So all three derivatives can be made 1.
-/

open Set Filter Topology AffineMap
noncomputable section
namespace InscribedTriangle

/-! ## 1. Definitions -/

/-- The Euclidean plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The value of a measure `μ` (a function of three side lengths) for the triangle `P Q R`. -/
def val (μ : ℝ → ℝ → ℝ → ℝ) (P Q R : Plane) : ℝ := μ (dist Q R) (dist R P) (dist P Q)

/-- `μ` does not depend on the order of the three sides. -/
def Symmetric3 (μ : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ a b c, μ a b c = μ b a c ∧ μ a b c = μ a c b

/-- `X`, `Y`, `Z` lie inside the sides `BC`, `CA`, `AB`, and the inner triangle `X Y Z` has a
smaller value of `μ` than each of the three corners. -/
structure IsMinimalConfiguration (μ : ℝ → ℝ → ℝ → ℝ) (A B C X Y Z : Plane) : Prop where
  memX : X ∈ openSegment ℝ B C
  memY : Y ∈ openSegment ℝ C A
  memZ : Z ∈ openSegment ℝ A B
  cornerA : val μ X Y Z < val μ A Z Y
  cornerB : val μ X Y Z < val μ B X Z
  cornerC : val μ X Y Z < val μ C Y X

/-- The area of a triangle with the sides `a`, `b`, `c`, by Heron's formula. -/
def area (a b c : ℝ) : ℝ :=
  √((a + b + c) / 2 * ((a + b + c) / 2 - a) * ((a + b + c) / 2 - b) * ((a + b + c) / 2 - c))

/-- The perimeter. -/
def perimeter (a b c : ℝ) : ℝ := a + b + c

/-- The measure `F^i U^j`, for the area `F` and the perimeter `U`. -/
def powerProduct (i j : ℝ) (a b c : ℝ) : ℝ := area a b c ^ i * perimeter a b c ^ j

/-! ## 2. The first order at the midpoints -/

/-- The third side of a corner, by the law of cosines, if the points move with speeds `y`, `z`. -/
def opp (a b c y z t : ℝ) : ℝ :=
  √((1/2 - t*y)^2 * b^2 + (1/2 + t*z)^2 * c^2 - (1/2 - t*y) * (1/2 + t*z) * (b^2 + c^2 - a^2))

/-- The derivative of `opp` at 0. -/
def dopp (a b c y z : ℝ) : ℝ := (y * (c^2 - a^2 - b^2) / 2 + z * (c^2 + a^2 - b^2) / 2) / a

lemma opp_zero {a : ℝ} (ha : 0 < a) (b c y z : ℝ) : opp a b c y z 0 = a / 2 := by
  rw [opp, Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)]; ring

lemma hasDerivAt_opp {a : ℝ} (ha : 0 < a) (b c y z : ℝ) :
    HasDerivAt (opp a b c y z) (dopp a b c y z) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => 1/2 - t*y) (-y) 0 := by
    simpa only [one_mul] using ((hasDerivAt_id' (0:ℝ)).mul_const y).const_sub (1/2)
  have h2 : HasDerivAt (fun t : ℝ => 1/2 + t*z) z 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const z).const_add (1/2)
  have h3 := (((h1.fun_pow 2).mul_const (b^2)).fun_add ((h2.fun_pow 2).mul_const (c^2))).fun_sub
    ((h1.fun_mul h2).mul_const (b^2 + c^2 - a^2))
  have h0 : √((1/2 - 0*y)^2 * b^2 + (1/2 + 0*z)^2 * c^2
      - (1/2 - 0*y) * (1/2 + 0*z) * (b^2 + c^2 - a^2)) = a / 2 := opp_zero ha b c y z
  have h4 := h3.sqrt (by intro h; rw [h, Real.sqrt_zero] at h0; linarith)
  refine h4.congr_deriv ?_
  rw [h0, dopp]
  field_simp
  ring

/-- Cramer's rule for three equations. -/
lemma cramer (a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ : ℝ)
    (h : a₁*(b₂*c₃ - c₂*b₃) - b₁*(a₂*c₃ - c₂*a₃) + c₁*(a₂*b₃ - b₂*a₃) ≠ 0) :
    ∃ x y z : ℝ, a₁*x + b₁*y + c₁*z = 1 ∧ a₂*x + b₂*y + c₂*z = 1 ∧ a₃*x + b₃*y + c₃*z = 1 := by
  set D := a₁*(b₂*c₃ - c₂*b₃) - b₁*(a₂*c₃ - c₂*a₃) + c₁*(a₂*b₃ - b₂*a₃) with hD
  refine ⟨((b₂*c₃ - c₂*b₃) - b₁*(c₃ - c₂) + c₁*(b₃ - b₂)) / D,
    (a₁*(c₃ - c₂) - (a₂*c₃ - c₂*a₃) + c₁*(a₂ - a₃)) / D,
    (a₁*(b₂ - b₃) - b₁*(a₂ - a₃) + (a₂*b₃ - b₂*a₃)) / D, ?_, ?_, ?_⟩ <;>
  · field_simp
    rw [hD]; ring

/-- The first-order change of `log μ(corner A) - log μ(inner triangle)`. -/
def rate (i j a b c x y z : ℝ) : ℝ :=
  i * (2*(z - y)) + j * ((-(y*b) + z*c - dopp b c a z x - dopp c a b x y) / ((a+b+c)/2))

/-- The three changes can be prescribed. This is the determinant
`-16 i j (i + j) (a - b) (b - c) (c - a) / (a b c)`. -/
lemma exists_speeds {i j a b c : ℝ} (hi : i ≠ 0) (hj : j ≠ 0) (hij : i + j ≠ 0)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    ∃ x y z : ℝ, rate i j a b c x y z = 1 ∧ rate i j b c a y z x = 1 ∧
      rate i j c a b z x y = 1 := by
  have hs : (0:ℝ) < a + b + c := by positivity
  -- the coefficients of `dopp` for the three corners
  let A₁ := (c^2 - a^2 - b^2) / 2 / a
  let A₂ := (c^2 + a^2 - b^2) / 2 / a
  let B₁ := (a^2 - b^2 - c^2) / 2 / b
  let B₂ := (a^2 + b^2 - c^2) / 2 / b
  let C₁ := (b^2 - c^2 - a^2) / 2 / c
  let C₂ := (b^2 + c^2 - a^2) / 2 / c
  let k := j / ((a+b+c)/2)
  obtain ⟨x, y, z, h1, h2, h3⟩ := cramer
    (k*(-B₂ - C₁)) (-(2*i) + k*(-b - C₂)) (2*i + k*(c - B₁))
    (2*i + k*(a - C₁)) (k*(-C₂ - A₁)) (-(2*i) + k*(-c - A₂))
    (-(2*i) + k*(-a - B₂)) (2*i + k*(b - A₁)) (k*(-A₂ - B₁)) (by
      have : (k*(-B₂ - C₁))*((k*(-C₂ - A₁))*(k*(-A₂ - B₁))
            - (-(2*i) + k*(-c - A₂))*(2*i + k*(b - A₁)))
          - (-(2*i) + k*(-b - C₂))*((2*i + k*(a - C₁))*(k*(-A₂ - B₁))
            - (-(2*i) + k*(-c - A₂))*(-(2*i) + k*(-a - B₂)))
          + (2*i + k*(c - B₁))*((2*i + k*(a - C₁))*(2*i + k*(b - A₁))
            - (k*(-C₂ - A₁))*(-(2*i) + k*(-a - B₂)))
          = -16 * (i * j * (i + j) * ((a - b) * (b - c) * (c - a))) / (a*b*c) := by
        simp only [k, A₁, A₂, B₁, B₂, C₁, C₂]
        field_simp
        ring
      rw [this]
      have h1 := sub_ne_zero.2 hab
      have h2 := sub_ne_zero.2 hbc
      have h3 := sub_ne_zero.2 hca
      positivity)
  refine ⟨x, y, z, ?_, ?_, ?_⟩
  · rw [← h1]; simp only [rate, dopp, k, B₁, B₂, C₁, C₂]; ring
  · rw [← h2]; simp only [rate, dopp, k, A₁, A₂, C₁, C₂]
    rw [show b + c + a = a + b + c by ring]; ring
  · rw [← h3]; simp only [rate, dopp, k, A₁, A₂, B₁, B₂]
    rw [show c + a + b = a + b + c by ring]; ring

/-- For the powers of the area (`j = 0`), of the perimeter (`i = 0`) and of the inradius
(`i + j = 0`) the three changes are never all positive: a sum of them with positive weights is 0.
So near the midpoints not all three corners can win to first order. -/
theorem no_speeds {i j a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hp : a < b + c) (hq : b < c + a) (hr : c < a + b) (h : i = 0 ∨ j = 0 ∨ i + j = 0)
    (x y z : ℝ) :
    ¬ (0 < rate i j a b c x y z ∧ 0 < rate i j b c a y z x ∧ 0 < rate i j c a b z x y) := by
  rintro ⟨h1, h2, h3⟩
  have p0 : 0 < b + c - a := by linarith
  have q0 : 0 < c + a - b := by linarith
  have r0 : 0 < a + b - c := by linarith
  have hs : 0 < a + b + c := by positivity
  rcases h with rfl | rfl | h
  · have : (c + a - b) * (a + b - c) * rate 0 j a b c x y z
        + (a + b - c) * (b + c - a) * rate 0 j b c a y z x
        + (b + c - a) * (c + a - b) * rate 0 j c a b z x y = 0 := by
      simp only [rate, dopp, show b + c + a = a + b + c by ring, show c + a + b = a + b + c by ring]
      field_simp
      ring
    have := mul_pos (mul_pos q0 r0) h1
    have := mul_pos (mul_pos r0 p0) h2
    have := mul_pos (mul_pos p0 q0) h3
    linarith
  · have : rate i 0 a b c x y z + rate i 0 b c a y z x + rate i 0 c a b z x y = 0 := by
      simp only [rate]; ring
    linarith
  · obtain rfl : j = -i := by linarith
    have : (b + c - a) * rate i (-i) a b c x y z + (c + a - b) * rate i (-i) b c a y z x
        + (a + b - c) * rate i (-i) c a b z x y = 0 := by
      simp only [rate, dopp, show b + c + a = a + b + c by ring, show c + a + b = a + b + c by ring]
      field_simp
      ring
    have := mul_pos p0 h1
    have := mul_pos q0 h2
    have := mul_pos r0 h3
    linarith

/-- A function that is 0 at 0 and has the derivative 1 there is positive just after 0. -/
lemma eventually_pos {f : ℝ → ℝ} (h0 : f 0 = 0) (h : HasDerivAt f 1 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < f t := by
  have h1 := (hasDerivAt_iff_tendsto_slope.1 h).mono_left
    (nhdsWithin_mono (0:ℝ) (fun t (ht : 0 < t) => ht.ne'))
  filter_upwards [h1.eventually (lt_mem_nhds one_pos), self_mem_nhdsWithin] with t ht ht0
  rw [slope_def_field, h0, sub_zero, sub_zero] at ht
  exact (div_pos_iff_of_pos_right ht0).1 ht

/-- `log μ(corner A) - log μ(inner triangle)` along the movement. -/
def gain (i j K a b c x y z t : ℝ) : ℝ :=
  (i * Real.log (K * ((1/2 + t*z) * (1/2 - t*y)))
    + j * Real.log ((1/2 - t*y) * b + (1/2 + t*z) * c + opp a b c y z t))
  - (i * Real.log (K * ((1/2 + t*x) * (1/2 + t*y) * (1/2 + t*z)
      + (1/2 - t*x) * (1/2 - t*y) * (1/2 - t*z)))
    + j * Real.log (opp a b c y z t + opp b c a z x t + opp c a b x y t))

lemma hasDerivAt_gain {i j K a b c x y z : ℝ} (hK : 0 < K) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) : HasDerivAt (gain i j K a b c x y z) (rate i j a b c x y z) 0 := by
  have hm : ∀ y : ℝ, HasDerivAt (fun t : ℝ => 1/2 - t*y) (-y) 0 := fun y => by
    simpa only [one_mul] using ((hasDerivAt_id' (0:ℝ)).mul_const y).const_sub (1/2)
  have hp : ∀ y : ℝ, HasDerivAt (fun t : ℝ => 1/2 + t*y) y 0 := fun y => by
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const y).const_add (1/2)
  have oA := hasDerivAt_opp ha b c y z
  have oB := hasDerivAt_opp hb c a z x
  have oC := hasDerivAt_opp hc a b x y
  have eA := opp_zero ha b c y z
  have eB := opp_zero hb c a z x
  have eC := opp_zero hc a b x y
  have h1 := (((hp z).fun_mul (hm y)).const_mul K).log (by norm_num; exact hK.ne')
  have h2 := ((((hm y).mul_const b).fun_add ((hp z).mul_const c)).fun_add oA).log (by
    rw [eA]; norm_num; positivity)
  have h3 := ((((((hp x).fun_mul (hp y)).fun_mul (hp z)).fun_add
    (((hm x).fun_mul (hm y)).fun_mul (hm z)))).const_mul K).log (by norm_num; exact hK.ne')
  have h4 := ((oA.fun_add oB).fun_add oC).log (by rw [eA, eB, eC]; positivity)
  have h := ((h1.const_mul i).fun_add (h2.const_mul j)).fun_sub
    ((h3.const_mul i).fun_add (h4.const_mul j))
  refine h.congr_deriv ?_
  rw [eA, eB, eC, rate, show (1/2 - 0*y) * b + (1/2 + 0*z) * c + a/2 = (a+b+c)/2 by ring,
    show a/2 + b/2 + c/2 = (a+b+c)/2 by ring]
  have hs : 0 < a + b + c := by positivity
  generalize a + b + c = s at *
  generalize dopp a b c y z = u
  generalize dopp b c a z x = v
  generalize dopp c a b x y = w
  field_simp
  ring

lemma gain_zero {i j K a b c x y z : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    gain i j K a b c x y z 0 = 0 := by
  rw [gain, opp_zero ha, opp_zero hb, opp_zero hc]
  have h1 : (1/2 + 0*z) * (1/2 - 0*y) = (1/2 + 0*x) * (1/2 + 0*y) * (1/2 + 0*z)
      + (1/2 - 0*x) * (1/2 - 0*y) * (1/2 - 0*z) := by ring
  have h2 : (1/2 - 0*y) * b + (1/2 + 0*z) * c + a/2 = a/2 + b/2 + c/2 := by ring
  rw [h1, h2, sub_self]

/-! ## 3. Coordinates -/

/-- Twice the signed area. -/
def det (P Q R : Plane) : ℝ := (Q 0 - P 0) * (R 1 - P 1) - (Q 1 - P 1) * (R 0 - P 0)

lemma dist_sq (P Q : Plane) : dist P Q ^ 2 = (P 0 - Q 0)^2 + (P 1 - Q 1)^2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two, Real.dist_eq,
    Real.dist_eq, sq_abs, sq_abs]

lemma lineMap_coord (P Q : Plane) (t : ℝ) (k : Fin 2) :
    (lineMap P Q t : Plane) k = P k + t * (Q k - P k) := by
  simp [lineMap_apply]; ring

/-- Heron's formula gives the usual area. -/
lemma area_eq (P Q R : Plane) : area (dist Q R) (dist R P) (dist P Q) = |det P Q R| / 2 := by
  rw [area, ← Real.sqrt_sq (show 0 ≤ |det P Q R| / 2 by positivity), div_pow, sq_abs]
  congr 1
  have h1 := dist_sq Q R
  have h2 := dist_sq R P
  have h3 := dist_sq P Q
  generalize dist Q R = a at *
  generalize dist R P = b at *
  generalize dist P Q = c at *
  have : (a + b + c) / 2 * ((a + b + c) / 2 - a) * ((a + b + c) / 2 - b) * ((a + b + c) / 2 - c)
      = (4 * a^2 * b^2 - (a^2 + b^2 - c^2)^2) / 16 := by ring
  rw [this, h1, h2, h3, det]
  ring

lemma affineIndependent_iff_det (A B C : Plane) :
    AffineIndependent ℝ ![A, B, C] ↔ det A B C ≠ 0 := by
  rw [← not_iff_not, not_not, affineIndependent_iff_not_collinear_set, not_not,
    collinear_iff_of_mem (p₀ := A) (by simp)]
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨r, hr⟩ := hv B (by simp)
    obtain ⟨s, hs⟩ := hv C (by simp)
    rw [det, hr, hs]
    simp
    ring
  · intro h
    by_cases hAB : B = A
    · refine ⟨C -ᵥ A, ?_⟩
      intro P hP
      simp only [mem_insert_iff, mem_singleton_iff] at hP
      rcases hP with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨0, by simp [hAB]⟩
      · exact ⟨1, by simp⟩
    · refine ⟨B -ᵥ A, ?_⟩
      have hn : (B 0 - A 0)^2 + (B 1 - A 1)^2 ≠ 0 := by
        rw [← dist_sq]; exact pow_ne_zero 2 (dist_ne_zero.2 hAB)
      intro P hP
      simp only [mem_insert_iff, mem_singleton_iff] at hP
      rcases hP with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
      · refine ⟨((B 0 - A 0) * (P 0 - A 0) + (B 1 - A 1) * (P 1 - A 1))
          / ((B 0 - A 0)^2 + (B 1 - A 1)^2), ?_⟩
        rw [det] at h
        ext k
        fin_cases k
        · simp
          field_simp
          linear_combination -(B 1 - A 1) * h
        · simp
          field_simp
          linear_combination (B 0 - A 0) * h

/-! ## 4. The main theorem -/

lemma mem_openSegment (P Q : Plane) {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    (lineMap P Q t : Plane) ∈ openSegment ℝ P Q := by
  rw [openSegment_eq_image_lineMap]; exact ⟨t, ⟨h0, h1⟩, rfl⟩

lemma dist_corner (A B C : Plane) (y z t : ℝ) :
    dist (lineMap A B (1/2 + t*z) : Plane) (lineMap C A (1/2 + t*y))
      = opp (dist B C) (dist C A) (dist A B) y z t := by
  rw [opp, eq_comm, Real.sqrt_eq_iff_mul_self_eq (by
    rw [dist_sq, dist_sq, dist_sq]
    refine le_of_le_of_eq (add_nonneg
      (sq_nonneg ((1/2 - t*y) * (C 0 - A 0) - (1/2 + t*z) * (B 0 - A 0)))
      (sq_nonneg ((1/2 - t*y) * (C 1 - A 1) - (1/2 + t*z) * (B 1 - A 1)))) ?_
    ring) dist_nonneg, ← pow_two]
  simp only [dist_sq, lineMap_coord]
  ring

lemma val_powerProduct (i j : ℝ) (P Q R : Plane) : val (powerProduct i j) P Q R
    = (|det P Q R| / 2) ^ i * (dist Q R + dist R P + dist P Q) ^ j := by
  rw [val, powerProduct, area_eq, perimeter]

lemma log_val {i j F U : ℝ} (hF : 0 < F) (hU : 0 < U) :
    Real.log (F ^ i * U ^ j) = i * Real.log F + j * Real.log U := by
  rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hF, Real.log_rpow hU]

lemma compare {i j F₀ F U₀ U : ℝ} (hF₀ : 0 < F₀) (hF : 0 < F) (hU₀ : 0 < U₀) (hU : 0 < U)
    (h : 0 < (i * Real.log F + j * Real.log U) - (i * Real.log F₀ + j * Real.log U₀)) :
    F₀ ^ i * U₀ ^ j < F ^ i * U ^ j := by
  rw [← Real.log_lt_log_iff (by positivity) (by positivity), log_val hF₀ hU₀, log_val hF hU]
  exact sub_pos.1 h

/-- **Theorem 1.** Let `i`, `j` be real numbers, with `i`, `j` and `i + j` all different from 0. In
every triangle with three different sides there are points `X`, `Y`, `Z` inside the sides, as near to
the midpoints as one likes, such that the inner triangle `X Y Z` has a smaller value of
`(area)^i (perimeter)^j` than each of the three corners. -/
theorem minimal_configuration_near_midpoints (i j : ℝ) (hi : i ≠ 0) (hj : j ≠ 0) (hij : i + j ≠ 0)
    (A B C : Plane) (hABC : AffineIndependent ℝ ![A, B, C])
    (hab : dist B C ≠ dist C A) (hbc : dist C A ≠ dist A B) (hca : dist A B ≠ dist B C)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ X Y Z : Plane, IsMinimalConfiguration (powerProduct i j) A B C X Y Z ∧
      dist X (midpoint ℝ B C) < ε ∧ dist Y (midpoint ℝ C A) < ε ∧ dist Z (midpoint ℝ A B) < ε := by
  rw [affineIndependent_iff_det] at hABC
  have hBC : B ≠ C := by rintro rfl; exact hABC (by rw [det]; ring)
  have hCA : C ≠ A := by rintro rfl; exact hABC (by rw [det]; ring)
  have hAB : A ≠ B := by rintro rfl; exact hABC (by rw [det]; ring)
  have ha := dist_pos.2 hBC
  have hb := dist_pos.2 hCA
  have hc := dist_pos.2 hAB
  have hK : 0 < |det A B C| / 2 := by positivity
  obtain ⟨x, y, z, hx, hy, hz⟩ := exists_speeds hi hj hij ha hb hc hab hbc hca
  have gA := eventually_pos (gain_zero ha hb hc)
    (hx ▸ hasDerivAt_gain (i := i) (j := j) (x := x) (y := y) (z := z) hK ha hb hc)
  have gB := eventually_pos (gain_zero hb hc ha)
    (hy ▸ hasDerivAt_gain (i := i) (j := j) (x := y) (y := z) (z := x) hK hb hc ha)
  have gC := eventually_pos (gain_zero hc ha hb)
    (hz ▸ hasDerivAt_gain (i := i) (j := j) (x := z) (y := x) (z := y) hK hc ha hb)
  -- the points stay inside the sides and near to the midpoints
  have near : ∀ u : ℝ, ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < 1/2 + t*u ∧ 1/2 + t*u < 1 := fun u => by
    have h : Tendsto (fun t : ℝ => 1/2 + t*u) (𝓝[>] 0) (𝓝 (1/2)) := by
      have : Continuous (fun t : ℝ => 1/2 + t*u) := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    exact h.eventually (Ioo_mem_nhds (by norm_num) (by norm_num))
  have near' : ∀ (P Q : Plane) (u : ℝ), ∀ᶠ t in 𝓝[>] (0:ℝ),
      dist (lineMap P Q (1/2 + t*u) : Plane) (midpoint ℝ P Q) < ε := fun P Q u => by
    have h : Tendsto (fun t : ℝ => dist (lineMap P Q (1/2 + t*u) : Plane) (midpoint ℝ P Q))
        (𝓝[>] 0) (𝓝 0) := by
      have h1 : Continuous (fun t : ℝ => dist (lineMap P Q (1/2 + t*u) : Plane)
          (midpoint ℝ P Q)) := by
        have : Continuous (lineMap P Q : ℝ → Plane) := AffineMap.lineMap_continuous
        fun_prop
      have h2 := (h1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
      have h3 : (lineMap P Q (1/2 + 0*u) : Plane) = midpoint ℝ P Q := by
        rw [midpoint, zero_mul, add_zero]; norm_num
      rwa [h3, dist_self] at h2
    exact h.eventually (gt_mem_nhds hε)
  obtain ⟨t, hgA, hgB, hgC, ⟨x0, x1⟩, ⟨y0, y1⟩, ⟨z0, z1⟩, nX, nY, nZ⟩ :=
    (gA.and (gB.and (gC.and ((near x).and ((near y).and ((near z).and
      ((near' B C x).and ((near' C A y).and (near' A B z))))))))).exists
  have x1' : 0 < 1/2 - t*x := by linarith
  have y1' : 0 < 1/2 - t*y := by linarith
  have z1' : 0 < 1/2 - t*z := by linarith
  refine ⟨lineMap B C (1/2 + t*x), lineMap C A (1/2 + t*y), lineMap A B (1/2 + t*z), ?_,
    nX, nY, nZ⟩
  have dA := dist_corner A B C y z t
  have dB := dist_corner B C A z x t
  have dC := dist_corner C A B x y t
  -- distances from the vertices
  have dl : ∀ (P Q : Plane) (u : ℝ), 0 < 1/2 + t*u →
      dist P (lineMap P Q (1/2 + t*u) : Plane) = (1/2 + t*u) * dist P Q := fun P Q u hu => by
    rw [dist_left_lineMap, Real.norm_of_nonneg hu.le]
  have dr : ∀ (P Q : Plane) (u : ℝ), 0 < 1/2 - t*u →
      dist (lineMap P Q (1/2 + t*u) : Plane) Q = (1/2 - t*u) * dist P Q := fun P Q u hu => by
    rw [dist_lineMap_right, show 1 - (1/2 + t*u) = 1/2 - t*u by ring, Real.norm_of_nonneg hu.le]
  -- areas
  have cA : |det A (lineMap A B (1/2 + t*z)) (lineMap C A (1/2 + t*y))| / 2
      = |det A B C| / 2 * ((1/2 + t*z) * (1/2 - t*y)) := by
    rw [show det A (lineMap A B (1/2 + t*z)) (lineMap C A (1/2 + t*y))
      = det A B C * ((1/2 + t*z) * (1/2 - t*y)) by simp only [det, lineMap_coord]; ring,
      abs_mul, abs_of_pos (mul_pos z0 y1')]; ring
  have cB : |det B (lineMap B C (1/2 + t*x)) (lineMap A B (1/2 + t*z))| / 2
      = |det A B C| / 2 * ((1/2 + t*x) * (1/2 - t*z)) := by
    rw [show det B (lineMap B C (1/2 + t*x)) (lineMap A B (1/2 + t*z))
      = det A B C * ((1/2 + t*x) * (1/2 - t*z)) by simp only [det, lineMap_coord]; ring,
      abs_mul, abs_of_pos (mul_pos x0 z1')]; ring
  have cC : |det C (lineMap C A (1/2 + t*y)) (lineMap B C (1/2 + t*x))| / 2
      = |det A B C| / 2 * ((1/2 + t*y) * (1/2 - t*x)) := by
    rw [show det C (lineMap C A (1/2 + t*y)) (lineMap B C (1/2 + t*x))
      = det A B C * ((1/2 + t*y) * (1/2 - t*x)) by simp only [det, lineMap_coord]; ring,
      abs_mul, abs_of_pos (mul_pos y0 x1')]; ring
  have hI : 0 < (1/2 + t*x) * (1/2 + t*y) * (1/2 + t*z)
      + (1/2 - t*x) * (1/2 - t*y) * (1/2 - t*z) := by positivity
  have cI : |det (lineMap B C (1/2 + t*x)) (lineMap C A (1/2 + t*y)) (lineMap A B (1/2 + t*z))| / 2
      = |det A B C| / 2 * ((1/2 + t*x) * (1/2 + t*y) * (1/2 + t*z)
      + (1/2 - t*x) * (1/2 - t*y) * (1/2 - t*z)) := by
    rw [show det (lineMap B C (1/2 + t*x)) (lineMap C A (1/2 + t*y)) (lineMap A B (1/2 + t*z))
      = det A B C * ((1/2 + t*x) * (1/2 + t*y) * (1/2 + t*z)
      + (1/2 - t*x) * (1/2 - t*y) * (1/2 - t*z)) by simp only [det, lineMap_coord]; ring,
      abs_mul, abs_of_pos hI]; ring
  have oA0 : 0 ≤ opp (dist B C) (dist C A) (dist A B) y z t := Real.sqrt_nonneg _
  have oB0 : 0 ≤ opp (dist C A) (dist A B) (dist B C) z x t := Real.sqrt_nonneg _
  have oC0 : 0 ≤ opp (dist A B) (dist B C) (dist C A) x y t := Real.sqrt_nonneg _
  -- the inner perimeter is positive, because the inner triangle has positive area
  have hU : 0 < opp (dist B C) (dist C A) (dist A B) y z t
      + opp (dist C A) (dist A B) (dist B C) z x t + opp (dist A B) (dist B C) (dist C A) x y t := by
    rcases oA0.lt_or_eq with h | h
    · linarith
    · exfalso
      rw [← dA, eq_comm, dist_eq_zero] at h
      rw [h, show ∀ P Q : Plane, det P Q Q = 0 from fun P Q => by rw [det]; ring] at cI
      have := mul_pos hK hI
      simp at cI
      rcases cI with h' | h'
      · exact hABC h'
      · linarith
  have dA' := (dist_comm _ _).trans dA
  have dB' := (dist_comm _ _).trans dB
  have dC' := (dist_comm _ _).trans dC
  have lA := dl A B z z0
  have lB := dl B C x x0
  have lC := dl C A y y0
  have rA := dr C A y y1'
  have rB := dr A B z z1'
  have rC := dr B C x x1'
  refine ⟨mem_openSegment _ _ x0 x1, mem_openSegment _ _ y0 y1, mem_openSegment _ _ z0 z1,
    ?_, ?_, ?_⟩ <;> rw [val_powerProduct, val_powerProduct, cI, dA', dB', dC']
  · rw [cA, dA, rA, lA]
    have h1 := mul_pos z0 hc
    have h2 := mul_pos y1' hb
    refine compare (mul_pos hK hI) (mul_pos hK (mul_pos z0 y1')) (by linarith) (by linarith) ?_
    rw [gain] at hgA
    convert hgA using 5
    ring
  · rw [cB, dB, rB, lB]
    have h1 := mul_pos x0 ha
    have h2 := mul_pos z1' hc
    refine compare (mul_pos hK hI) (mul_pos hK (mul_pos x0 z1')) (by linarith) (by linarith) ?_
    rw [gain] at hgB
    convert hgB using 5 <;> ring
  · rw [cC, dC, rC, lC]
    have h1 := mul_pos y0 hb
    have h2 := mul_pos x1' ha
    refine compare (mul_pos hK hI) (mul_pos hK (mul_pos y0 x1')) (by linarith) (by linarith) ?_
    rw [gain] at hgC
    convert hgC using 5 <;> ring

/-! ## 5. The conjecture -/

/-- For some triangle `A B C` there is a `μ`-minimal configuration. -/
def HasMinimalConfiguration (μ : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∃ A B C : Plane, AffineIndependent ℝ ![A, B, C] ∧ ∃ X Y Z, IsMinimalConfiguration μ A B C X Y Z

/-- For some triangle `A B C` the value of `μ` for the triangle `A' B C`, where `A'` moves on the
side `CA`, has a local minimum. -/
def HasLocalMinimum (μ : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∃ A B C : Plane, AffineIndependent ℝ ![A, B, C] ∧ ∃ P ∈ openSegment ℝ C A,
    IsLocalMinOn (fun A' => val μ A' B C) (openSegment ℝ C A) P

/-- The same with a strict local minimum. -/
def HasStrictLocalMinimum (μ : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∃ A B C : Plane, AffineIndependent ℝ ![A, B, C] ∧ ∃ P ∈ openSegment ℝ C A,
    ∀ᶠ A' in 𝓝[openSegment ℝ C A \ {P}] P, val μ P B C < val μ A' B C

lemma HasStrictLocalMinimum.hasLocalMinimum {μ : ℝ → ℝ → ℝ → ℝ} (h : HasStrictLocalMinimum μ) :
    HasLocalMinimum μ := by
  obtain ⟨A, B, C, hABC, P, hP, hmin⟩ := h
  refine ⟨A, B, C, hABC, P, hP, ?_⟩
  rw [eventually_nhdsWithin_iff] at hmin
  refine eventually_nhdsWithin_iff.2 (hmin.mono fun Q hQ hQS => ?_)
  by_cases hQP : Q = P
  · rw [hQP]
  · exact (hQ ⟨hQS, hQP⟩).le

/-- `val μ A' B C` increases strictly while `A'` moves from `C` to `A`, in every triangle. -/
def IncreasesOnSide (μ : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ A B C : Plane, AffineIndependent ℝ ![A, B, C] → ∀ t u : ℝ, 0 < t → t < u → u ≤ 1 →
    val μ (lineMap C A t) B C < val μ (lineMap C A u) B C

lemma IncreasesOnSide.no_localMinimum {μ : ℝ → ℝ → ℝ → ℝ} (h : IncreasesOnSide μ) :
    ¬ HasLocalMinimum μ := by
  rintro ⟨A, B, C, hABC, P, hP, hmin⟩
  rw [openSegment_eq_image_lineMap] at hP
  obtain ⟨u, ⟨hu0, hu1⟩, rfl⟩ := hP
  have hc : Continuous (lineMap C A : ℝ → Plane) := AffineMap.lineMap_continuous
  have h1 : Tendsto (lineMap C A : ℝ → Plane) (𝓝[<] u) (𝓝[openSegment ℝ C A] (lineMap C A u)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(hc.tendsto u).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [Ioo_mem_nhdsLT hu0] with t ht
    exact mem_openSegment _ _ ht.1 (ht.2.trans hu1)
  obtain ⟨t, ht, ht0, htu⟩ := ((h1.eventually hmin).and (Ioo_mem_nhdsLT hu0)).exists
  exact absurd (h A B C hABC t u ht0 htu hu1.le) (not_lt.2 ht)

lemma dist_moving (C A : Plane) {t u : ℝ} (htu : t ≤ u) :
    dist (lineMap C A t : Plane) (lineMap C A u) = (u - t) * dist C A := by
  rw [dist_lineMap_lineMap, dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 htu)]

lemma dist_from_C (C A : Plane) {t : ℝ} (ht : 0 ≤ t) :
    dist C (lineMap C A t : Plane) = t * dist C A := by
  rw [dist_left_lineMap, Real.norm_of_nonneg ht]

/-- The perimeter of `A' B C` grows at most in proportion to `A'C`. -/
lemma moving_convex (A B C : Plane) {t u : ℝ} (ht : 0 < t) (htu : t ≤ u) :
    t * dist (lineMap C A u : Plane) B ≤ u * dist (lineMap C A t : Plane) B
      + (u - t) * dist B C := by
  have h : t • ((lineMap C A u : Plane) - B)
      = u • ((lineMap C A t : Plane) - B) + (u - t) • (B - C) := by
    rw [lineMap_apply_module', lineMap_apply_module']
    module
  have h2 := norm_add_le (u • ((lineMap C A t : Plane) - B)) ((u - t) • (B - C))
  rw [← h, norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg ht.le,
    Real.norm_of_nonneg (ht.le.trans htu), Real.norm_of_nonneg (sub_nonneg.2 htu)] at h2
  simpa only [dist_eq_norm] using h2

/-- The distance from `B` is a convex function on the side. -/
lemma moving_convex' (A B C : Plane) {t u : ℝ} (ht : 0 < t) (htu : t ≤ u) :
    u * dist (lineMap C A t : Plane) B ≤ t * dist (lineMap C A u : Plane) B
      + (u - t) * dist B C := by
  have h : u • ((lineMap C A t : Plane) - B)
      = t • ((lineMap C A u : Plane) - B) + (u - t) • (C - B) := by
    rw [lineMap_apply_module', lineMap_apply_module']
    module
  have h2 := norm_add_le (t • ((lineMap C A u : Plane) - B)) ((u - t) • (C - B))
  rw [← h, norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg ht.le,
    Real.norm_of_nonneg (ht.le.trans htu), Real.norm_of_nonneg (sub_nonneg.2 htu)] at h2
  rw [dist_comm B C]
  simpa only [dist_eq_norm] using h2

lemma dist_ne_of_det {A B C : Plane} (h : det A B C ≠ 0) :
    0 < dist B C ∧ 0 < dist C A ∧ 0 < dist A B := by
  refine ⟨dist_pos.2 ?_, dist_pos.2 ?_, dist_pos.2 ?_⟩ <;> rintro rfl <;>
    exact h (by rw [det]; ring)

/-- If `i > 0` and `i + j > 0`, then `F^i U^j` increases strictly. -/
theorem powerProduct_increases {i j : ℝ} (hi : 0 < i) (hij : 0 < i + j) :
    IncreasesOnSide (powerProduct i j) := by
  intro A B C hABC t u ht htu hu1
  rw [affineIndependent_iff_det] at hABC
  obtain ⟨ha, hb, -⟩ := dist_ne_of_det hABC
  have hK : 0 < |det A B C| / 2 := by positivity
  have hu := ht.trans htu
  have hdet : ∀ s : ℝ, 0 < s → |det (lineMap C A s) B C| / 2 = |det A B C| / 2 * s := fun s hs => by
    rw [show det (lineMap C A s) B C = det A B C * s by simp only [det, lineMap_coord]; ring,
      abs_mul, abs_of_pos hs]; ring
  rw [val_powerProduct, val_powerProduct, hdet t ht, hdet u hu, dist_from_C C A ht.le,
    dist_from_C C A hu.le]
  have h1 := moving_convex A B C ht htu.le
  have h2 := dist_triangle (lineMap C A t : Plane) (lineMap C A u) B
  rw [dist_moving C A htu.le] at h2
  have p1 : 0 ≤ dist (lineMap C A t : Plane) B := dist_nonneg
  have p2 : 0 ≤ dist (lineMap C A u : Plane) B := dist_nonneg
  have q1 := mul_pos ht hb
  have q2 := mul_pos hu hb
  have U1 : 0 < dist B C + t * dist C A + dist (lineMap C A t : Plane) B := by linarith
  have U2 : 0 < dist B C + u * dist C A + dist (lineMap C A u : Plane) B := by linarith
  refine compare (mul_pos hK ht) (mul_pos hK hu) U1 U2 ?_
  rw [Real.log_mul hK.ne' ht.ne', Real.log_mul hK.ne' hu.ne']
  have l1 := Real.log_lt_log ht htu
  have l2 : Real.log (dist B C + t * dist C A + dist (lineMap C A t : Plane) B)
      ≤ Real.log (dist B C + u * dist C A + dist (lineMap C A u : Plane) B) :=
    Real.log_le_log U1 (by linarith)
  have l3 : Real.log t + Real.log (dist B C + u * dist C A + dist (lineMap C A u : Plane) B)
      ≤ Real.log u + Real.log (dist B C + t * dist C A + dist (lineMap C A t : Plane) B) := by
    rw [← Real.log_mul ht.ne' U2.ne', ← Real.log_mul hu.ne' U1.ne']
    exact Real.log_le_log (mul_pos ht U2) (by linarith)
  generalize Real.log (dist B C + t * dist C A + dist (lineMap C A t : Plane) B) = V1 at *
  generalize Real.log (dist B C + u * dist C A + dist (lineMap C A u : Plane) B) = V2 at *
  rcases le_total 0 j with hj | hj
  · nlinarith [mul_pos hi (sub_pos.2 l1), mul_nonneg hj (sub_nonneg.2 l2)]
  · nlinarith [mul_pos hij (sub_pos.2 l1),
      mul_nonneg (neg_nonneg.2 hj) (sub_nonneg.2 l3)]

lemma powerProduct_symmetric (i j : ℝ) : Symmetric3 (powerProduct i j) := by
  intro a b c
  constructor <;> simp only [powerProduct, area, perimeter]
  · rw [show b + a + c = a + b + c by ring, show (a+b+c)/2 * ((a+b+c)/2 - b) * ((a+b+c)/2 - a)
      = (a+b+c)/2 * ((a+b+c)/2 - a) * ((a+b+c)/2 - b) by ring]
  · rw [show a + c + b = a + b + c by ring, show (a+b+c)/2 * ((a+b+c)/2 - a) * ((a+b+c)/2 - c)
      * ((a+b+c)/2 - b) = (a+b+c)/2 * ((a+b+c)/2 - a) * ((a+b+c)/2 - b) * ((a+b+c)/2 - c) by ring]

/-- The triangle with the sides 3, 4, 5. -/
lemma triangle345 : ∃ A B C : Plane, AffineIndependent ℝ ![A, B, C] ∧
    dist B C = 5 ∧ dist C A = 4 ∧ dist A B = 3 := by
  refine ⟨!₂[0, 0], !₂[3, 0], !₂[0, 4], ?_, ?_, ?_, ?_⟩
  · rw [affineIndependent_iff_det]; norm_num [det]
  all_goals
    rw [← sq_eq_sq₀ dist_nonneg (by norm_num), dist_sq]; norm_num

/-- **The first direction of the conjecture is false** for all products `F^i U^j` with `i > 0`,
`i + j > 0` and `j ≠ 0`: there is a minimal configuration, but no local minimum. -/
theorem powerProduct_counterexample {i j : ℝ} (hi : 0 < i) (hj : j ≠ 0) (hij : 0 < i + j) :
    Symmetric3 (powerProduct i j) ∧ HasMinimalConfiguration (powerProduct i j) ∧
      ¬ HasLocalMinimum (powerProduct i j) := by
  refine ⟨powerProduct_symmetric i j, ?_, (powerProduct_increases hi hij).no_localMinimum⟩
  obtain ⟨A, B, C, h, h1, h2, h3⟩ := triangle345
  obtain ⟨X, Y, Z, hm, -⟩ := minimal_configuration_near_midpoints i j hi.ne' hj hij.ne' A B C h
    (by rw [h1, h2]; norm_num) (by rw [h2, h3]; norm_num) (by rw [h1, h3]; norm_num) 1 one_pos
  exact ⟨A, B, C, h, X, Y, Z, hm⟩

/-! ## 6. The equilateral triangle with the side 13 -/

/-- The longest side plus `ε` times the perimeter. -/
def longestPlus (ε : ℝ) (a b c : ℝ) : ℝ := max a (max b c) + ε * perimeter a b c

lemma longestPlus_symmetric (ε : ℝ) : Symmetric3 (longestPlus ε) := by
  intro a b c
  constructor <;> simp only [longestPlus, perimeter]
  · rw [max_left_comm]; ring
  · rw [max_comm b c]; ring

/-- The equilateral triangle with the side 13, and points that divide the sides 8 : 5. The inner
triangle has the sides 7, 7, 7 and each corner has the sides 5, 7, 8. -/
theorem equilateral_thirteen : ∃ A B C X Y Z : Plane, AffineIndependent ℝ ![A, B, C] ∧
    (dist B C = 13 ∧ dist C A = 13 ∧ dist A B = 13) ∧
    (X ∈ openSegment ℝ B C ∧ Y ∈ openSegment ℝ C A ∧ Z ∈ openSegment ℝ A B) ∧
    (dist B X = 8 ∧ dist C Y = 8 ∧ dist A Z = 8) ∧ (dist X C = 5 ∧ dist Y A = 5 ∧ dist Z B = 5) ∧
    (dist Y Z = 7 ∧ dist Z X = 7 ∧ dist X Y = 7) := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨!₂[0, 0], !₂[13, 0], !₂[13/2, 13/2*√3], lineMap !₂[13, 0] !₂[13/2, 13/2*√3] (8/13 : ℝ),
    lineMap !₂[13/2, 13/2*√3] !₂[0, 0] (8/13 : ℝ), lineMap !₂[0, 0] !₂[13, 0] (8/13 : ℝ),
    ?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · rw [affineIndependent_iff_det]
    simp only [det, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have : 0 < √3 := by positivity
    nlinarith
  all_goals first
    | exact mem_openSegment _ _ (by norm_num) (by norm_num)
    | (rw [← sq_eq_sq₀ dist_nonneg (by norm_num), dist_sq]
       simp only [lineMap_coord, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
       ring_nf
       try norm_num [mul_pow, h3])

theorem longestPlus_increases {ε : ℝ} (hε : 0 < ε) : IncreasesOnSide (longestPlus ε) := by
  intro A B C hABC t u ht htu hu1
  rw [affineIndependent_iff_det] at hABC
  obtain ⟨ha, hb, -⟩ := dist_ne_of_det hABC
  have hu := ht.trans htu
  simp only [val, longestPlus, perimeter]
  rw [dist_from_C C A ht.le, dist_from_C C A hu.le]
  have h1 := moving_convex A B C ht htu.le
  have h2 : dist (lineMap C A t : Plane) B < (u - t) * dist C A + dist (lineMap C A u : Plane) B := by
    rw [← dist_moving C A htu.le, dist_lt_dist_add_dist_iff]
    rintro ⟨r, -, hr⟩
    have e : ∀ k : Fin 2, C k + t * (A k - C k) + r * (B k - (C k + t * (A k - C k)))
        = C k + u * (A k - C k) := fun k => by
      rw [← lineMap_coord, ← lineMap_coord, ← lineMap_coord, hr]
    have e0 := e 0
    have e1 := e 1
    have hr0 : r * det A B C = 0 := by
      rw [det]; linear_combination (A 0 - C 0) * e1 - (A 1 - C 1) * e0
    have hr1 : r = 0 := (mul_eq_zero.1 hr0).resolve_right hABC
    rw [hr1, lineMap_apply_zero] at hr
    have := dist_moving C A htu.le
    rw [hr, dist_self] at this
    have := mul_pos (sub_pos.2 htu) hb
    linarith
  have h3 : dist (lineMap C A t : Plane) B ≤ max (dist B C) (dist (lineMap C A u : Plane) B) := by
    have h := moving_convex' A B C ht htu.le
    have m1 := mul_le_mul_of_nonneg_left (le_max_left (dist B C) (dist (lineMap C A u : Plane) B))
      (sub_pos.2 htu).le
    have m2 := mul_le_mul_of_nonneg_left (le_max_right (dist B C) (dist (lineMap C A u : Plane) B))
      ht.le
    exact le_of_mul_le_mul_left (by linarith) hu
  have h4 : max (dist B C) (max (t * dist C A) (dist (lineMap C A t : Plane) B))
      ≤ max (dist B C) (max (u * dist C A) (dist (lineMap C A u : Plane) B)) := by
    refine max_le (le_max_left _ _) (max_le ?_ ?_)
    · exact (mul_le_mul_of_nonneg_right htu.le hb.le).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    · exact h3.trans (max_le_max le_rfl (le_max_right _ _))
  have h5 := mul_lt_mul_of_pos_left (show dist B C + t * dist C A + dist (lineMap C A t : Plane) B
    < dist B C + u * dist C A + dist (lineMap C A u : Plane) B by linarith) hε
  linarith

/-- A second counterexample to the first direction: the longest side plus `ε` times the perimeter,
with `0 < ε < 1`. -/
theorem longestPlus_counterexample {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    Symmetric3 (longestPlus ε) ∧ HasMinimalConfiguration (longestPlus ε) ∧
      ¬ HasLocalMinimum (longestPlus ε) := by
  refine ⟨longestPlus_symmetric ε, ?_, (longestPlus_increases hε).no_localMinimum⟩
  obtain ⟨A, B, C, X, Y, Z, h, -, ⟨mX, mY, mZ⟩, ⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, c1, c2, c3⟩ :=
    equilateral_thirteen
  refine ⟨A, B, C, h, X, Y, Z, mX, mY, mZ, ?_, ?_, ?_⟩ <;>
    simp only [val, longestPlus, perimeter]
  · rw [dist_comm Z Y, c1, c2, c3, b2, a3]; norm_num; linarith
  · rw [dist_comm X Z, c1, c2, c3, b3, a1]; norm_num; linarith
  · rw [dist_comm Y X, c1, c2, c3, b1, a2]; norm_num; linarith

/-! ## 7. The other direction: the shortest side -/

/-- The shortest side. -/
def shortest (a b c : ℝ) : ℝ := min a (min b c)

/-- **The second direction of the conjecture is false** for the shortest side: there is a strict
local minimum, but no minimal configuration in any triangle. -/
theorem shortest_counterexample :
    Symmetric3 shortest ∧ HasStrictLocalMinimum shortest ∧ ¬ HasMinimalConfiguration shortest := by
  refine ⟨fun a b c => ⟨min_left_comm a b c, by simp only [shortest, min_comm b c]⟩, ?_, ?_⟩
  · refine ⟨!₂[8, 0], !₂[4, 3], !₂[0, 0], ?_, lineMap !₂[0, 0] !₂[8, 0] (1/2 : ℝ),
      mem_openSegment _ _ (by norm_num) (by norm_num), ?_⟩
    · rw [affineIndependent_iff_det]
      simp only [det, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; norm_num
    have hBC : dist (!₂[4, 3] : Plane) !₂[0, 0] = 5 := by
      rw [← sq_eq_sq₀ dist_nonneg (by norm_num), dist_sq]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; norm_num
    have hCA : dist (!₂[0, 0] : Plane) !₂[8, 0] = 8 := by
      rw [← sq_eq_sq₀ dist_nonneg (by norm_num), dist_sq]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; norm_num
    have hAB : ∀ s : ℝ, dist (lineMap !₂[0, 0] !₂[8, 0] s : Plane) !₂[4, 3] ^ 2
        = (8*s - 4)^2 + 9 := fun s => by
      rw [dist_sq]; simp only [lineMap_coord, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
    have hP : val shortest (lineMap !₂[0, 0] !₂[8, 0] (1/2 : ℝ)) !₂[4, 3] !₂[0, 0] ≤ 3 := by
      refine (min_le_right _ _).trans ((min_le_right _ _).trans ?_)
      have := hAB (1/2)
      norm_num at this
      nlinarith [dist_nonneg (x := (lineMap !₂[0, 0] !₂[8, 0] (1/2 : ℝ) : Plane)) (y := !₂[4, 3])]
    -- near `P` the distance from `C` is larger than 3
    have hnear : ∀ᶠ Q in 𝓝 (lineMap !₂[0, 0] !₂[8, 0] (1/2 : ℝ) : Plane),
        3 < dist (!₂[0, 0] : Plane) Q := by
      have : Continuous fun Q : Plane => dist (!₂[0, 0] : Plane) Q := by fun_prop
      refine (this.tendsto _).eventually (lt_mem_nhds ?_)
      rw [dist_from_C _ _ (by norm_num), hCA]; norm_num
    filter_upwards [nhdsWithin_le_nhds hnear, self_mem_nhdsWithin] with Q hQ hQ'
    refine hP.trans_lt ?_
    obtain ⟨hQ1, hQ2⟩ := hQ'
    rw [openSegment_eq_image_lineMap] at hQ1
    obtain ⟨s, -, rfl⟩ := hQ1
    have hs : s ≠ 1/2 := fun h => hQ2 (by rw [h]; rfl)
    refine lt_min (by rw [hBC]; norm_num) (lt_min hQ ?_)
    have h1 := hAB s
    have h2 : 0 < (8*s - 4)^2 := by
      have : 8*s - 4 ≠ 0 := fun h => hs (by linarith)
      positivity
    nlinarith [dist_nonneg (x := (lineMap !₂[0, 0] !₂[8, 0] s : Plane)) (y := !₂[4, 3])]
  · rintro ⟨A, B, C, -, X, Y, Z, h⟩
    have h1 := h.cornerA
    have h2 := h.cornerB
    have h3 := h.cornerC
    simp only [val, shortest] at h1 h2 h3
    rw [dist_comm Z Y] at h1
    rw [dist_comm X Z] at h2
    rw [dist_comm Y X] at h3
    have k1 := h1.trans_le (min_le_left _ _)
    have k2 := h2.trans_le (min_le_left _ _)
    have k3 := h3.trans_le (min_le_left _ _)
    exact lt_irrefl _ (lt_min k1 (lt_min k2 k3))

/-- **The conjecture is false in both directions.** It says: a `μ`-minimal configuration exists if
and only if `μ` has a local minimum on the side `CA`. -/
theorem conjecture_false :
    (¬ ∀ μ : ℝ → ℝ → ℝ → ℝ, Symmetric3 μ → HasMinimalConfiguration μ → HasLocalMinimum μ) ∧
    (¬ ∀ μ : ℝ → ℝ → ℝ → ℝ, Symmetric3 μ → HasLocalMinimum μ → HasMinimalConfiguration μ) := by
  constructor
  · intro h
    obtain ⟨h1, h2, h3⟩ := powerProduct_counterexample (i := 1) (j := 1) one_pos one_ne_zero
      (by norm_num)
    exact h3 (h _ h1 h2)
  · intro h
    obtain ⟨h1, h2, h3⟩ := shortest_counterexample
    exact h3 (h _ h1 h2.hasLocalMinimum)

/-! ## 8. The area -/

/-- The classic fact for the area: the inner triangle is never smaller than all three corners. -/
theorem area_no_minimal_configuration : ¬ HasMinimalConfiguration area := by
  rintro ⟨A, B, C, hABC, X, Y, Z, h⟩
  rw [affineIndependent_iff_det] at hABC
  obtain ⟨mX, mY, mZ, h1, h2, h3⟩ := h
  rw [openSegment_eq_image_lineMap] at mX mY mZ
  obtain ⟨x, ⟨x0, x1⟩, rfl⟩ := mX
  obtain ⟨y, ⟨y0, y1⟩, rfl⟩ := mY
  obtain ⟨z, ⟨z0, z1⟩, rfl⟩ := mZ
  have x1' := sub_pos.2 x1
  have y1' := sub_pos.2 y1
  have z1' := sub_pos.2 z1
  have hK : 0 < |det A B C| := by positivity
  simp only [val, area_eq] at h1 h2 h3
  have hP : 0 < x * y * z := by positivity
  have hQ : 0 < (1 - x) * (1 - y) * (1 - z) := by positivity
  rw [show det (lineMap B C x) (lineMap C A y) (lineMap A B z)
      = det A B C * (x * y * z + (1 - x) * (1 - y) * (1 - z)) by
        simp only [det, lineMap_coord]; ring, abs_mul, abs_of_pos (add_pos hP hQ)] at h1 h2 h3
  rw [show det A (lineMap A B z) (lineMap C A y) = det A B C * (z * (1 - y)) by
        simp only [det, lineMap_coord]; ring, abs_mul, abs_of_pos (mul_pos z0 y1')] at h1
  rw [show det B (lineMap B C x) (lineMap A B z) = det A B C * (x * (1 - z)) by
        simp only [det, lineMap_coord]; ring, abs_mul, abs_of_pos (mul_pos x0 z1')] at h2
  rw [show det C (lineMap C A y) (lineMap B C x) = det A B C * (y * (1 - x)) by
        simp only [det, lineMap_coord]; ring, abs_mul, abs_of_pos (mul_pos y0 x1')] at h3
  -- the product of the corners is `P Q`, and the inner area is `I = P + Q`
  set I := x * y * z + (1 - x) * (1 - y) * (1 - z) with hI
  have hI0 : 0 < I := add_pos hP hQ
  replace h1 : I < z * (1 - y) := lt_of_mul_lt_mul_left (by linarith) hK.le
  replace h2 : I < x * (1 - z) := lt_of_mul_lt_mul_left (by linarith) hK.le
  replace h3 : I < y * (1 - x) := lt_of_mul_lt_mul_left (by linarith) hK.le
  have hsum : z * (1 - y) + x * (1 - z) + y * (1 - x) = 1 - I := by rw [hI]; ring
  have hprod : 4 * ((z * (1 - y)) * (x * (1 - z)) * (y * (1 - x))) ≤ I ^ 2 := by
    have : I ^ 2 - 4 * ((z * (1 - y)) * (x * (1 - z)) * (y * (1 - x)))
      = (x * y * z - (1 - x) * (1 - y) * (1 - z)) ^ 2 := by rw [hI]; ring
    nlinarith [sq_nonneg (x * y * z - (1 - x) * (1 - y) * (1 - z))]
  generalize z * (1 - y) = α at *
  generalize x * (1 - z) = β at *
  generalize y * (1 - x) = γ at *
  clear_value I
  -- with `p = α - I` and so on, all positive: `α β γ > I ^ 2 (α + β + γ - 2 I)`
  have k : I ^ 2 * (α + β + γ - 2 * I) < α * β * γ := by
    have p := sub_pos.2 h1
    have q := sub_pos.2 h2
    have r := sub_pos.2 h3
    have : α * β * γ - I ^ 2 * (α + β + γ - 2 * I) = I * ((α - I) * (β - I) + (β - I) * (γ - I)
      + (γ - I) * (α - I)) + (α - I) * (β - I) * (γ - I) := by ring
    have : 0 < I * ((α - I) * (β - I) + (β - I) * (γ - I)
      + (γ - I) * (α - I)) + (α - I) * (β - I) * (γ - I) := by positivity
    linarith
  rw [hsum] at k
  have : 0 < I ^ 2 * (1 - 4 * I) := mul_pos (by positivity) (by linarith)
  nlinarith

end InscribedTriangle

#print axioms InscribedTriangle.minimal_configuration_near_midpoints
#print axioms InscribedTriangle.no_speeds
#print axioms InscribedTriangle.powerProduct_increases
#print axioms InscribedTriangle.powerProduct_counterexample
#print axioms InscribedTriangle.equilateral_thirteen
#print axioms InscribedTriangle.longestPlus_counterexample
#print axioms InscribedTriangle.shortest_counterexample
#print axioms InscribedTriangle.conjecture_false
#print axioms InscribedTriangle.area_no_minimal_configuration
