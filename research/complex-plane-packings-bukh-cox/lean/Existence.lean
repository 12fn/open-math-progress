import Witness
namespace Lift

theorem scaleQ (p : Poly) (x : I → ℝ) (b : ℝ) :
    bil (fun i => x i / b) (fun i => x i / b) p = bil x x p / b^2 := by
  induction p with
  | nil => simp [bil]
  | cons v p ih =>
    obtain ⟨a,i,j⟩ := v
    simp only [bil, ih, add_div]
    ring

theorem clearPivot (z : Space) (hz : z ∈ Box) (i : I) (hi : 71 * 10^10 < |center i|) :
    pt center right z i / 10^24 ≠ 0 := by
  apply div_ne_zero _ (by norm_num)
  intro h
  have hl : (71:ℝ) * 10^10 < |(center i : ℝ)| := by exact_mod_cast hi
  have h' : (center i : ℝ) = -shift right z i := eq_neg_of_add_eq_zero_left h
  rw [h', abs_neg] at hl
  exact hl.not_ge (shiftBound _ good.1 z hz i)

theorem exists_twelve_system :
    ∃ x : I → ℝ, x 0 = 1 ∧ 0 < x 1 ∧
    x 2 ≠ 0 ∧ x 22 ≠ 0 ∧ x 42 ≠ 0 ∧ x 62 ≠ 0 ∧
    ∀ j, bil x x (system j) = 0 := by
  obtain ⟨z,hz,hs⟩ := root good
  refine ⟨fun i => pt center right z i / 10^24, ?_, ?_,
    clearPivot z hz 2 (by decide +kernel), clearPivot z hz 22 (by decide +kernel),
    clearPivot z hz 42 (by decide +kernel), clearPivot z hz 62 (by decide +kernel), ?_⟩
  · have he : ∀ k, right 0 k = 0 := by decide +kernel
    have hc : center 0 = 10^24 := by decide +kernel
    norm_num [pt, shift, he, hc]
  · have hc : 71 * 10^10 < center 1 := by decide +kernel
    have hc' : (71:ℝ) * 10^10 < (center 1 : ℝ) := by exact_mod_cast hc
    apply div_pos _ (by norm_num)
    unfold pt
    linarith [(abs_le.mp (shiftBound _ good.1 z hz 1)).1]
  · intro j
    rw [scaleQ, hs, zero_div]

#print axioms Lift.exists_twelve_system
end Lift
