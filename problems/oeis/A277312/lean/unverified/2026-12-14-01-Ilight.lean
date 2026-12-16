import Irow
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma shift_count {X V : ℕ} (hX : 2 ≤ X) (hV : 2 ≤ V)
    {A : Finset ℕ} (ha : A ⊆ Icc 1 (X / V^1000)) :
    ((A.biUnion (shiftSift X V)).card : ℝ) ≤
    4 * X * W X ^ 3 * (∑ m ∈ A, (m:ℝ)⁻¹) / (Real.log V)^2 + (X:ℝ)/(V:ℝ)^10 := by
  have hV0 : 0 < V := by omega
  refine le_trans (Nat.cast_le.mpr card_biUnion_le) ?_
  rw [Nat.cast_sum]
  have hstep (m : ℕ) (hm : m ∈ A) :=
    shift_bound hX hV (mem_Icc.mp (ha hm)).1 ((mem_Icc.mp (ha hm)).2.trans (Nat.div_le_self ..))
  refine (sum_le_sum hstep).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  apply _root_.add_le_add
  · exact le_of_eq (by ring)
  · have hc : (A).card ≤ X / V^1000 :=
      (card_le_card ha).trans (by rw [Nat.card_Icc]; generalize X / V^1000 = u; omega)
    have hh : ((A).card:ℝ) * (V:ℝ)^1000 ≤ X := by
      exact_mod_cast (Nat.le_div_iff_mul_le (by positivity)).mp hc
    rw [le_div_iff₀ (by positivity), mul_assoc, ← pow_add]
    exact hh

lemma shift_light     {A : ℕ → ℕ → Finset ℕ} {e : ℕ → ℝ}
    (ha : ∀ R Y, A R Y ⊆ Icc 1 (Y / levelR R ^ 1000)) (he : Saving e)
    (hmass : ∀ᶠ R : ℕ in atTop, ∀ Y ≤ sizeR R,
      ∑ m ∈ A R Y, (m:ℝ)⁻¹ ≤ e R * Real.log (sizeR R)) :
    Light fun R Y => (A R Y).biUnion (shiftSift Y (levelR R)) := by
  intro C hc
  filter_upwards [hmass,he.2 (8*C) (by positivity),eventually_ge_atTop 4,
    log_size_upper,scale_poly (C := 2*C) (by positivity)] with R hd hw hR htop he' Y hY hy
  let V := levelR R
  let X := sizeR R
  let B := exponentR R
  have hV := level_ge R
  have hv : (1:ℝ) < V := by exact_mod_cast hV
  have hv' := Real.log_pos hv
  have hY2 : 2 ≤ Y := by have := block_lower (show 1 ≤ R by omega); omega
  have hX : 2 ≤ X := hY2.trans hy
  have hx : 0 < Real.log X := Real.log_pos (by exact_mod_cast hX)
  have hwp := W_pos (show 1 ≤ X by omega)
  have hlog : Real.log X = B * Real.log V := (log_sizes R).2
  have hbound := shift_count hY2 hV (ha R Y)
  have he0 := he.1 R
  have ht : 8*C*(R:ℝ)^2 * (B:ℝ)^2 * W X ^ 3 * e R ≤ 1 := by
    calc
      _ ≤ 8*C*W X ^ 2 * W X ^ 2 * W X ^ 3 * e R := by
        have ha : (B:ℝ) ≤ W X := exponent_le_W R
        have hr : (R:ℝ) ≤ W X := le_trans (by exact_mod_cast
          (show R ≤ B by unfold B exponentR; omega)) ha
        gcongr
      _ = 8*C*W X ^ 7*e R := by ring
      _ ≤ _ := hw
  have hm : C * (R:ℝ)^2 * Real.log X *
      (4 * Y * W Y ^ 3 * (∑ m ∈ A R Y, (m:ℝ)⁻¹) / (Real.log V)^2)
      ≤ (Y:ℝ)/2 := by
    calc
      _ ≤ C * (R:ℝ)^2 * Real.log X *
          (4 * Y * W X ^ 3 * (e R * Real.log X) / (Real.log V)^2) := by
        have hwp' := W_pos (show 1 ≤ Y by omega)
        have hw' : W Y ≤ W X := W_mono (by omega) hy
        have hm : (∑ m ∈ A R Y, (m:ℝ)⁻¹) ≤ e R * Real.log X := hd Y hy
        have hh : 0 ≤ ∑ m ∈ A R Y, (m:ℝ)⁻¹ := sum_nonneg fun _ _ => by positivity
        gcongr
      _ = (Y:ℝ)/2 * (8*C*(R:ℝ)^2 * (B:ℝ)^2 * W X ^ 3 * e R) := by
        rw [hlog]; field_simp; ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) ht
  have herr : C * (R:ℝ)^2 * Real.log X * ((Y:ℝ)/(V:ℝ)^10) ≤ (Y:ℝ)/2 := by
    have h1 : Real.log X ≤ V := by
      linarith [log_size_level R,show (0:ℝ) ≤ 2^(5*R) by positivity]
    have hl' : 2*C*(R:ℝ)^2 * Real.log X ≤ (V:ℝ)^10 := by
      refine le_trans ?_ (pow_le_pow_right₀ hv.le (by decide : 2 ≤ 10))
      rw [sq (V:ℝ)]
      exact mul_le_mul (he'.trans h1) h1 hx.le (by positivity)
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [mul_le_mul_of_nonneg_left hl' (Nat.cast_nonneg (α:=ℝ) Y)]
  refine (mul_le_mul_of_nonneg_left hbound
    (by positivity : 0 ≤ C * (R:ℝ)^2 * Real.log X)).trans ?_
  rw [mul_add]
  linarith only [hm,herr]

#print axioms shift_light
end OMA.A277312
