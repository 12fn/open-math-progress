import Sline
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


lemma meets_scale {Y a b A B g w : ℕ} {F : ℝ} (hA : a < 2*A) (hB : b < 2*B)
    (hb : g*Nat.gcd A B*w ≤ b)
    (hf : 0 < F) (hg : F ≤ g) (h : F*a*b ≤ (g:ℝ)*Y) :
    F*a*w ≤ (Y:ℝ) ∧ F*a*w ≤ 4*(Nat.lcm A B:ℝ) := by
  have h0 : 0 < Nat.gcd A B := Nat.gcd_pos_of_pos_left _ (by omega)
  have hw : g*w ≤ b := (Nat.mul_le_mul_right w (Nat.le_mul_of_pos_right g h0)).trans hb
  constructor
  · apply le_of_mul_le_mul_left _ (hf.trans_le hg)
    calc
      (g:ℝ)*(F*a*w) = F*a*(g*w) := by ring
      _ ≤ F*a*b := mul_le_mul_of_nonneg_left (by exact_mod_cast hw) (by positivity)
      _ ≤ _ := h
  · apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr h0 : (0:ℝ) < A.gcd B)
    calc
      (A.gcd B:ℝ)*(F*a*w) ≤ (A.gcd B:ℝ)*((g:ℝ)*a*w) := by gcongr
      _ ≤ (A.gcd B:ℝ)*(4*(Nat.lcm A B:ℝ)) := by
        norm_cast
        calc
          A.gcd B*(g*a*w) = a*(g*A.gcd B*w) := by ring
          _ ≤ a*b := Nat.mul_le_mul_left _ hb
          _ ≤ 2*A*(2*B) := Nat.mul_le_mul hA.le hB.le
          _ = A.gcd B*(4*Nat.lcm A B) := by
            rw [mul_left_comm _ 4, Nat.gcd_mul_lcm]
            ring

lemma meets_weight {Y a b A B g w : ℕ} {F : ℝ} (ha : 0 < a) (hw : 0 < w)
    (hA : a < 2*A) (hB : b < 2*B) (hb : g*Nat.gcd A B*w ≤ b)
    (hf : 0 < F) (hg : F ≤ g) (h : F*a*b ≤ (g:ℝ)*Y) :
    ((meets Y a b A B).card : ℝ)*F ≤ 5 * (Y:ℝ) * ((a:ℝ)⁻¹ * (w:ℝ)⁻¹) := by
  have hA0 : 0 < A := by omega
  have hB0 : 0 < B := by omega
  have hl := Nat.lcm_pos hA0 hB0
  obtain ⟨hm,hn⟩ := meets_scale hA hB hb hf hg h
  rw [← mul_inv,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (meets_count hA0 hB0) hf.le) (by positivity)).trans ?_
  have h2 := mul_le_mul_of_nonneg_left hn (show 0 ≤ (Y:ℝ)/Nat.lcm A B by positivity)
  have h3 : (Y:ℝ)/Nat.lcm A B*(4*(Nat.lcm A B:ℝ)) = 4*Y := by
    rw [mul_left_comm,div_mul_cancel₀ _ (by positivity)]
  linarith only [hm,h2,h3]
#print axioms meets_weight
end OMA.A277312
