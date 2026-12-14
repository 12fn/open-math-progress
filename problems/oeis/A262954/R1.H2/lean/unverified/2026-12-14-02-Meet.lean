import Linear
namespace A262954.LogBound
open Finset Mesh DivSum
open scoped Classical
noncomputable section
variable {m n p k D H Z : ℕ}

theorem quartic_avg {L : ℝ} (hl : 1 ≤ L) (hH : 0<H) (hb : har (2*H^2) ≤ L) :
    ∑ x ∈ range H, ∑ y ∈ range H, tau ((8:ℤ)*y^4-8*x^4).natAbs ≤
      56*(H:ℝ)^2*L^16 := by
  have hl' : 0 ≤ L := by linarith
  have hp (n) : 0 ≤ har n := by rw [har_eq]; exact sum_nonneg fun _ _ => by positivity
  have ha : har (2*H)^8 ≤ L^16 :=
    (pow_le_pow_left₀ (hp _) ((har_mono (by nlinarith : 2*H ≤ 2*H^2)).trans hb) 8).trans
      (pow_le_pow_right₀ hl (by decide))
  have hq : har (2*H^2)^16 ≤ L^16 := pow_le_pow_left₀ (hp _) hb _
  have h₁ := (line_sum H).trans (mul_le_mul_of_nonneg_left ha (by positivity))
  have h₂ := (quad_avg H).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hq (by positivity)) (by norm_num))
  have h₃ := mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by norm_num : (0:ℝ) ≤ 4)
  rw [← sum_add_distrib,mul_sum] at h₃
  apply le_trans _ (h₃.trans_eq (by ring))
  apply sum_le_sum
  intro x _
  rw [← sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro y _
  rw [factor_diff]
  exact tau_triple ..

theorem meet_log {T : Finset ℕ} {L : ℝ} (ht : T ⊆ Icc 1 D) (hz : 0 < Z)
    (hT : ∀ q ∈ T, Z ≤ q) (hl : 1 ≤ L) (hH : 0<H) (hb : har (2*H^2) ≤ L) :
    (∑ q ∈ T, meet H q / q) ≤ H*har D + 56*(H:ℝ)^2*L^16/Z := by
  have he : (∑ q ∈ T, meet H q / q) = ∑ x ∈ range H, ∑ y ∈ range H, dupl T x y := by
    simp_rw [meet,sum_div]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    rw [sum_comm]
    rfl
  rw [he]
  apply le_trans (b := ∑ x ∈ range H, ∑ y ∈ range H,
    ((if x=y then har D else 0) + tau ((8:ℤ)*y^4-8*x^4).natAbs/Z))
  · refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
    split
    · rename_i hxy
      subst y
      exact (dupl_self ht x).trans (le_add_of_nonneg_right
        (div_nonneg (tau_pos _) (by positivity)))
    · rename_i hxy
      rw [zero_add]
      exact dupl_off hz hT hxy
  · simp_rw [sum_add_distrib,sum_ite_eq,← sum_div]
    apply add_le_add _ (div_le_div_of_nonneg_right (quartic_avg hl hH hb) (by positivity))
    rw [sum_congr rfl (fun _ hx => if_pos hx),sum_const,card_range,nsmul_eq_mul]

end
end A262954.LogBound
