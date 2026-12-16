import CrossCost
namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}
open Typical (tilt drift tilt_le tilt_eq)
variable {l t₀ r₀ K F : ℕ} {S : Finset ℕ}
open Arc (trace segment cut)
open Mesh (har har_pow har_mono meet)
variable {E C J : ℕ}
open OMA.S_oeis_a262954 (a)

theorem optimize_triple (i j k : ℕ) :
    LogBound.tau (8*i*j*k) ≤ 2*(LogBound.tau i^2*LogBound.tau j^2+LogBound.tau k^2) := by
  have h8 : LogBound.tau 8 = 4 := by
    unfold LogBound.tau
    exact_mod_cast (show (Nat.divisors 8).card=4 by decide)
  have ht : LogBound.tau (8*i*j*k) ≤ 4*LogBound.tau i*LogBound.tau j*LogBound.tau k := by
    apply (tau_prod _ _).trans
    apply mul_le_mul_of_nonneg_right _ (tau_pos k)
    apply (tau_prod _ _).trans
    apply mul_le_mul_of_nonneg_right _ (tau_pos j)
    rw [← h8]
    exact tau_prod ..
  linarith only [ht,sq_nonneg (LogBound.tau i*LogBound.tau j-LogBound.tau k)]

theorem quartic_low {L : ℝ} (hl : 1 ≤ L) (hH : 0<H) (hb : har (2*H^2) ≤ L) :
    ∑ x ∈ range H, ∑ y ∈ range H, LogBound.tau ((8:ℤ)*y^4-8*x^4).natAbs ≤
      32*(H:ℝ)^2*L^7 := by
  have hp (n) : 0≤har n := by unfold har;positivity
  have ha : har (2*H)^6 ≤ L^7 :=
    (pow_le_pow_left₀ (hp _) ((har_mono (by nlinarith : 2*H ≤ 2*H^2)).trans hb) 6).trans
      (pow_le_pow_right₀ hl (by decide))
  have hq : har (2*H^2)^7 ≤ L^7 := pow_le_pow_left₀ (hp _) hb _
  have h₁ := linear_pair H
  have h₂ := quad_second H
  have hh := sum_le_sum (s:=range H) fun x _ => sum_le_sum (s:=range H) fun y _ =>
    optimize_triple (Nat.dist x y) (x+y) (x^2+y^2)
  simp_rw [← factor_diff,← mul_sum,sum_add_distrib] at hh
  linarith only [hh,h₁,h₂,mul_le_mul_of_nonneg_left ha (sq_nonneg (H:ℝ)),
    mul_le_mul_of_nonneg_left hq (sq_nonneg (H:ℝ))]
open Mesh (dupl dupl_self dupl_off)
theorem meet_low {T : Finset ℕ} {L : ℝ} (ht : T ⊆ Icc 1 D) (hz : 0 < Z)
    (hT : ∀ q ∈ T, Z ≤ q) (hl : 1 ≤ L) (hH : 0<H) (hb : har (2*H^2) ≤ L) :
    (∑ q ∈ T, meet H q / q) ≤ H*har D + 32*(H:ℝ)^2*L^7/Z := by
  have he : (∑ q ∈ T, meet H q / q) = ∑ x ∈ range H, ∑ y ∈ range H, dupl T x y := by
    simp_rw [meet,sum_div]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    rw [sum_comm]
    rfl
  rw [he]
  apply le_trans (b := ∑ x ∈ range H, ∑ y ∈ range H,
    ((if x=y then har D else 0) + LogBound.tau ((8:ℤ)*y^4-8*x^4).natAbs/Z))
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
    apply add_le_add _ (div_le_div_of_nonneg_right (quartic_low hl hH hb) (by positivity))
    rw [sum_congr rfl (fun _ hx => if_pos hx),sum_const,card_range,nsmul_eq_mul]

end
end A262954.Window
