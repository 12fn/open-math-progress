import DeleteCap
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v w p q r d e D R H : ℕ} {S E W : Finset ℕ}

namespace Cycle
variable (h : Cycle b n)
include h

theorem delete_wait (hc : ¬(X n).Prime) (hr : 24*kept E b n ≤ B b) (hi : i ∈ events b n) :
    256 * gapTime b n i + (if 9 * B b < g i then 224 * B b else 0) +
      (if 257 * B b < g i then 31 * B b else 0) ≤
      256 * (if i ∈ E then B b else g i) := by
  by_cases he : i ∈ E
  · rw [if_pos he]
    exact h.dual_wait hc hi
  have hh : ¬ 9*B b < g i := fun hv => he (expensive_inside hr (by decide : 1 ≤ 9)
    (mem_filter.mpr ⟨hi,hv⟩))
  rw [if_neg he,if_neg hh,if_neg (by omega : ¬257*B b < g i)]
  have := (h.gap_control hi).1
  omega

theorem delete_clock (hc : ¬(X n).Prime) (hr : 24*kept E b n ≤ B b) :
    256*T b n + (224*highCount b n 9 + 31*highCount b n 257)*B b ≤
      (256+256*E.card)*B b+256*kept E b n := by
  have hh := sum_le_sum (s:=events b n) (fun i hi => h.delete_wait hc hr hi)
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,←sum_filter,←sum_filter,
    sum_const,smul_eq_mul,sum_const,smul_eq_mul,←mul_sum] at hh
  have he : (∑ i ∈ events b n, if i ∈ E then B b else g i) ≤ E.card*B b + kept E b n := by
    rw [←sum_inter_add_sum_sdiff (events b n) E,kept_complement]
    apply Nat.add_le_add
    · rw [sum_congr rfl (g:=fun _ => B b) (fun i hi => if_pos (mem_inter.mp hi).2),
        sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ (card_le_card inter_subset_right)
    exact le_of_eq (sum_congr rfl (fun i hi => if_neg (mem_sdiff.mp hi).2))
  have hv := h.final_post hc
  have ha := h.previous_value h.lt le_rfl
  rw [h.stop] at ha
  have ht := waits_full h.lt
  have hx : T b n ≤ (∑ i ∈ events b n, gapTime b n i) + B b := by unfold T;omega
  unfold highCount aboveSize
  linarith only [hh,hx,he]

end Cycle
end ZeroSpacing

