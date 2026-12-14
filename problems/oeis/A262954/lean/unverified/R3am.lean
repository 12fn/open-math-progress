import R3al
open OMA.S_oeis_a262954
namespace A262954

namespace Straight
open Finset SplitSieve ArithmeticFunction
noncomputable section
variable {S P d : Finset ℕ} {X Z p n : ℕ} {a : ℕ → ℝ} {t u v z U : ℝ}

theorem remove (hp : p ∈ P) (a : ℕ → ℝ) (f : Finset ℕ → ℝ) :
    ∑ d ∈ P.powerset, w a d * f d =
      ∑ d ∈ (P.erase p).powerset, w a d * (f d + a p * f (insert p d)) := by
  conv_lhs => rw [← insert_erase hp,sum_powerset_insert (notMem_erase p P),← sum_add_distrib]
  refine sum_congr rfl fun d hd => ?_
  have he : p ∉ d := fun h => (notMem_erase p _) (mem_powerset.mp hd h)
  rw [w,w,prod_insert he]
  ring

theorem recursion (P : Finset ℕ) (a : ℕ → ℝ) (t : ℝ) :
    t * part P a t - area P a t =
      ∑ p ∈ P, a p * Real.log p * part (P.erase p) a (t-Real.log p) := by
  let L (p : ℕ) (d : Finset ℕ) :=
    if p ∈ d then Real.log p * cut t (height d) else 0
  have he (d : Finset ℕ) (hd : d ∈ P.powerset) :
      t*(w a d * cut t (height d)) - w a d*ramp t d = ∑ p ∈ P, w a d * L p d := by
    unfold L
    rw [← mul_sum,← sum_filter,filter_mem_eq_inter,
      inter_eq_right.mpr (mem_powerset.mp hd),← sum_mul]
    change _ = w a d * (height d * cut t (height d))
    by_cases h : height d ≤ t
    · rw [cut,if_pos h,ramp,max_eq_left (by linarith)]; ring
    · rw [cut,if_neg h,ramp,max_eq_right (by linarith)]; ring
  rw [part,area,mul_sum,← sum_sub_distrib,sum_congr rfl he,sum_comm]
  refine sum_congr rfl fun p hp => ?_
  rw [remove hp a (L p),part,mul_sum]
  refine sum_congr rfl fun d hd => ?_
  have h : p ∉ d := fun h => (notMem_erase p _) (mem_powerset.mp hd h)
  simp only [L,h,if_false,mem_insert_self,if_true,height,sum_insert h,cut,le_sub_iff_add_le']
  ring

theorem part_error (hp : p ∈ P) (a : ℕ → ℝ) (v : ℝ) :
    |part P a v - part (P.erase p) a v| ≤ |a p| * V P a := by
  have hv : V (P.erase p) a ≤ V P a :=
    sum_le_sum_of_subset_of_nonneg (powerset_mono.mpr (erase_subset ..))
      fun _ _ _ => abs_nonneg _
  apply le_trans _ (mul_le_mul_of_nonneg_left hv (abs_nonneg _))
  rw [part,part,remove hp,← sum_sub_distrib,V,mul_sum]
  apply le_trans (abs_sum_le_sum_abs ..)
  refine sum_le_sum fun d hd => ?_
  rw [← mul_sub,add_sub_cancel_left,abs_mul,abs_mul]
  unfold cut
  split
  · simp [mul_comm]
  · simp; positivity


def redTerm (P : Finset ℕ) (a : ℕ → ℝ) (t : ℝ) :=
  ∑ p ∈ P with p%4=3, g p * Real.log p * part P a (t-Real.log p)

theorem worst (hz : 0 < Z) (hx : 0 < X) (ha : Valid Z X a)
    (hh : ∀ v, 0 ≤ v → v ≤ t - Real.log Z → 0 ≤ part (ps Z X) a v) :
    area (ps Z X) a t - redTerm (ps Z X) a t -
        16*(Real.log X+7)/Z*V (ps Z X) a ≤ t*part (ps Z X) a t := by
  let P := ps Z X
  have hl (p : ℕ) (hp : p ∈ P) :
      -(if p%4=3 then g p*Real.log p*part P a (t-Real.log p) else 0) -
        |a p|^2*Real.log p*V P a ≤
          a p*Real.log p*part (P.erase p) a (t-Real.log p) := by
    have ht := Real.log_le_log (by exact_mod_cast hz : (0:ℝ) < Z)
      (by exact_mod_cast (mem_ps.mp hp).1.le : (Z:ℝ) ≤ p)
    have hp' : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast ps_pos p hp)
    have he : 0 ≤ part P a (t-Real.log p) := by
      rcases le_or_gt 0 (t-Real.log p) with h|h
      · exact hh _ h (by linarith)
      · rw [part_neg ps_pos a h]
    have h₁ := mul_le_mul_of_nonneg_right (ha p hp).2 (mul_nonneg hp' he)
    have h₂ := mul_le_mul_of_nonneg_left (part_error hp a (t-Real.log p))
      (show 0 ≤ |a p| * Real.log p from mul_nonneg (abs_nonneg _) hp')
    have h₃ := le_abs_self (a p*Real.log p *
      (part P a (t-Real.log p) - part (P.erase p) a (t-Real.log p)))
    rw [abs_mul,abs_mul,abs_of_nonneg hp'] at h₃
    change -(if p%4=3 then g p else 0) * _ ≤ a p * (Real.log p * part P a (t-Real.log p)) at h₁
    split_ifs at h₁ ⊢ <;> linarith only [h₁,h₂,h₃]
  have he := sum_le_sum hl
  rw [sum_sub_distrib,sum_neg_distrib,← sum_filter,← sum_mul,← recursion] at he
  have hq := mul_le_mul_of_nonneg_right (log_second hz hx ha) (V_nn P a)
  unfold redTerm
  unfold P at he hq
  linarith only [he,hq]

end
end Straight

end A262954
