import Interval
namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}

open Mesh (har har_eq)
theorem calm.first (hc : calm n Z X δ) (hu : D≤X) (hd : 0<d) :
    |∑ p ∈ recent Z D d,stepB n p * series (D/(d*p))| ≤ δ * har D := by
  have he : (∑ p ∈ recent Z D d,stepB n p * series (D/(d*p))) =
      ∑ i ∈ Icc 1 D,(∑ p ∈ (recent Z D d).filter (fun p => i*(d*p)≤D),
        stepB n p) * kernelL i := by
    simp_rw [sum_filter,sum_mul]
    rw [sum_comm (s:=Icc 1 D)]
    refine sum_congr rfl fun p hp => ?_
    rw [series_expand hd (mem_filter.mp hp).2.1,mul_sum]
    exact sum_congr rfl fun i _ => by split <;> simp
  rw [he,har_eq,mul_sum]
  apply (abs_sum_le_sum_abs ..).trans
  refine sum_le_sum fun i _ => ?_
  rw [abs_mul,kernelL,abs_div,abs_of_nonneg (show (0:ℝ) ≤ i by positivity)]
  exact mul_le_mul (hc.interval hu i d)
    (div_le_div_of_nonneg_right (Arc.char_abs i) (by positivity)) (by positivity) hc.nn

theorem repeated_zero (hp : p.Prime) (hq : ¬p∣8*n+1) (hk : 0<k) :
    stepB n (p^(k+1)) = 0 := by
  by_cases h₂ : p=2
  · subst p
    have hh := Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (by omega : k+1≠0))
    norm_num [stepB,Local.b,hh]
  rw [stepB,Local.b_vanish hp h₂ hq hk,Rat.cast_zero]

theorem repeated_le (hp : p.Prime) (hz : 0<Z) (hl : Z<p) (n D d : ℕ) :
    |partialAt n D d p - stepB n p * series (D/(d*p))| ≤ 48/Z := by
  rw [partialAt,sum_range_succ',Nat.zero_add,pow_one,add_sub_cancel_right]
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans (b:=∑ _k ∈ range 3, 8/(Z:ℝ)*2)
  · refine sum_le_sum fun i _ => ?_
    rw [abs_mul]
    exact mul_le_mul ((prime_small hp _ _).trans
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast hl.le)))
      (series_abs _) (abs_nonneg _) (by positivity)
  simp only [sum_const,card_range,nsmul_eq_mul]
  norm_num
  exact le_of_eq (by ring)

end
end A262954.Window
