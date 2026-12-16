import SharpStep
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
theorem sharp_power_le (hp : p.Prime) (hz : 0<Z) (hl : Z<p) (n D d : ℕ) :
    |sharpAt n D d p - stepB n p * (if d*p≤D then 1 else 0)| ≤ 48/Z := by
  rw [sharpAt,sum_range_succ',Nat.zero_add,pow_one,add_sub_cancel_right]
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans (b:=∑ _k ∈ range 3, 8/(Z:ℝ)*2)
  · refine sum_le_sum fun i _ => ?_
    rw [abs_mul]
    exact mul_le_mul ((prime_small hp _ _).trans
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast hl.le)))
      (by split <;> norm_num) (abs_nonneg _) (by positivity)
  simp only [sum_const,card_range,nsmul_eq_mul]
  norm_num
  exact le_of_eq (by ring)

theorem sharp_none (hp : p.Prime) (hq : ¬p∣8*n+1) (D d : ℕ) :
    sharpAt n D d p = stepB n p * (if d*p≤D then 1 else 0) := by
  rw [sharpAt,sum_range_succ',Nat.zero_add,pow_one]
  have hh : (∑ i ∈ range 3, stepB n (p ^ (i + 1 + 1)) * (if d*p^(i+1+1)≤D then 1 else 0)) = 0 :=
    sum_eq_zero fun i _ => by rw [repeated_zero hp hq (Nat.succ_pos _),zero_mul]
  rw [hh,zero_add]

theorem sharp_error (hz : 0<Z) (n D d : ℕ) :
    |(∑ p ∈ recent Z D d,sharpAt n D d p) -
      ∑ p ∈ recent Z D d,stepB n p * (if d*p≤D then 1 else 0)| ≤ (bits n+3:ℝ)*(48/Z) := by
  let f := fun p => sharpAt n D d p - stepB n p * (if d*p≤D then 1 else 0)
  let S := (recent Z D d).filter (fun p => p∣8*n+1)
  have hs : S ⊆ (8*n+1).primeFactors := by
    intro p hp
    obtain ⟨hp,hq⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨(mem_filter.mp hp).2.1,hq,by omega⟩
  have hc : (S.card:ℝ)≤bits n+3 := by
    have hb := Majority.precision n
    exact_mod_cast (card_le_card hs).trans (Typical.size_factors (by omega : n<2^(bits n)))
  have he : ∑ p ∈ recent Z D d,f p = ∑ p ∈ S,f p := by
    symm
    apply sum_subset (filter_subset _ _)
    intro p hp hh
    have hq : ¬p∣8*n+1 := fun h => hh (mem_filter.mpr ⟨hp,h⟩)
    exact sub_eq_zero.mpr (sharp_none (mem_filter.mp hp).2.1 hq _ _)
  rw [← sum_sub_distrib]
  change |∑ p ∈ recent Z D d,f p| ≤ _
  rw [he]
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans (b := ∑ _p ∈ S, (48:ℝ)/Z)
  · refine sum_le_sum fun p hp => ?_
    have hh := mem_filter.mp (mem_filter.mp hp).1
    exact sharp_power_le hh.2.1 hz (mem_Ioc.mp hh.1).1 _ _ _
  rw [sum_const,nsmul_eq_mul]
  gcongr

end
end A262954.Window
