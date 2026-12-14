import R3ac
open OMA.S_oeis_a262954
namespace A262954

namespace SplitSieve
open Finset DivSum Sift
open ArithmeticFunction
noncomputable section
variable {p N H n : ℕ} {d e : Finset ℕ}
variable {m r : ℕ} {f : ℕ → ℝ} {T : ℝ} {S : Finset ℕ}

def OnRows (N H D : ℕ) (f : ℕ → ℝ) (T : ℝ) :=
  ∀ s ⊆ primes N, modulus s ≤ D → Rows H (modulus s) f T

theorem row_hit_dvd (hp : p ∣ m) (hr : r < m) (n : ℕ) (h : Rows H m f T) :
    |row H m r (fun i => I n p (point n i)* f i)| ≤ T/m := by
  have he : row H m r (fun i => I n p (point n i)* f i) = I n p (point n r)*row H m r f := by
    unfold row
    rw [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have ha : i ≡ r [MOD m] := by
      rw [Nat.ModEq,Nat.mod_eq_of_lt hr]
      exact (mem_filter.mp hi).2
    have hh : point n i%p = point n r%p := ((ha.of_dvd hp).mul_left 2).add_left _
    simp only [I,hh]
  rw [he,abs_mul]
  have hh : |I n p (point n r)| ≤ 1 := by unfold I; split <;> norm_num
  exact (mul_le_of_le_one_left (abs_nonneg _) hh).trans (h r hr)

theorem row_hit_bound (hh : OnRows N H (N^3) f T) (ht : 0 ≤ T)
    (hN : 0 < N) (hs : S ⊆ primes N) (h : modulus S ≤ N^2)
    (hr : r < modulus S) (n : ℕ) (hp : p ∈ primes N) :
    |row H (modulus S) r (fun i => I n p (point n i)*f i)| ≤
      ((if p ∈ S then 1 else 0) + g p) * (T/modulus S) := by
  by_cases ha : p ∈ S
  · rw [if_pos ha]
    have hl := h.trans (Nat.pow_le_pow_right hN (by decide : 2 ≤ 3))
    apply le_trans (row_hit_dvd (dvd_prod_of_mem (fun p => p) ha) hr n (hh S hs hl))
    exact le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (g_range hp).1.le)
  · rw [if_neg ha,zero_add]
    have hm : p.Coprime (modulus S) :=
      Nat.Coprime.prod_right fun q hq => (coprime_set hs hp ha q hq).symm
    apply row_hit hp hm hr
    have hi : modulus (insert p S) = p * modulus S := prod_insert ha
    rw [← hi]
    refine hh _ (insert_subset_iff.mpr ⟨hp,hs⟩) ?_
    rw [hi,pow_succ' N 2]
    exact Nat.mul_le_mul (mem_primes.mp hp).2.2 h

theorem card_small (hs : S ⊆ primes N) (h : modulus S ≤ N^2) :
    (S.card:ℝ) ≤ 4 * Real.log N := by
  have ht (p : ℕ) (hp : p ∈ S) : (0.5:ℝ) ≤ Real.log p := by
    have hm := Real.log_le_log (by norm_num : (0:ℝ) < 2)
      (by exact_mod_cast (mem_primes.mp (hs hp)).1.two_le : (2:ℝ) ≤ p)
    linarith [Real.log_two_gt_d9]
  have hh := sum_le_sum ht
  rw [sum_const,nsmul_eq_mul] at hh
  have hl := Real.log_le_log (by exact_mod_cast mod_pos hs : (0:ℝ)< modulus S)
    (by exact_mod_cast h : (modulus S:ℝ) ≤ ↑(N^2:ℕ))
  rw [← height_log hs,Nat.cast_pow,Real.log_pow,Nat.cast_ofNat] at hl
  unfold height at hl
  linarith


theorem mask_rows (hh : OnRows N H (N^3) f T) (ht : 0 ≤ T)
    (hN : 0 < N) (hz : 100000*D ≤ Real.log N) (n : ℕ) :
    OnRows N H (N^2) (fun i => mask n N i * f i) (6 * Real.log N * T) := by
  intro S hs h r hr
  have hm : row H (modulus S) r (fun i => mask n N i*f i) =
      row H (modulus S) r f -
        ∑ p ∈ primes N, row H (modulus S) r (fun i => I n p (point n i)*f i) := by
    simp only [row,mask,sub_mul,one_mul,sum_mul,sum_sub_distrib]
    rw [sum_comm (t:=primes N)]
  rw [hm]
  have hl := hh S hs (h.trans (Nat.pow_le_pow_right hN (by decide : 2 ≤ 3))) r hr
  apply le_trans (abs_sub ..)
  apply le_trans (add_le_add hl (le_trans (abs_sum_le_sum_abs ..)
    (sum_le_sum fun p hp => row_hit_bound hh ht hN hs h hr n hp)))
  rw [← sum_mul,sum_add_distrib,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hs,
    sum_const,nsmul_eq_mul,mul_one]
  have he : 1+((S.card:ℝ)+R N) ≤ 6*Real.log N := by
    linarith only [R_small hN hz,card_small hs h,log_huge hz]
  have hi := mul_le_mul_of_nonneg_right he (show 0 ≤ T/modulus S by positivity)
  unfold R at hi
  rw [add_mul,one_mul,← mul_div_assoc] at hi
  convert hi using 1 <;> ring

end
end SplitSieve

end A262954
