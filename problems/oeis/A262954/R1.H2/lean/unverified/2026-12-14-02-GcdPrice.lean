import WeightedGcd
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
open scoped ComplexConjugate
open MainWeight (roughSet)
open Wide (rootAmp rootAvg odd_mem)
open Spectrum (Index freq)
open LowFreq (band band_size)

theorem tau_up (hb : 0<b) (ha : a∣b) : LogBound.tau a ≤ LogBound.tau b :=
  Nat.cast_le.mpr (card_le_card (Nat.divisors_subset_of_dvd hb.ne' ha))

theorem tau_min (hp : 0<p) : 1≤LogBound.tau p := by
  have := tau_up hp (one_dvd p)
  simpa [LogBound.tau] using this

theorem taxed_bound (hw : shallow n D) (hd : M∣8*n+1) (hs : Squarefree (q.gcd (8*n+1))) :
    taxedSum n D q M ≤ LogBound.tau (q.gcd M)^3 * rev M^14 := by
  induction M using Nat.recOnPrimeCoprime with
  | zero => simp at hd
  | prime_pow p k hp =>
    by_cases hc : q.Coprime (p^k)
    · rw [hc.gcd_eq_one,show LogBound.tau 1=1 by simp [LogBound.tau],one_pow,one_mul]
      exact (taxed_coprime hc _ _).trans (bad_bound hw hd)
    have hk : 0<k := Nat.pos_of_ne_zero (by rintro rfl;simp at hc)
    have hv : 1≤rev (p^k) := le_trans (le_add_of_nonneg_right (by positivity)) (rev_low hp hk)
    have hq : p∣q := by
      by_contra! hn
      exact hc ((hp.coprime_iff_not_dvd.mpr hn).symm.pow_right k)
    have ht := tau_up (Nat.gcd_pos_of_pos_right q (pow_pos hp.pos k))
      (Nat.dvd_gcd hq (dvd_pow_self p hk.ne'))
    rw [tau_prime hp] at ht
    apply (taxed_prime hw hp hd hs).trans
    exact le_trans (b:=(2:ℝ)^3*1^14) (by norm_num)
      (mul_le_mul (pow_le_pow_left₀ (by norm_num) ht _) (pow_le_pow_left₀ zero_le_one hv _)
        (by positivity) (by positivity))
  | coprime a b ha hb hc ih ij =>
    have hg := Nat.Coprime.of_dvd (Nat.gcd_dvd_right q a) (Nat.gcd_dvd_right q b) hc
    rw [hc.gcd_mul q,tau_coprime hg,rev_mul hc,mul_pow,mul_pow,mul_mul_mul_comm]
    apply le_trans _ (mul_le_mul (ih (dvd_trans (dvd_mul_right ..) hd))
      (ij (dvd_trans (dvd_mul_left ..) hd)) (taxedSum_nn ..)
      (mul_nonneg (pow_nonneg (tau_pos _) _) (pow_nonneg (rev_nn _) _)))
    unfold taxedSum
    rw [Local.divisor_product hc,sum_mul_sum]
    refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
    have h := (Nat.mem_divisors.mp hi).1
    have h' := (Nat.mem_divisors.mp hj).1
    exact taxed_mul (Nat.Coprime.of_dvd h h' hc)
      (Nat.pos_of_mem_divisors hi) (Nat.pos_of_mem_divisors hj) _ _ _

end
end A262954.Window
