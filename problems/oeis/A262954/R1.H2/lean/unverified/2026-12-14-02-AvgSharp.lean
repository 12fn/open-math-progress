import RootError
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

theorem tau_prod_avg (D k : ℕ) :
    ∑ n ∈ Icc 1 D, LogBound.tau n^(k+1) ≤
      ∑ d ∈ Icc 1 D, LogBound.tau d^k*(∑ e ∈ Icc 1 (D/d),LogBound.tau e^k) := by
  simp_rw [mul_sum]
  rw [← Arc.hyp_sum D (fun d e => LogBound.tau d^k*LogBound.tau e^k)]
  refine sum_le_sum fun n hn => ?_
  rw [pow_succ',show LogBound.tau n=(n.divisors.card:ℝ) from rfl,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun d hd => ?_
  rw [← mul_pow]
  apply pow_le_pow_left₀ (tau_pos _)
  have he := tau_prod d (n/d)
  rwa [Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1] at he

theorem tau_log_moment (k : ℕ) (D : ℕ) :
    ∑ n ∈ Icc 1 D, LogBound.tau n^k ≤ D * har D ^ (2^k-1:ℕ) := by
  induction k generalizing D with
  | zero => simp
  | succ k ih =>
    apply (tau_prod_avg D k).trans
    have h₁ : 0≤har D := by unfold har;positivity
    have he : 2^(k+1)-1=2^k+(2^k-1:ℕ) := by
      have : 0<2^k := by positivity
      rw [pow_succ];omega
    rw [he,pow_add,← mul_assoc,mul_right_comm]
    apply le_trans _ (mul_le_mul_of_nonneg_left (av_le D k) (by positivity))
    rw [av,mul_sum]
    refine sum_le_sum fun d hd => ?_
    have hh : (↑(D/d:ℕ):ℝ) ≤ D/(d:ℝ) := (le_div_iff₀ (by exact_mod_cast
      (show 0<d from (mem_Icc.mp hd).1) : (0:ℝ)<d)).mpr (by exact_mod_cast Nat.div_mul_le_self D d)
    have hv := (ih (D/d)).trans (mul_le_mul hh
      (pow_le_pow_left₀ (by unfold har; positivity) (har_mono (Nat.div_le_self D d)) _)
      (by unfold har;positivity) (by positivity))
    exact (mul_le_mul_of_nonneg_left hv (pow_nonneg (tau_pos d) _)).trans_eq (by ring)

theorem tau_zero_moment (hk : 0<k) (D : ℕ) :
    ∑ n ∈ Icc 0 D, LogBound.tau n^k ≤ D * har D ^ (2^k-1:ℕ) := by
  have he : Icc 0 D = insert 0 (Icc 1 D) := by ext; simp; omega
  rw [he,sum_insert (by simp),tau_zero,zero_pow hk.ne',zero_add]
  exact tau_log_moment k D

end
end A262954.Window
