import Tblock
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


noncomputable def smallLimit (R p : ℕ) := ⌊Real.exp ((Real.log p+1)/2 - divWidth R)⌋₊

lemma spaced_limit {R p k d : ℕ} (hr : 1 ≤ R) (hp : 0 < p) (hpk : p < k)
    (hkp : k ≤ 2*p) (hs : Spaced R k) (hd : d ∣ k) (hd' : d ≤ (2*p).sqrt) :
    d ≤ smallLimit R p := by
  have hk0 : 0 < k := by omega
  have h0 := Nat.pos_of_dvd_of_pos hd (by omega : 0 < k)
  have h1 := Real.log_le_log (by positivity : (0:ℝ) < p) (Nat.cast_le.mpr hpk.le)
  have h2 := Real.log_le_log (by positivity : (0:ℝ) < k) (Nat.cast_le.mpr hkp)
  have h3 := Real.log_le_log (by positivity : (0:ℝ) < d^2)
    (by exact_mod_cast (Nat.le_sqrt'.mp hd') : (d:ℝ)^2 ≤ ↑(2*p))
  rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) (by positivity)] at h2 h3
  rw [Real.log_pow,Nat.cast_ofNat] at h3
  have h4 : (1:ℝ) ≤ R := by exact_mod_cast hr
  apply Nat.le_floor
  rw [← Real.log_le_iff_le_exp (by positivity)]
  rcases lt_abs.mp (hs d hd) with h|h <;>
    linarith [Real.log_two_lt_d9,width_ge R]
#print axioms spaced_limit
end OMA.A277312
