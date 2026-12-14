import Growth
import Mathlib.Data.Nat.ModEq

namespace A211384Partial
open OMA.S_oeis_a211384

theorem term_dvd_succ_iff_quotient {m d : ℕ}
    (hd : d-1 ∣ m) (hu : a d = a (d-1)+1) :
    a d ∣ a m + 1 ↔ a m / a (d-1) ≡ 1 [MOD a d] := by
  let t := a m / a (d-1)
  have hmul : t*a (d-1) = a m := Nat.div_mul_cancel (term_dvd hd)
  have hz : a m + t ≡ 0 [MOD a d] := by
    have h : t * a d = a m + t := by rw [hu, Nat.mul_succ, hmul]
    rw [← h]
    exact (dvd_mul_left (a d) t).modEq_zero_nat
  constructor
  · intro h
    exact Nat.ModEq.add_left_cancel' (a m) (hz.trans h.modEq_zero_nat.symm)
  · intro h
    exact Nat.modEq_zero_iff_dvd.mp (((h.add_left (a m)).symm).trans hz)

theorem square_unit_iff_quotient {p : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) :
    a (p^2) = a (p^2-1)+1 ↔ a (p^2-1) / a (p-1) ≡ 1 [MOD a p] := by
  have hb : 3 ≤ p^(1+1) := by simpa only [Nat.pow_succ, pow_zero, one_mul] using (show 3 ≤ p*p by nlinarith)
  rw [unit_iff_prime_power (k := 1) hp hb, pow_one]
  apply term_dvd_succ_iff_quotient _ (prime_step hp h3)
  simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow p 1 2

end A211384Partial
