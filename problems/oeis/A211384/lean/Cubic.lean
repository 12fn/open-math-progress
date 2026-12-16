import Scale
import Mathlib.Data.Nat.Log

namespace A211384Partial
open OMA.S_oeis_a211384

theorem cube_at_scales (j : ℕ) : (1082^j)^3 ≤ a (1082^j) := by
  induction j with
  | zero => decide
  | succ j ih =>
    have h : 1082^3 * a (1082^j) ≤ a (1082*1082^j) := by
      cases j with
      | zero =>
        have hm := term_strict.monotone (by decide : 541 ≤ 1082)
        rw [value_at_541] at hm
        simpa only [pow_zero, mul_one, show a 1 = 1 by rfl] using
          (le_trans (by decide : 1082^3 ≤ 1871251201) hm)
      | succ j =>
        apply cubic_scale
        rw [Nat.pow_succ]
        have := Nat.pow_pos (by decide : 0 < 1082) (n := j)
        omega
    rw [pow_succ' (1082 : ℕ) j, mul_pow]
    exact le_trans (Nat.mul_le_mul_left _ ih) h

theorem cubic_lower (n : ℕ) : n^3 ≤ 1082^3 * a n := by
  by_cases h : n = 0
  · simp [h]
  let j := Nat.log 1082 n
  have lo : 1082^j ≤ n := Nat.pow_log_le_self _ h
  have hi : n < 1082^(j+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 1082) _
  calc
    n^3 ≤ (1082^(j+1))^3 := Nat.pow_le_pow_left hi.le _
    _ = 1082^3*(1082^j)^3 := by rw [pow_succ' (1082 : ℕ) j,mul_pow]
    _ ≤ 1082^3*a n := Nat.mul_le_mul_left _ ((cube_at_scales j).trans (term_strict.monotone lo))

theorem large_cofactor {n : ℕ} (hn : 1 < n) (hc : ¬n.Prime) :
    ∃ d ∈ n.properDivisors, n ≤ d^2 := by
  let d := n / n.minFac
  have hprime := Nat.minFac_prime (by omega : n ≠ 1)
  have hd := Nat.minFac_dvd n
  have hq : n.minFac ≤ d := Nat.minFac_le_div (by omega) hc
  refine ⟨d, Nat.mem_properDivisors.mpr ⟨Nat.div_dvd_of_dvd hd,
    Nat.div_lt_self (by omega) hprime.one_lt⟩, ?_⟩
  calc
    n = d*n.minFac := (Nat.div_mul_cancel hd).symm
    _ ≤ d*d := Nat.mul_le_mul_left _ hq
    _ = _ := (sq _).symm

end A211384Partial
