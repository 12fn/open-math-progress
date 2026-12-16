import Convolve
import Prefix
namespace TernaryBound
open Finset

lemma record_ok {x : ℕ} (hx : x ≤ 1800) :
    100 * trinum 744 x * 8^1500 * 7^x ≤ 23 * 169^750 * 8^x := by
  have h := List.all_eq_true.mp valid_record x (List.mem_range.mpr (by omega))
  have he : record x = trinum 744 x := by
    rw [record, Nat.shiftRight_eq_div_pow, pow_mul, ← table_lane (by decide) x hx]
    rfl
  rw [check_record, decide_eq_true_eq, he] at h
  exact h

lemma as_rational {u x k : ℕ}
    (h : 100 * u * 8^(2*k) * 7^x ≤ 23 * 169^k * 8^x) :
    (u:ℚ) * (8/7 : ℚ)^(2*k) ≤ (23/100 : ℚ)*(169/49 : ℚ)^k * (8/7 : ℚ)^x := by
  have h' : (100:ℚ)*u*8^(2*k)*7^x ≤ 23*169^k*8^x := by exact_mod_cast h
  rw [div_pow, div_pow, div_pow, pow_mul 7 2 k, show (7:ℚ)^2 = 49 by norm_num]
  field_simp
  linarith only [h']

lemma trinum_rat {v c : ℕ} (hi : v+1500-c ≤ 1800) :
    (trinum 744 (v+1500-c) : ℚ) ≤
      23/100 * (169/49 : ℚ)^750 / (8/7 : ℚ)^c * (8/7 : ℚ)^v := by
  by_cases hc : v+1500 ≤ c
  · rw [Nat.sub_eq_zero_of_le hc, trinum_zero, Nat.cast_zero]
    positivity
  · have e := as_rational (k := 750) (record_ok hi)
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have h := mul_le_mul_of_nonneg_right e (by positivity : 0 ≤ (8/7:ℚ)^c)
    rw [mul_assoc _ ((8/7:ℚ)^(v+1500-c)), ← pow_add, Nat.sub_add_cancel (by omega),
        pow_add] at h
    change (trinum 744 (v+1500-c) : ℚ) * (8/7:ℚ)^1500 * (8/7:ℚ)^c ≤ _ at h
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (8/7:ℚ)^1500)
    rw [mul_assoc, mul_comm ((8/7:ℚ)^c), ← mul_assoc, mul_assoc _ ((8/7:ℚ)^v)]
    exact h

