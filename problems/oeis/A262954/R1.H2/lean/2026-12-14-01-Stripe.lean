import Scan
namespace A262954.Pack
open Finset
variable {A L n K : ℕ} {f : ℕ → ℕ}

theorem and_quot (a b : ℕ) :
    (a &&& b) / 1099511627776 = (a / 1099511627776) &&& (b / 1099511627776) := by
  change (a &&& b) / 2^40 = (a / 2^40) &&& (b / 2^40)
  simp only [← Nat.shiftRight_eq_div_pow]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_shiftRight, Nat.testBit_and]

theorem stripe_step (L : ℕ) :
    stripe (L+1) = 1023 + 1099511627776 * stripe L := by
  rw [stripe,stripe,unit_eq (by decide),unit_eq (by decide),sum_range_succ']
  simp only [pow_succ',← mul_sum,pow_zero]
  ring

theorem stripe_join (A L : ℕ) :
    (A &&& stripe (L+1)) = A%1024 + 1099511627776 * ((A / 1099511627776) &&& stripe L) := by
  have h := Nat.mod_add_div (A &&& stripe (L+1)) 1099511627776
  rw [and_quot, stripe_step, Nat.add_mul_div_left _ _ (by decide)] at h
  have hr : (A &&& (1023 + 1099511627776 * stripe L)) % 1099511627776 = A % 1024 := by
    change (A &&& (1023 + 2^40 * stripe L)) % 2^40 = _
    rw [Nat.and_mod_two_pow,Nat.add_mul_mod_self_left]
    change (A % 2^40 &&& (2^10-1)) = A % 2^10
    rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mod_mod_of_dvd _ (by decide)]
  rw [hr,show 1023 / 1099511627776 = 0 by decide,zero_add] at h
  rw [stripe_step,h]

theorem slot_le (A L : ℕ) :
    slot (L+1) A ≤ A%1024 + slot L (A / 1099511627776) := by
  unfold slot
  rw [stripe_join]
  omega

end A262954.Pack
