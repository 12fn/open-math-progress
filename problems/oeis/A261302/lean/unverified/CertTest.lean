import Mathlib
example : Nat.Prime 101 := by
  apply lucas_primality 101 (2 : ZMod 101)
  · reduce_mod_char
  · intro q hq hd
    have he : 101-1 = 2^2 * 5^2 := by norm_num
    rw [he] at hd
    rw [hq.dvd_mul] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq (by norm_num : Nat.Prime 2) hd
      subst q
      change (2 : ZMod 101)^50 ≠ 1
      reduce_mod_char
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq (by norm_num : Nat.Prime 5) hd
      subst q
      change (2 : ZMod 101)^20 ≠ 1
      reduce_mod_char
