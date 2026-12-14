import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A066023Investigation
lemma prime_2 : Nat.Prime 2 := by norm_num
lemma prime_3 : Nat.Prime 3 := by norm_num
lemma prime_7 : Nat.Prime 7 := by norm_num
lemma prime_5 : Nat.Prime 5 := by norm_num
lemma prime_181 : Nat.Prime 181 := by norm_num
lemma prime_2411 : Nat.Prime 2411 := by norm_num
lemma prime_43399 : Nat.Prime 43399 := by
  apply lucas_primality 43399 (13 : ZMod 43399)
  · reduce_mod_char
  · intro q hq hd
    have hf : 43399-1 = 2*3*3*2411 := by norm_num
    rw [hf] at hd
    simp only [hq.dvd_mul, or_assoc, Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_3, Nat.prime_dvd_prime_iff_eq hq prime_2411] at hd
    rcases hd with h | h | h | h <;> subst q <;> reduce_mod_char <;> decide +kernel

lemma prime_31420877 : Nat.Prime 31420877 := by
  apply lucas_primality 31420877 (2 : ZMod 31420877)
  · reduce_mod_char
  · intro q hq hd
    have hf : 31420877-1 = 2*2*181*43399 := by norm_num
    rw [hf] at hd
    simp only [hq.dvd_mul, or_assoc, Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_181, Nat.prime_dvd_prime_iff_eq hq prime_43399] at hd
    rcases hd with h | h | h | h <;> subst q <;> reduce_mod_char <;> decide +kernel

lemma prime_628417541 : Nat.Prime 628417541 := by
  apply lucas_primality 628417541 (2 : ZMod 628417541)
  · reduce_mod_char
  · intro q hq hd
    have hf : 628417541-1 = 2*2*5*31420877 := by norm_num
    rw [hf] at hd
    simp only [hq.dvd_mul, or_assoc, Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_5, Nat.prime_dvd_prime_iff_eq hq prime_31420877] at hd
    rcases hd with h | h | h | h <;> subst q <;> reduce_mod_char <;> decide +kernel

lemma prime_1266889762657 : Nat.Prime 1266889762657 := by
  apply lucas_primality 1266889762657 (5 : ZMod 1266889762657)
  · reduce_mod_char
  · intro q hq hd
    have hf : 1266889762657-1 = 2*2*2*2*2*3*3*7*628417541 := by norm_num
    rw [hf] at hd
    simp only [hq.dvd_mul, or_assoc, Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_3, Nat.prime_dvd_prime_iff_eq hq prime_7, Nat.prime_dvd_prime_iff_eq hq prime_628417541] at hd
    rcases hd with h | h | h | h | h | h | h | h | h <;> subst q <;> reduce_mod_char <;> decide +kernel

lemma prime_11 : Nat.Prime 11 := by norm_num
lemma prime_673 : Nat.Prime 673 := by norm_num
lemma prime_7753 : Nat.Prime 7753 := by norm_num
lemma prime_28927311337 : Nat.Prime 28927311337 := by
  apply lucas_primality 28927311337 (5 : ZMod 28927311337)
  · reduce_mod_char
  · intro q hq hd
    have hf : 28927311337-1 = 2*2*2*3*3*7*11*673*7753 := by norm_num
    rw [hf] at hd
    simp only [hq.dvd_mul, or_assoc, Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_3, Nat.prime_dvd_prime_iff_eq hq prime_7, Nat.prime_dvd_prime_iff_eq hq prime_11, Nat.prime_dvd_prime_iff_eq hq prime_673, Nat.prime_dvd_prime_iff_eq hq prime_7753] at hd
    rcases hd with h | h | h | h | h | h | h | h | h <;> subst q <;> reduce_mod_char <;> decide +kernel

lemma prime_193 : Nat.Prime 193 := by norm_num
lemma prime_233 : Nat.Prime 233 := by norm_num
lemma prime_10253 : Nat.Prime 10253 := by
  apply lucas_primality 10253 (2 : ZMod 10253)
  · reduce_mod_char
  · intro q hq hd
    have hf : 10253-1 = 2*2*11*233 := by norm_num
    rw [hf] at hd
    simp only [hq.dvd_mul, or_assoc, Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_11, Nat.prime_dvd_prime_iff_eq hq prime_233] at hd
    rcases hd with h | h | h | h <;> subst q <;> reduce_mod_char <;> decide +kernel

lemma prime_1994659633 : Nat.Prime 1994659633 := by
  apply lucas_primality 1994659633 (15 : ZMod 1994659633)
  · reduce_mod_char
  · intro q hq hd
    have hf : 1994659633-1 = 2*2*2*2*3*3*7*193*10253 := by norm_num
    rw [hf] at hd
    simp only [hq.dvd_mul, or_assoc, Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_3, Nat.prime_dvd_prime_iff_eq hq prime_7, Nat.prime_dvd_prime_iff_eq hq prime_193, Nat.prime_dvd_prime_iff_eq hq prime_10253] at hd
    rcases hd with h | h | h | h | h | h | h | h | h <;> subst q <;> reduce_mod_char <;> decide +kernel

lemma prime_13 : Nat.Prime 13 := by norm_num
lemma prime_9137 : Nat.Prime 9137 := by norm_num
lemma prime_164630467 : Nat.Prime 164630467 := by
  apply lucas_primality 164630467 (5 : ZMod 164630467)
  · reduce_mod_char
  · intro q hq hd
    have hf : 164630467-1 = 2*3*3*7*11*13*9137 := by norm_num
    rw [hf] at hd
    simp only [hq.dvd_mul, or_assoc, Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_3, Nat.prime_dvd_prime_iff_eq hq prime_7, Nat.prime_dvd_prime_iff_eq hq prime_11, Nat.prime_dvd_prime_iff_eq hq prime_13, Nat.prime_dvd_prime_iff_eq hq prime_9137] at hd
    rcases hd with h | h | h | h | h | h | h <;> subst q <;> reduce_mod_char <;> decide +kernel

end A066023Investigation
