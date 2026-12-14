import Continuation117
open OMA.S_oeis_a261302


namespace CertifiedExtension
open Investigation CertifiedPrefix CertifiedContinuation
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

theorem prime_9311 : Nat.Prime 9311 := by
  apply lucas_primality 9311 (7 : ZMod 9311)
  · change (7 : ZMod 9311)^9310 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 9311-1 = 2^1 * 5^1 * 7^2 * 19^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (7 : ZMod 9311)^4655 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (7 : ZMod 9311)^1862 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (7 : ZMod 9311)^1330 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_19 hd
      subst q
      change (7 : ZMod 9311)^490 ≠ 1
      reduce_mod_char; decide

theorem prime_11719 : Nat.Prime 11719 := by
  apply lucas_primality 11719 (6 : ZMod 11719)
  · change (6 : ZMod 11719)^11718 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 11719-1 = 2^1 * 3^3 * 7^1 * 31^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (6 : ZMod 11719)^5859 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (6 : ZMod 11719)^3906 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (6 : ZMod 11719)^1674 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_31 hd
      subst q
      change (6 : ZMod 11719)^378 ≠ 1
      reduce_mod_char; decide

theorem prime_12653 : Nat.Prime 12653 := by
  apply lucas_primality 12653 (2 : ZMod 12653)
  · change (2 : ZMod 12653)^12652 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 12653-1 = 2^2 * 3163^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 12653)^6326 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3163 hd
      subst q
      change (2 : ZMod 12653)^4 ≠ 1
      reduce_mod_char; decide

theorem prime_16361 : Nat.Prime 16361 := by
  apply lucas_primality 16361 (3 : ZMod 16361)
  · change (3 : ZMod 16361)^16360 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 16361-1 = 2^3 * 5^1 * 409^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 16361)^8180 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (3 : ZMod 16361)^3272 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_409 hd
      subst q
      change (3 : ZMod 16361)^40 ≠ 1
      reduce_mod_char; decide

theorem prime_16703 : Nat.Prime 16703 := by
  apply lucas_primality 16703 (5 : ZMod 16703)
  · change (5 : ZMod 16703)^16702 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 16703-1 = 2^1 * 7^1 * 1193^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 16703)^8351 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (5 : ZMod 16703)^2386 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1193 hd
      subst q
      change (5 : ZMod 16703)^14 ≠ 1
      reduce_mod_char; decide

theorem prime_17047 : Nat.Prime 17047 := by
  apply lucas_primality 17047 (3 : ZMod 17047)
  · change (3 : ZMod 17047)^17046 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 17047-1 = 2^1 * 3^2 * 947^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 17047)^8523 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (3 : ZMod 17047)^5682 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_947 hd
      subst q
      change (3 : ZMod 17047)^18 ≠ 1
      reduce_mod_char; decide

theorem prime_17189 : Nat.Prime 17189 := by
  apply lucas_primality 17189 (2 : ZMod 17189)
  · change (2 : ZMod 17189)^17188 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 17189-1 = 2^2 * 4297^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 17189)^8594 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_4297 hd
      subst q
      change (2 : ZMod 17189)^4 ≠ 1
      reduce_mod_char; decide

theorem prime_21169 : Nat.Prime 21169 := by
  apply lucas_primality 21169 (13 : ZMod 21169)
  · change (13 : ZMod 21169)^21168 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 21169-1 = 2^4 * 3^3 * 7^2 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (13 : ZMod 21169)^10584 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (13 : ZMod 21169)^7056 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (13 : ZMod 21169)^3024 ≠ 1
      reduce_mod_char; decide

theorem prime_26371 : Nat.Prime 26371 := by
  apply lucas_primality 26371 (3 : ZMod 26371)
  · change (3 : ZMod 26371)^26370 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 26371-1 = 2^1 * 3^2 * 5^1 * 293^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 26371)^13185 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (3 : ZMod 26371)^8790 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (3 : ZMod 26371)^5274 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_293 hd
      subst q
      change (3 : ZMod 26371)^90 ≠ 1
      reduce_mod_char; decide

theorem prime_29569 : Nat.Prime 29569 := by
  apply lucas_primality 29569 (17 : ZMod 29569)
  · change (17 : ZMod 29569)^29568 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 29569-1 = 2^7 * 3^1 * 7^1 * 11^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (17 : ZMod 29569)^14784 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (17 : ZMod 29569)^9856 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (17 : ZMod 29569)^4224 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_11 hd
      subst q
      change (17 : ZMod 29569)^2688 ≠ 1
      reduce_mod_char; decide

theorem prime_30119 : Nat.Prime 30119 := by
  apply lucas_primality 30119 (11 : ZMod 30119)
  · change (11 : ZMod 30119)^30118 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 30119-1 = 2^1 * 11^1 * 37^2 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (11 : ZMod 30119)^15059 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_11 hd
      subst q
      change (11 : ZMod 30119)^2738 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_37 hd
      subst q
      change (11 : ZMod 30119)^814 ≠ 1
      reduce_mod_char; decide

theorem prime_30649 : Nat.Prime 30649 := by
  apply lucas_primality 30649 (7 : ZMod 30649)
  · change (7 : ZMod 30649)^30648 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 30649-1 = 2^3 * 3^1 * 1277^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (7 : ZMod 30649)^15324 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (7 : ZMod 30649)^10216 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1277 hd
      subst q
      change (7 : ZMod 30649)^24 ≠ 1
      reduce_mod_char; decide

theorem prime_30983 : Nat.Prime 30983 := by
  apply lucas_primality 30983 (5 : ZMod 30983)
  · change (5 : ZMod 30983)^30982 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 30983-1 = 2^1 * 7^1 * 2213^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 30983)^15491 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (5 : ZMod 30983)^4426 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2213 hd
      subst q
      change (5 : ZMod 30983)^14 ≠ 1
      reduce_mod_char; decide

theorem prime_32957 : Nat.Prime 32957 := by
  apply lucas_primality 32957 (12 : ZMod 32957)
  · change (12 : ZMod 32957)^32956 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 32957-1 = 2^2 * 7^1 * 11^1 * 107^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (12 : ZMod 32957)^16478 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (12 : ZMod 32957)^4708 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_11 hd
      subst q
      change (12 : ZMod 32957)^2996 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_107 hd
      subst q
      change (12 : ZMod 32957)^308 ≠ 1
      reduce_mod_char; decide

theorem prime_36497 : Nat.Prime 36497 := by
  apply lucas_primality 36497 (3 : ZMod 36497)
  · change (3 : ZMod 36497)^36496 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 36497-1 = 2^4 * 2281^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 36497)^18248 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2281 hd
      subst q
      change (3 : ZMod 36497)^16 ≠ 1
      reduce_mod_char; decide

theorem prime_36571 : Nat.Prime 36571 := by
  apply lucas_primality 36571 (2 : ZMod 36571)
  · change (2 : ZMod 36571)^36570 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 36571-1 = 2^1 * 3^1 * 5^1 * 23^1 * 53^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 36571)^18285 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (2 : ZMod 36571)^12190 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (2 : ZMod 36571)^7314 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_23 hd
      subst q
      change (2 : ZMod 36571)^1590 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_53 hd
      subst q
      change (2 : ZMod 36571)^690 ≠ 1
      reduce_mod_char; decide

theorem prime_37993 : Nat.Prime 37993 := by
  apply lucas_primality 37993 (10 : ZMod 37993)
  · change (10 : ZMod 37993)^37992 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 37993-1 = 2^3 * 3^1 * 1583^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (10 : ZMod 37993)^18996 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (10 : ZMod 37993)^12664 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1583 hd
      subst q
      change (10 : ZMod 37993)^24 ≠ 1
      reduce_mod_char; decide

theorem prime_38971 : Nat.Prime 38971 := by
  apply lucas_primality 38971 (2 : ZMod 38971)
  · change (2 : ZMod 38971)^38970 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 38971-1 = 2^1 * 3^2 * 5^1 * 433^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 38971)^19485 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (2 : ZMod 38971)^12990 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (2 : ZMod 38971)^7794 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_433 hd
      subst q
      change (2 : ZMod 38971)^90 ≠ 1
      reduce_mod_char; decide

theorem prime_41801 : Nat.Prime 41801 := by
  apply lucas_primality 41801 (3 : ZMod 41801)
  · change (3 : ZMod 41801)^41800 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 41801-1 = 2^3 * 5^2 * 11^1 * 19^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 41801)^20900 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (3 : ZMod 41801)^8360 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_11 hd
      subst q
      change (3 : ZMod 41801)^3800 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_19 hd
      subst q
      change (3 : ZMod 41801)^2200 ≠ 1
      reduce_mod_char; decide

theorem prime_48281 : Nat.Prime 48281 := by
  apply lucas_primality 48281 (3 : ZMod 48281)
  · change (3 : ZMod 48281)^48280 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 48281-1 = 2^3 * 5^1 * 17^1 * 71^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 48281)^24140 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (3 : ZMod 48281)^9656 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_17 hd
      subst q
      change (3 : ZMod 48281)^2840 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_71 hd
      subst q
      change (3 : ZMod 48281)^680 ≠ 1
      reduce_mod_char; decide

theorem prime_49477 : Nat.Prime 49477 := by
  apply lucas_primality 49477 (11 : ZMod 49477)
  · change (11 : ZMod 49477)^49476 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 49477-1 = 2^2 * 3^1 * 7^1 * 19^1 * 31^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (11 : ZMod 49477)^24738 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (11 : ZMod 49477)^16492 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (11 : ZMod 49477)^7068 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_19 hd
      subst q
      change (11 : ZMod 49477)^2604 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_31 hd
      subst q
      change (11 : ZMod 49477)^1596 ≠ 1
      reduce_mod_char; decide

theorem prime_49877 : Nat.Prime 49877 := by
  apply lucas_primality 49877 (2 : ZMod 49877)
  · change (2 : ZMod 49877)^49876 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 49877-1 = 2^2 * 37^1 * 337^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 49877)^24938 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_37 hd
      subst q
      change (2 : ZMod 49877)^1348 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_337 hd
      subst q
      change (2 : ZMod 49877)^148 ≠ 1
      reduce_mod_char; decide

theorem prime_53093 : Nat.Prime 53093 := by
  apply lucas_primality 53093 (2 : ZMod 53093)
  · change (2 : ZMod 53093)^53092 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 53093-1 = 2^2 * 13^1 * 1021^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 53093)^26546 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_13 hd
      subst q
      change (2 : ZMod 53093)^4084 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1021 hd
      subst q
      change (2 : ZMod 53093)^52 ≠ 1
      reduce_mod_char; decide

theorem prime_56467 : Nat.Prime 56467 := by
  apply lucas_primality 56467 (2 : ZMod 56467)
  · change (2 : ZMod 56467)^56466 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 56467-1 = 2^1 * 3^2 * 3137^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 56467)^28233 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (2 : ZMod 56467)^18822 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3137 hd
      subst q
      change (2 : ZMod 56467)^18 ≠ 1
      reduce_mod_char; decide

theorem prime_59083 : Nat.Prime 59083 := by
  apply lucas_primality 59083 (2 : ZMod 59083)
  · change (2 : ZMod 59083)^59082 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 59083-1 = 2^1 * 3^1 * 43^1 * 229^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 59083)^29541 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (2 : ZMod 59083)^19694 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_43 hd
      subst q
      change (2 : ZMod 59083)^1374 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_229 hd
      subst q
      change (2 : ZMod 59083)^258 ≠ 1
      reduce_mod_char; decide

theorem prime_61121 : Nat.Prime 61121 := by
  apply lucas_primality 61121 (3 : ZMod 61121)
  · change (3 : ZMod 61121)^61120 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 61121-1 = 2^6 * 5^1 * 191^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 61121)^30560 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (3 : ZMod 61121)^12224 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_191 hd
      subst q
      change (3 : ZMod 61121)^320 ≠ 1
      reduce_mod_char; decide

theorem prime_61333 : Nat.Prime 61333 := by
  apply lucas_primality 61333 (2 : ZMod 61333)
  · change (2 : ZMod 61333)^61332 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 61333-1 = 2^2 * 3^1 * 19^1 * 269^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 61333)^30666 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (2 : ZMod 61333)^20444 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_19 hd
      subst q
      change (2 : ZMod 61333)^3228 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_269 hd
      subst q
      change (2 : ZMod 61333)^228 ≠ 1
      reduce_mod_char; decide

theorem prime_62299 : Nat.Prime 62299 := by
  apply lucas_primality 62299 (2 : ZMod 62299)
  · change (2 : ZMod 62299)^62298 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 62299-1 = 2^1 * 3^2 * 3461^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 62299)^31149 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (2 : ZMod 62299)^20766 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3461 hd
      subst q
      change (2 : ZMod 62299)^18 ≠ 1
      reduce_mod_char; decide

theorem prime_67699 : Nat.Prime 67699 := by
  apply lucas_primality 67699 (2 : ZMod 67699)
  · change (2 : ZMod 67699)^67698 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 67699-1 = 2^1 * 3^2 * 3761^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 67699)^33849 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (2 : ZMod 67699)^22566 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3761 hd
      subst q
      change (2 : ZMod 67699)^18 ≠ 1
      reduce_mod_char; decide

theorem prime_69761 : Nat.Prime 69761 := by
  apply lucas_primality 69761 (3 : ZMod 69761)
  · change (3 : ZMod 69761)^69760 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 69761-1 = 2^7 * 5^1 * 109^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 69761)^34880 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (3 : ZMod 69761)^13952 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_109 hd
      subst q
      change (3 : ZMod 69761)^640 ≠ 1
      reduce_mod_char; decide

theorem prime_71399 : Nat.Prime 71399 := by
  apply lucas_primality 71399 (11 : ZMod 71399)
  · change (11 : ZMod 71399)^71398 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 71399-1 = 2^1 * 29^1 * 1231^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (11 : ZMod 71399)^35699 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_29 hd
      subst q
      change (11 : ZMod 71399)^2462 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1231 hd
      subst q
      change (11 : ZMod 71399)^58 ≠ 1
      reduce_mod_char; decide

theorem prime_76259 : Nat.Prime 76259 := by
  apply lucas_primality 76259 (2 : ZMod 76259)
  · change (2 : ZMod 76259)^76258 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 76259-1 = 2^1 * 7^1 * 13^1 * 419^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 76259)^38129 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (2 : ZMod 76259)^10894 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_13 hd
      subst q
      change (2 : ZMod 76259)^5866 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_419 hd
      subst q
      change (2 : ZMod 76259)^182 ≠ 1
      reduce_mod_char; decide

theorem prime_76303 : Nat.Prime 76303 := by
  apply lucas_primality 76303 (3 : ZMod 76303)
  · change (3 : ZMod 76303)^76302 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 76303-1 = 2^1 * 3^5 * 157^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 76303)^38151 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (3 : ZMod 76303)^25434 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_157 hd
      subst q
      change (3 : ZMod 76303)^486 ≠ 1
      reduce_mod_char; decide

theorem prime_77153 : Nat.Prime 77153 := by
  apply lucas_primality 77153 (3 : ZMod 77153)
  · change (3 : ZMod 77153)^77152 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 77153-1 = 2^5 * 2411^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 77153)^38576 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2411 hd
      subst q
      change (3 : ZMod 77153)^32 ≠ 1
      reduce_mod_char; decide

theorem prime_77711 : Nat.Prime 77711 := by
  apply lucas_primality 77711 (14 : ZMod 77711)
  · change (14 : ZMod 77711)^77710 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 77711-1 = 2^1 * 5^1 * 19^1 * 409^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (14 : ZMod 77711)^38855 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (14 : ZMod 77711)^15542 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_19 hd
      subst q
      change (14 : ZMod 77711)^4090 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_409 hd
      subst q
      change (14 : ZMod 77711)^190 ≠ 1
      reduce_mod_char; decide

theorem prime_80347 : Nat.Prime 80347 := by
  apply lucas_primality 80347 (2 : ZMod 80347)
  · change (2 : ZMod 80347)^80346 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 80347-1 = 2^1 * 3^1 * 7^1 * 1913^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 80347)^40173 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (2 : ZMod 80347)^26782 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (2 : ZMod 80347)^11478 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1913 hd
      subst q
      change (2 : ZMod 80347)^42 ≠ 1
      reduce_mod_char; decide

theorem prime_84533 : Nat.Prime 84533 := by
  apply lucas_primality 84533 (2 : ZMod 84533)
  · change (2 : ZMod 84533)^84532 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 84533-1 = 2^2 * 7^1 * 3019^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 84533)^42266 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (2 : ZMod 84533)^12076 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3019 hd
      subst q
      change (2 : ZMod 84533)^28 ≠ 1
      reduce_mod_char; decide

theorem prime_84761 : Nat.Prime 84761 := by
  apply lucas_primality 84761 (7 : ZMod 84761)
  · change (7 : ZMod 84761)^84760 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 84761-1 = 2^3 * 5^1 * 13^1 * 163^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (7 : ZMod 84761)^42380 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (7 : ZMod 84761)^16952 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_13 hd
      subst q
      change (7 : ZMod 84761)^6520 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_163 hd
      subst q
      change (7 : ZMod 84761)^520 ≠ 1
      reduce_mod_char; decide

theorem prime_87721 : Nat.Prime 87721 := by
  apply lucas_primality 87721 (11 : ZMod 87721)
  · change (11 : ZMod 87721)^87720 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 87721-1 = 2^3 * 3^1 * 5^1 * 17^1 * 43^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (11 : ZMod 87721)^43860 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (11 : ZMod 87721)^29240 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (11 : ZMod 87721)^17544 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_17 hd
      subst q
      change (11 : ZMod 87721)^5160 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_43 hd
      subst q
      change (11 : ZMod 87721)^2040 ≠ 1
      reduce_mod_char; decide

theorem prime_90281 : Nat.Prime 90281 := by
  apply lucas_primality 90281 (3 : ZMod 90281)
  · change (3 : ZMod 90281)^90280 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 90281-1 = 2^3 * 5^1 * 37^1 * 61^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 90281)^45140 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (3 : ZMod 90281)^18056 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_37 hd
      subst q
      change (3 : ZMod 90281)^2440 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_61 hd
      subst q
      change (3 : ZMod 90281)^1480 ≠ 1
      reduce_mod_char; decide

theorem prime_95467 : Nat.Prime 95467 := by
  apply lucas_primality 95467 (5 : ZMod 95467)
  · change (5 : ZMod 95467)^95466 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 95467-1 = 2^1 * 3^1 * 7^1 * 2273^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 95467)^47733 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (5 : ZMod 95467)^31822 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (5 : ZMod 95467)^13638 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2273 hd
      subst q
      change (5 : ZMod 95467)^42 ≠ 1
      reduce_mod_char; decide

theorem prime_96763 : Nat.Prime 96763 := by
  apply lucas_primality 96763 (5 : ZMod 96763)
  · change (5 : ZMod 96763)^96762 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 96763-1 = 2^1 * 3^1 * 16127^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 96763)^48381 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (5 : ZMod 96763)^32254 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_16127 hd
      subst q
      change (5 : ZMod 96763)^6 ≠ 1
      reduce_mod_char; decide

theorem prime_96769 : Nat.Prime 96769 := by
  apply lucas_primality 96769 (22 : ZMod 96769)
  · change (22 : ZMod 96769)^96768 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 96769-1 = 2^9 * 3^3 * 7^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (22 : ZMod 96769)^48384 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (22 : ZMod 96769)^32256 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (22 : ZMod 96769)^13824 ≠ 1
      reduce_mod_char; decide

theorem prime_97367 : Nat.Prime 97367 := by
  apply lucas_primality 97367 (5 : ZMod 97367)
  · change (5 : ZMod 97367)^97366 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 97367-1 = 2^1 * 89^1 * 547^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 97367)^48683 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_89 hd
      subst q
      change (5 : ZMod 97367)^1094 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_547 hd
      subst q
      change (5 : ZMod 97367)^178 ≠ 1
      reduce_mod_char; decide

theorem prime_113957 : Nat.Prime 113957 := by
  apply lucas_primality 113957 (2 : ZMod 113957)
  · change (2 : ZMod 113957)^113956 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 113957-1 = 2^2 * 31^1 * 919^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 113957)^56978 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_31 hd
      subst q
      change (2 : ZMod 113957)^3676 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_919 hd
      subst q
      change (2 : ZMod 113957)^124 ≠ 1
      reduce_mod_char; decide

theorem prime_117223 : Nat.Prime 117223 := by
  apply lucas_primality 117223 (3 : ZMod 117223)
  · change (3 : ZMod 117223)^117222 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 117223-1 = 2^1 * 3^1 * 7^1 * 2791^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 117223)^58611 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (3 : ZMod 117223)^39074 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (3 : ZMod 117223)^16746 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2791 hd
      subst q
      change (3 : ZMod 117223)^42 ≠ 1
      reduce_mod_char; decide

theorem prime_136603 : Nat.Prime 136603 := by
  apply lucas_primality 136603 (2 : ZMod 136603)
  · change (2 : ZMod 136603)^136602 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 136603-1 = 2^1 * 3^2 * 7589^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 136603)^68301 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (2 : ZMod 136603)^45534 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7589 hd
      subst q
      change (2 : ZMod 136603)^18 ≠ 1
      reduce_mod_char; decide

theorem prime_142799 : Nat.Prime 142799 := by
  apply lucas_primality 142799 (13 : ZMod 142799)
  · change (13 : ZMod 142799)^142798 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 142799-1 = 2^1 * 71399^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (13 : ZMod 142799)^71399 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_71399 hd
      subst q
      change (13 : ZMod 142799)^2 ≠ 1
      reduce_mod_char; decide

theorem prime_143263 : Nat.Prime 143263 := by
  apply lucas_primality 143263 (29 : ZMod 143263)
  · change (29 : ZMod 143263)^143262 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 143263-1 = 2^1 * 3^3 * 7^1 * 379^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (29 : ZMod 143263)^71631 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (29 : ZMod 143263)^47754 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (29 : ZMod 143263)^20466 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_379 hd
      subst q
      change (29 : ZMod 143263)^378 ≠ 1
      reduce_mod_char; decide

theorem prime_146719 : Nat.Prime 146719 := by
  apply lucas_primality 146719 (6 : ZMod 146719)
  · change (6 : ZMod 146719)^146718 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 146719-1 = 2^1 * 3^3 * 11^1 * 13^1 * 19^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (6 : ZMod 146719)^73359 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (6 : ZMod 146719)^48906 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_11 hd
      subst q
      change (6 : ZMod 146719)^13338 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_13 hd
      subst q
      change (6 : ZMod 146719)^11286 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_19 hd
      subst q
      change (6 : ZMod 146719)^7722 ≠ 1
      reduce_mod_char; decide

theorem prime_147673 : Nat.Prime 147673 := by
  apply lucas_primality 147673 (5 : ZMod 147673)
  · change (5 : ZMod 147673)^147672 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 147673-1 = 2^3 * 3^2 * 7^1 * 293^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 147673)^73836 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (5 : ZMod 147673)^49224 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (5 : ZMod 147673)^21096 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_293 hd
      subst q
      change (5 : ZMod 147673)^504 ≠ 1
      reduce_mod_char; decide

theorem prime_155423 : Nat.Prime 155423 := by
  apply lucas_primality 155423 (5 : ZMod 155423)
  · change (5 : ZMod 155423)^155422 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 155423-1 = 2^1 * 77711^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 155423)^77711 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_77711 hd
      subst q
      change (5 : ZMod 155423)^2 ≠ 1
      reduce_mod_char; decide

theorem prime_159073 : Nat.Prime 159073 := by
  apply lucas_primality 159073 (7 : ZMod 159073)
  · change (7 : ZMod 159073)^159072 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 159073-1 = 2^5 * 3^1 * 1657^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (7 : ZMod 159073)^79536 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (7 : ZMod 159073)^53024 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1657 hd
      subst q
      change (7 : ZMod 159073)^96 ≠ 1
      reduce_mod_char; decide

theorem prime_169523 : Nat.Prime 169523 := by
  apply lucas_primality 169523 (2 : ZMod 169523)
  · change (2 : ZMod 169523)^169522 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 169523-1 = 2^1 * 84761^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 169523)^84761 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_84761 hd
      subst q
      change (2 : ZMod 169523)^2 ≠ 1
      reduce_mod_char; decide

theorem prime_177091 : Nat.Prime 177091 := by
  apply lucas_primality 177091 (2 : ZMod 177091)
  · change (2 : ZMod 177091)^177090 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 177091-1 = 2^1 * 3^1 * 5^1 * 5903^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 177091)^88545 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (2 : ZMod 177091)^59030 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (2 : ZMod 177091)^35418 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5903 hd
      subst q
      change (2 : ZMod 177091)^30 ≠ 1
      reduce_mod_char; decide

theorem prime_179479 : Nat.Prime 179479 := by
  apply lucas_primality 179479 (3 : ZMod 179479)
  · change (3 : ZMod 179479)^179478 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 179479-1 = 2^1 * 3^2 * 13^2 * 59^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 179479)^89739 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (3 : ZMod 179479)^59826 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_13 hd
      subst q
      change (3 : ZMod 179479)^13806 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_59 hd
      subst q
      change (3 : ZMod 179479)^3042 ≠ 1
      reduce_mod_char; decide

theorem prime_183151 : Nat.Prime 183151 := by
  apply lucas_primality 183151 (3 : ZMod 183151)
  · change (3 : ZMod 183151)^183150 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 183151-1 = 2^1 * 3^2 * 5^2 * 11^1 * 37^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 183151)^91575 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (3 : ZMod 183151)^61050 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (3 : ZMod 183151)^36630 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_11 hd
      subst q
      change (3 : ZMod 183151)^16650 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_37 hd
      subst q
      change (3 : ZMod 183151)^4950 ≠ 1
      reduce_mod_char; decide

theorem prime_190793 : Nat.Prime 190793 := by
  apply lucas_primality 190793 (3 : ZMod 190793)
  · change (3 : ZMod 190793)^190792 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 190793-1 = 2^3 * 7^1 * 3407^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 190793)^95396 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (3 : ZMod 190793)^27256 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3407 hd
      subst q
      change (3 : ZMod 190793)^56 ≠ 1
      reduce_mod_char; decide

theorem prime_200437 : Nat.Prime 200437 := by
  apply lucas_primality 200437 (2 : ZMod 200437)
  · change (2 : ZMod 200437)^200436 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 200437-1 = 2^2 * 3^1 * 16703^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 200437)^100218 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (2 : ZMod 200437)^66812 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_16703 hd
      subst q
      change (2 : ZMod 200437)^12 ≠ 1
      reduce_mod_char; decide

theorem prime_202577 : Nat.Prime 202577 := by
  apply lucas_primality 202577 (3 : ZMod 202577)
  · change (3 : ZMod 202577)^202576 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 202577-1 = 2^4 * 11^1 * 1151^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 202577)^101288 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_11 hd
      subst q
      change (3 : ZMod 202577)^18416 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1151 hd
      subst q
      change (3 : ZMod 202577)^176 ≠ 1
      reduce_mod_char; decide

theorem prime_208511 : Nat.Prime 208511 := by
  apply lucas_primality 208511 (7 : ZMod 208511)
  · change (7 : ZMod 208511)^208510 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 208511-1 = 2^1 * 5^1 * 29^1 * 719^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (7 : ZMod 208511)^104255 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (7 : ZMod 208511)^41702 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_29 hd
      subst q
      change (7 : ZMod 208511)^7190 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_719 hd
      subst q
      change (7 : ZMod 208511)^290 ≠ 1
      reduce_mod_char; decide

theorem prime_219953 : Nat.Prime 219953 := by
  apply lucas_primality 219953 (3 : ZMod 219953)
  · change (3 : ZMod 219953)^219952 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 219953-1 = 2^4 * 59^1 * 233^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 219953)^109976 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_59 hd
      subst q
      change (3 : ZMod 219953)^3728 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_233 hd
      subst q
      change (3 : ZMod 219953)^944 ≠ 1
      reduce_mod_char; decide

theorem prime_251231 : Nat.Prime 251231 := by
  apply lucas_primality 251231 (13 : ZMod 251231)
  · change (13 : ZMod 251231)^251230 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 251231-1 = 2^1 * 5^1 * 7^1 * 37^1 * 97^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (13 : ZMod 251231)^125615 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (13 : ZMod 251231)^50246 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (13 : ZMod 251231)^35890 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_37 hd
      subst q
      change (13 : ZMod 251231)^6790 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_97 hd
      subst q
      change (13 : ZMod 251231)^2590 ≠ 1
      reduce_mod_char; decide

theorem prime_255641 : Nat.Prime 255641 := by
  apply lucas_primality 255641 (6 : ZMod 255641)
  · change (6 : ZMod 255641)^255640 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 255641-1 = 2^3 * 5^1 * 7^1 * 11^1 * 83^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (6 : ZMod 255641)^127820 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (6 : ZMod 255641)^51128 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (6 : ZMod 255641)^36520 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_11 hd
      subst q
      change (6 : ZMod 255641)^23240 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_83 hd
      subst q
      change (6 : ZMod 255641)^3080 ≠ 1
      reduce_mod_char; decide

theorem prime_263723 : Nat.Prime 263723 := by
  apply lucas_primality 263723 (2 : ZMod 263723)
  · change (2 : ZMod 263723)^263722 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 263723-1 = 2^1 * 131861^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 263723)^131861 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_131861 hd
      subst q
      change (2 : ZMod 263723)^2 ≠ 1
      reduce_mod_char; decide

theorem prime_264349 : Nat.Prime 264349 := by
  apply lucas_primality 264349 (6 : ZMod 264349)
  · change (6 : ZMod 264349)^264348 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 264349-1 = 2^2 * 3^2 * 7^1 * 1049^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (6 : ZMod 264349)^132174 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (6 : ZMod 264349)^88116 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (6 : ZMod 264349)^37764 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1049 hd
      subst q
      change (6 : ZMod 264349)^252 ≠ 1
      reduce_mod_char; decide

theorem prime_264697 : Nat.Prime 264697 := by
  apply lucas_primality 264697 (7 : ZMod 264697)
  · change (7 : ZMod 264697)^264696 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 264697-1 = 2^3 * 3^1 * 41^1 * 269^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (7 : ZMod 264697)^132348 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (7 : ZMod 264697)^88232 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_41 hd
      subst q
      change (7 : ZMod 264697)^6456 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_269 hd
      subst q
      change (7 : ZMod 264697)^984 ≠ 1
      reduce_mod_char; decide

theorem prime_267863 : Nat.Prime 267863 := by
  apply lucas_primality 267863 (5 : ZMod 267863)
  · change (5 : ZMod 267863)^267862 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 267863-1 = 2^1 * 7^1 * 19^2 * 53^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 267863)^133931 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (5 : ZMod 267863)^38266 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_19 hd
      subst q
      change (5 : ZMod 267863)^14098 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_53 hd
      subst q
      change (5 : ZMod 267863)^5054 ≠ 1
      reduce_mod_char; decide

theorem prime_279211 : Nat.Prime 279211 := by
  apply lucas_primality 279211 (7 : ZMod 279211)
  · change (7 : ZMod 279211)^279210 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 279211-1 = 2^1 * 3^1 * 5^1 * 41^1 * 227^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (7 : ZMod 279211)^139605 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (7 : ZMod 279211)^93070 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (7 : ZMod 279211)^55842 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_41 hd
      subst q
      change (7 : ZMod 279211)^6810 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_227 hd
      subst q
      change (7 : ZMod 279211)^1230 ≠ 1
      reduce_mod_char; decide

theorem prime_281651 : Nat.Prime 281651 := by
  apply lucas_primality 281651 (6 : ZMod 281651)
  · change (6 : ZMod 281651)^281650 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 281651-1 = 2^1 * 5^2 * 43^1 * 131^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (6 : ZMod 281651)^140825 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (6 : ZMod 281651)^56330 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_43 hd
      subst q
      change (6 : ZMod 281651)^6550 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_131 hd
      subst q
      change (6 : ZMod 281651)^2150 ≠ 1
      reduce_mod_char; decide

theorem prime_285599 : Nat.Prime 285599 := by
  apply lucas_primality 285599 (13 : ZMod 285599)
  · change (13 : ZMod 285599)^285598 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 285599-1 = 2^1 * 142799^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (13 : ZMod 285599)^142799 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_142799 hd
      subst q
      change (13 : ZMod 285599)^2 ≠ 1
      reduce_mod_char; decide

theorem prime_310577 : Nat.Prime 310577 := by
  apply lucas_primality 310577 (3 : ZMod 310577)
  · change (3 : ZMod 310577)^310576 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 310577-1 = 2^4 * 7^1 * 47^1 * 59^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 310577)^155288 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (3 : ZMod 310577)^44368 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_47 hd
      subst q
      change (3 : ZMod 310577)^6608 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_59 hd
      subst q
      change (3 : ZMod 310577)^5264 ≠ 1
      reduce_mod_char; decide

theorem prime_311737 : Nat.Prime 311737 := by
  apply lucas_primality 311737 (5 : ZMod 311737)
  · change (5 : ZMod 311737)^311736 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 311737-1 = 2^3 * 3^1 * 31^1 * 419^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 311737)^155868 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (5 : ZMod 311737)^103912 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_31 hd
      subst q
      change (5 : ZMod 311737)^10056 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_419 hd
      subst q
      change (5 : ZMod 311737)^744 ≠ 1
      reduce_mod_char; decide

theorem prime_325751 : Nat.Prime 325751 := by
  apply lucas_primality 325751 (17 : ZMod 325751)
  · change (17 : ZMod 325751)^325750 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 325751-1 = 2^1 * 5^3 * 1303^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (17 : ZMod 325751)^162875 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (17 : ZMod 325751)^65150 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1303 hd
      subst q
      change (17 : ZMod 325751)^250 ≠ 1
      reduce_mod_char; decide

theorem prime_352267 : Nat.Prime 352267 := by
  apply lucas_primality 352267 (11 : ZMod 352267)
  · change (11 : ZMod 352267)^352266 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 352267-1 = 2^1 * 3^1 * 58711^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (11 : ZMod 352267)^176133 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (11 : ZMod 352267)^117422 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_58711 hd
      subst q
      change (11 : ZMod 352267)^6 ≠ 1
      reduce_mod_char; decide

theorem prime_362347 : Nat.Prime 362347 := by
  apply lucas_primality 362347 (3 : ZMod 362347)
  · change (3 : ZMod 362347)^362346 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 362347-1 = 2^1 * 3^1 * 131^1 * 461^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 362347)^181173 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (3 : ZMod 362347)^120782 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_131 hd
      subst q
      change (3 : ZMod 362347)^2766 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_461 hd
      subst q
      change (3 : ZMod 362347)^786 ≠ 1
      reduce_mod_char; decide

theorem prime_364411 : Nat.Prime 364411 := by
  apply lucas_primality 364411 (3 : ZMod 364411)
  · change (3 : ZMod 364411)^364410 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 364411-1 = 2^1 * 3^2 * 5^1 * 4049^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 364411)^182205 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (3 : ZMod 364411)^121470 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (3 : ZMod 364411)^72882 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_4049 hd
      subst q
      change (3 : ZMod 364411)^90 ≠ 1
      reduce_mod_char; decide

theorem prime_364657 : Nat.Prime 364657 := by
  apply lucas_primality 364657 (5 : ZMod 364657)
  · change (5 : ZMod 364657)^364656 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 364657-1 = 2^4 * 3^1 * 71^1 * 107^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 364657)^182328 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (5 : ZMod 364657)^121552 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_71 hd
      subst q
      change (5 : ZMod 364657)^5136 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_107 hd
      subst q
      change (5 : ZMod 364657)^3408 ≠ 1
      reduce_mod_char; decide

theorem prime_367789 : Nat.Prime 367789 := by
  apply lucas_primality 367789 (2 : ZMod 367789)
  · change (2 : ZMod 367789)^367788 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 367789-1 = 2^2 * 3^1 * 30649^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 367789)^183894 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (2 : ZMod 367789)^122596 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_30649 hd
      subst q
      change (2 : ZMod 367789)^12 ≠ 1
      reduce_mod_char; decide

theorem prime_375083 : Nat.Prime 375083 := by
  apply lucas_primality 375083 (2 : ZMod 375083)
  · change (2 : ZMod 375083)^375082 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 375083-1 = 2^1 * 167^1 * 1123^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 375083)^187541 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_167 hd
      subst q
      change (2 : ZMod 375083)^2246 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1123 hd
      subst q
      change (2 : ZMod 375083)^334 ≠ 1
      reduce_mod_char; decide

theorem prime_392437 : Nat.Prime 392437 := by
  apply lucas_primality 392437 (2 : ZMod 392437)
  · change (2 : ZMod 392437)^392436 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 392437-1 = 2^2 * 3^2 * 11^1 * 991^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 392437)^196218 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (2 : ZMod 392437)^130812 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_11 hd
      subst q
      change (2 : ZMod 392437)^35676 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_991 hd
      subst q
      change (2 : ZMod 392437)^396 ≠ 1
      reduce_mod_char; decide

theorem prime_478421 : Nat.Prime 478421 := by
  apply lucas_primality 478421 (2 : ZMod 478421)
  · change (2 : ZMod 478421)^478420 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 478421-1 = 2^2 * 5^1 * 19^1 * 1259^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 478421)^239210 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (2 : ZMod 478421)^95684 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_19 hd
      subst q
      change (2 : ZMod 478421)^25180 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1259 hd
      subst q
      change (2 : ZMod 478421)^380 ≠ 1
      reduce_mod_char; decide

theorem prime_507317 : Nat.Prime 507317 := by
  apply lucas_primality 507317 (2 : ZMod 507317)
  · change (2 : ZMod 507317)^507316 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 507317-1 = 2^2 * 53^1 * 2393^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 507317)^253658 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_53 hd
      subst q
      change (2 : ZMod 507317)^9572 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2393 hd
      subst q
      change (2 : ZMod 507317)^212 ≠ 1
      reduce_mod_char; decide

theorem prime_511327 : Nat.Prime 511327 := by
  apply lucas_primality 511327 (3 : ZMod 511327)
  · change (3 : ZMod 511327)^511326 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 511327-1 = 2^1 * 3^3 * 17^1 * 557^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 511327)^255663 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (3 : ZMod 511327)^170442 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_17 hd
      subst q
      change (3 : ZMod 511327)^30078 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_557 hd
      subst q
      change (3 : ZMod 511327)^918 ≠ 1
      reduce_mod_char; decide

theorem prime_518893 : Nat.Prime 518893 := by
  apply lucas_primality 518893 (2 : ZMod 518893)
  · change (2 : ZMod 518893)^518892 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 518893-1 = 2^2 * 3^1 * 11^1 * 3931^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 518893)^259446 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (2 : ZMod 518893)^172964 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_11 hd
      subst q
      change (2 : ZMod 518893)^47172 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3931 hd
      subst q
      change (2 : ZMod 518893)^132 ≠ 1
      reduce_mod_char; decide

theorem prime_521243 : Nat.Prime 521243 := by
  apply lucas_primality 521243 (2 : ZMod 521243)
  · change (2 : ZMod 521243)^521242 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 521243-1 = 2^1 * 79^1 * 3299^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 521243)^260621 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_79 hd
      subst q
      change (2 : ZMod 521243)^6598 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3299 hd
      subst q
      change (2 : ZMod 521243)^158 ≠ 1
      reduce_mod_char; decide

theorem prime_523553 : Nat.Prime 523553 := by
  apply lucas_primality 523553 (3 : ZMod 523553)
  · change (3 : ZMod 523553)^523552 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 523553-1 = 2^5 * 16361^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 523553)^261776 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_16361 hd
      subst q
      change (3 : ZMod 523553)^32 ≠ 1
      reduce_mod_char; decide

theorem prime_527447 : Nat.Prime 527447 := by
  apply lucas_primality 527447 (5 : ZMod 527447)
  · change (5 : ZMod 527447)^527446 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 527447-1 = 2^1 * 263723^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 527447)^263723 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_263723 hd
      subst q
      change (5 : ZMod 527447)^2 ≠ 1
      reduce_mod_char; decide

theorem prime_560977 : Nat.Prime 560977 := by
  apply lucas_primality 560977 (10 : ZMod 560977)
  · change (10 : ZMod 560977)^560976 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 560977-1 = 2^4 * 3^1 * 13^1 * 29^1 * 31^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (10 : ZMod 560977)^280488 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (10 : ZMod 560977)^186992 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_13 hd
      subst q
      change (10 : ZMod 560977)^43152 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_29 hd
      subst q
      change (10 : ZMod 560977)^19344 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_31 hd
      subst q
      change (10 : ZMod 560977)^18096 ≠ 1
      reduce_mod_char; decide

theorem prime_596671 : Nat.Prime 596671 := by
  apply lucas_primality 596671 (6 : ZMod 596671)
  · change (6 : ZMod 596671)^596670 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 596671-1 = 2^1 * 3^1 * 5^1 * 19889^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (6 : ZMod 596671)^298335 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (6 : ZMod 596671)^198890 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (6 : ZMod 596671)^119334 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_19889 hd
      subst q
      change (6 : ZMod 596671)^30 ≠ 1
      reduce_mod_char; decide

theorem prime_634177 : Nat.Prime 634177 := by
  apply lucas_primality 634177 (5 : ZMod 634177)
  · change (5 : ZMod 634177)^634176 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 634177-1 = 2^6 * 3^3 * 367^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 634177)^317088 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (5 : ZMod 634177)^211392 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_367 hd
      subst q
      change (5 : ZMod 634177)^1728 ≠ 1
      reduce_mod_char; decide

theorem prime_651733 : Nat.Prime 651733 := by
  apply lucas_primality 651733 (2 : ZMod 651733)
  · change (2 : ZMod 651733)^651732 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 651733-1 = 2^2 * 3^1 * 54311^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 651733)^325866 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (2 : ZMod 651733)^217244 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_54311 hd
      subst q
      change (2 : ZMod 651733)^12 ≠ 1
      reduce_mod_char; decide

theorem prime_658279 : Nat.Prime 658279 := by
  apply lucas_primality 658279 (3 : ZMod 658279)
  · change (3 : ZMod 658279)^658278 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 658279-1 = 2^1 * 3^2 * 36571^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 658279)^329139 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (3 : ZMod 658279)^219426 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_36571 hd
      subst q
      change (3 : ZMod 658279)^18 ≠ 1
      reduce_mod_char; decide

theorem prime_692717 : Nat.Prime 692717 := by
  apply lucas_primality 692717 (2 : ZMod 692717)
  · change (2 : ZMod 692717)^692716 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 692717-1 = 2^2 * 17^1 * 61^1 * 167^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 692717)^346358 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_17 hd
      subst q
      change (2 : ZMod 692717)^40748 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_61 hd
      subst q
      change (2 : ZMod 692717)^11356 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_167 hd
      subst q
      change (2 : ZMod 692717)^4148 ≠ 1
      reduce_mod_char; decide

theorem prime_785003 : Nat.Prime 785003 := by
  apply lucas_primality 785003 (2 : ZMod 785003)
  · change (2 : ZMod 785003)^785002 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 785003-1 = 2^1 * 389^1 * 1009^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 785003)^392501 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_389 hd
      subst q
      change (2 : ZMod 785003)^2018 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1009 hd
      subst q
      change (2 : ZMod 785003)^778 ≠ 1
      reduce_mod_char; decide

theorem prime_794239 : Nat.Prime 794239 := by
  apply lucas_primality 794239 (3 : ZMod 794239)
  · change (3 : ZMod 794239)^794238 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 794239-1 = 2^1 * 3^1 * 19^1 * 6967^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 794239)^397119 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (3 : ZMod 794239)^264746 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_19 hd
      subst q
      change (3 : ZMod 794239)^41802 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_6967 hd
      subst q
      change (3 : ZMod 794239)^114 ≠ 1
      reduce_mod_char; decide

theorem prime_825073 : Nat.Prime 825073 := by
  apply lucas_primality 825073 (5 : ZMod 825073)
  · change (5 : ZMod 825073)^825072 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 825073-1 = 2^4 * 3^1 * 17189^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 825073)^412536 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (5 : ZMod 825073)^275024 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_17189 hd
      subst q
      change (5 : ZMod 825073)^48 ≠ 1
      reduce_mod_char; decide

theorem prime_830551 : Nat.Prime 830551 := by
  apply lucas_primality 830551 (14 : ZMod 830551)
  · change (14 : ZMod 830551)^830550 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 830551-1 = 2^1 * 3^1 * 5^2 * 7^2 * 113^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (14 : ZMod 830551)^415275 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (14 : ZMod 830551)^276850 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (14 : ZMod 830551)^166110 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (14 : ZMod 830551)^118650 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_113 hd
      subst q
      change (14 : ZMod 830551)^7350 ≠ 1
      reduce_mod_char; decide

theorem prime_846823 : Nat.Prime 846823 := by
  apply lucas_primality 846823 (3 : ZMod 846823)
  · change (3 : ZMod 846823)^846822 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 846823-1 = 2^1 * 3^1 * 113^1 * 1249^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 846823)^423411 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (3 : ZMod 846823)^282274 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_113 hd
      subst q
      change (3 : ZMod 846823)^7494 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1249 hd
      subst q
      change (3 : ZMod 846823)^678 ≠ 1
      reduce_mod_char; decide

theorem prime_899849 : Nat.Prime 899849 := by
  apply lucas_primality 899849 (3 : ZMod 899849)
  · change (3 : ZMod 899849)^899848 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 899849-1 = 2^3 * 112481^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 899849)^449924 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_112481 hd
      subst q
      change (3 : ZMod 899849)^8 ≠ 1
      reduce_mod_char; decide

theorem prime_928063 : Nat.Prime 928063 := by
  apply lucas_primality 928063 (3 : ZMod 928063)
  · change (3 : ZMod 928063)^928062 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 928063-1 = 2^1 * 3^2 * 47^1 * 1097^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 928063)^464031 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (3 : ZMod 928063)^309354 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_47 hd
      subst q
      change (3 : ZMod 928063)^19746 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1097 hd
      subst q
      change (3 : ZMod 928063)^846 ≠ 1
      reduce_mod_char; decide

theorem prime_938491 : Nat.Prime 938491 := by
  apply lucas_primality 938491 (2 : ZMod 938491)
  · change (2 : ZMod 938491)^938490 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 938491-1 = 2^1 * 3^1 * 5^1 * 7^1 * 41^1 * 109^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 938491)^469245 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (2 : ZMod 938491)^312830 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (2 : ZMod 938491)^187698 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (2 : ZMod 938491)^134070 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_41 hd
      subst q
      change (2 : ZMod 938491)^22890 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_109 hd
      subst q
      change (2 : ZMod 938491)^8610 ≠ 1
      reduce_mod_char; decide

theorem prime_940477 : Nat.Prime 940477 := by
  apply lucas_primality 940477 (2 : ZMod 940477)
  · change (2 : ZMod 940477)^940476 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 940477-1 = 2^2 * 3^1 * 181^1 * 433^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 940477)^470238 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (2 : ZMod 940477)^313492 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_181 hd
      subst q
      change (2 : ZMod 940477)^5196 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_433 hd
      subst q
      change (2 : ZMod 940477)^2172 ≠ 1
      reduce_mod_char; decide

theorem prime_954671 : Nat.Prime 954671 := by
  apply lucas_primality 954671 (7 : ZMod 954671)
  · change (7 : ZMod 954671)^954670 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 954671-1 = 2^1 * 5^1 * 95467^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (7 : ZMod 954671)^477335 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (7 : ZMod 954671)^190934 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_95467 hd
      subst q
      change (7 : ZMod 954671)^10 ≠ 1
      reduce_mod_char; decide

theorem prime_987851 : Nat.Prime 987851 := by
  apply lucas_primality 987851 (6 : ZMod 987851)
  · change (6 : ZMod 987851)^987850 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 987851-1 = 2^1 * 5^2 * 23^1 * 859^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (6 : ZMod 987851)^493925 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (6 : ZMod 987851)^197570 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_23 hd
      subst q
      change (6 : ZMod 987851)^42950 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_859 hd
      subst q
      change (6 : ZMod 987851)^1150 ≠ 1
      reduce_mod_char; decide

theorem prime_989749 : Nat.Prime 989749 := by
  apply lucas_primality 989749 (6 : ZMod 989749)
  · change (6 : ZMod 989749)^989748 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 989749-1 = 2^2 * 3^2 * 19^1 * 1447^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (6 : ZMod 989749)^494874 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (6 : ZMod 989749)^329916 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_19 hd
      subst q
      change (6 : ZMod 989749)^52092 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1447 hd
      subst q
      change (6 : ZMod 989749)^684 ≠ 1
      reduce_mod_char; decide

theorem prime_1047107 : Nat.Prime 1047107 := by
  apply lucas_primality 1047107 (2 : ZMod 1047107)
  · change (2 : ZMod 1047107)^1047106 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 1047107-1 = 2^1 * 523553^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 1047107)^523553 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_523553 hd
      subst q
      change (2 : ZMod 1047107)^2 ≠ 1
      reduce_mod_char; decide

theorem prime_1058153 : Nat.Prime 1058153 := by
  apply lucas_primality 1058153 (3 : ZMod 1058153)
  · change (3 : ZMod 1058153)^1058152 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 1058153-1 = 2^3 * 29^1 * 4561^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 1058153)^529076 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_29 hd
      subst q
      change (3 : ZMod 1058153)^36488 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_4561 hd
      subst q
      change (3 : ZMod 1058153)^232 ≠ 1
      reduce_mod_char; decide

theorem prime_1062547 : Nat.Prime 1062547 := by
  apply lucas_primality 1062547 (3 : ZMod 1062547)
  · change (3 : ZMod 1062547)^1062546 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 1062547-1 = 2^1 * 3^1 * 177091^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 1062547)^531273 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (3 : ZMod 1062547)^354182 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_177091 hd
      subst q
      change (3 : ZMod 1062547)^6 ≠ 1
      reduce_mod_char; decide

theorem prime_1077641 : Nat.Prime 1077641 := by
  apply lucas_primality 1077641 (3 : ZMod 1077641)
  · change (3 : ZMod 1077641)^1077640 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 1077641-1 = 2^3 * 5^1 * 29^1 * 929^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 1077641)^538820 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (3 : ZMod 1077641)^215528 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_29 hd
      subst q
      change (3 : ZMod 1077641)^37160 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_929 hd
      subst q
      change (3 : ZMod 1077641)^1160 ≠ 1
      reduce_mod_char; decide

theorem prime_1086179 : Nat.Prime 1086179 := by
  apply lucas_primality 1086179 (6 : ZMod 1086179)
  · change (6 : ZMod 1086179)^1086178 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 1086179-1 = 2^1 * 31^1 * 17519^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (6 : ZMod 1086179)^543089 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_31 hd
      subst q
      change (6 : ZMod 1086179)^35038 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_17519 hd
      subst q
      change (6 : ZMod 1086179)^62 ≠ 1
      reduce_mod_char; decide

theorem prime_1105693 : Nat.Prime 1105693 := by
  apply lucas_primality 1105693 (6 : ZMod 1105693)
  · change (6 : ZMod 1105693)^1105692 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 1105693-1 = 2^2 * 3^1 * 7^1 * 13163^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (6 : ZMod 1105693)^552846 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (6 : ZMod 1105693)^368564 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (6 : ZMod 1105693)^157956 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_13163 hd
      subst q
      change (6 : ZMod 1105693)^84 ≠ 1
      reduce_mod_char; decide

theorem prime_1107583 : Nat.Prime 1107583 := by
  apply lucas_primality 1107583 (3 : ZMod 1107583)
  · change (3 : ZMod 1107583)^1107582 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 1107583-1 = 2^1 * 3^1 * 7^1 * 26371^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 1107583)^553791 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (3 : ZMod 1107583)^369194 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (3 : ZMod 1107583)^158226 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_26371 hd
      subst q
      change (3 : ZMod 1107583)^42 ≠ 1
      reduce_mod_char; decide

theorem prime_1111087 : Nat.Prime 1111087 := by
  apply lucas_primality 1111087 (5 : ZMod 1111087)
  · change (5 : ZMod 1111087)^1111086 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 1111087-1 = 2^1 * 3^2 * 17^1 * 3631^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 1111087)^555543 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (5 : ZMod 1111087)^370362 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_17 hd
      subst q
      change (5 : ZMod 1111087)^65358 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3631 hd
      subst q
      change (5 : ZMod 1111087)^306 ≠ 1
      reduce_mod_char; decide

theorem prime_1130039 : Nat.Prime 1130039 := by
  apply lucas_primality 1130039 (7 : ZMod 1130039)
  · change (7 : ZMod 1130039)^1130038 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 1130039-1 = 2^1 * 7^2 * 13^1 * 887^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (7 : ZMod 1130039)^565019 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (7 : ZMod 1130039)^161434 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_13 hd
      subst q
      change (7 : ZMod 1130039)^86926 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_887 hd
      subst q
      change (7 : ZMod 1130039)^1274 ≠ 1
      reduce_mod_char; decide

theorem prime_1191941 : Nat.Prime 1191941 := by
  apply lucas_primality 1191941 (2 : ZMod 1191941)
  · change (2 : ZMod 1191941)^1191940 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 1191941-1 = 2^2 * 5^1 * 61^1 * 977^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 1191941)^595970 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (2 : ZMod 1191941)^238388 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_61 hd
      subst q
      change (2 : ZMod 1191941)^19540 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_977 hd
      subst q
      change (2 : ZMod 1191941)^1220 ≠ 1
      reduce_mod_char; decide

theorem prime_1215463 : Nat.Prime 1215463 := by
  apply lucas_primality 1215463 (3 : ZMod 1215463)
  · change (3 : ZMod 1215463)^1215462 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 1215463-1 = 2^1 * 3^1 * 202577^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 1215463)^607731 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (3 : ZMod 1215463)^405154 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_202577 hd
      subst q
      change (3 : ZMod 1215463)^6 ≠ 1
      reduce_mod_char; decide

theorem prime_1273367 : Nat.Prime 1273367 := by
  apply lucas_primality 1273367 (5 : ZMod 1273367)
  · change (5 : ZMod 1273367)^1273366 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 1273367-1 = 2^1 * 787^1 * 809^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 1273367)^636683 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_787 hd
      subst q
      change (5 : ZMod 1273367)^1618 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_809 hd
      subst q
      change (5 : ZMod 1273367)^1574 ≠ 1
      reduce_mod_char; decide

theorem prime_1284851 : Nat.Prime 1284851 := by
  apply lucas_primality 1284851 (2 : ZMod 1284851)
  · change (2 : ZMod 1284851)^1284850 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 1284851-1 = 2^1 * 5^2 * 7^1 * 3671^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 1284851)^642425 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (2 : ZMod 1284851)^256970 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (2 : ZMod 1284851)^183550 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3671 hd
      subst q
      change (2 : ZMod 1284851)^350 ≠ 1
      reduce_mod_char; decide

theorem prime_1324717 : Nat.Prime 1324717 := by
  apply lucas_primality 1324717 (14 : ZMod 1324717)
  · change (14 : ZMod 1324717)^1324716 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 1324717-1 = 2^2 * 3^1 * 101^1 * 1093^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (14 : ZMod 1324717)^662358 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (14 : ZMod 1324717)^441572 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_101 hd
      subst q
      change (14 : ZMod 1324717)^13116 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1093 hd
      subst q
      change (14 : ZMod 1324717)^1212 ≠ 1
      reduce_mod_char; decide

theorem prime_1363139 : Nat.Prime 1363139 := by
  apply lucas_primality 1363139 (2 : ZMod 1363139)
  · change (2 : ZMod 1363139)^1363138 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 1363139-1 = 2^1 * 7^1 * 97367^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 1363139)^681569 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (2 : ZMod 1363139)^194734 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_97367 hd
      subst q
      change (2 : ZMod 1363139)^14 ≠ 1
      reduce_mod_char; decide

theorem prime_1363913 : Nat.Prime 1363913 := by
  apply lucas_primality 1363913 (3 : ZMod 1363913)
  · change (3 : ZMod 1363913)^1363912 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 1363913-1 = 2^3 * 11^2 * 1409^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 1363913)^681956 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_11 hd
      subst q
      change (3 : ZMod 1363913)^123992 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1409 hd
      subst q
      change (3 : ZMod 1363913)^968 ≠ 1
      reduce_mod_char; decide

theorem prime_1399009 : Nat.Prime 1399009 := by
  apply lucas_primality 1399009 (7 : ZMod 1399009)
  · change (7 : ZMod 1399009)^1399008 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 1399009-1 = 2^5 * 3^1 * 13^1 * 19^1 * 59^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (7 : ZMod 1399009)^699504 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (7 : ZMod 1399009)^466336 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_13 hd
      subst q
      change (7 : ZMod 1399009)^107616 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_19 hd
      subst q
      change (7 : ZMod 1399009)^73632 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_59 hd
      subst q
      change (7 : ZMod 1399009)^23712 ≠ 1
      reduce_mod_char; decide

theorem prime_1454041 : Nat.Prime 1454041 := by
  apply lucas_primality 1454041 (11 : ZMod 1454041)
  · change (11 : ZMod 1454041)^1454040 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 1454041-1 = 2^3 * 3^2 * 5^1 * 7^1 * 577^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (11 : ZMod 1454041)^727020 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (11 : ZMod 1454041)^484680 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (11 : ZMod 1454041)^290808 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (11 : ZMod 1454041)^207720 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_577 hd
      subst q
      change (11 : ZMod 1454041)^2520 ≠ 1
      reduce_mod_char; decide

theorem prime_1458629 : Nat.Prime 1458629 := by
  apply lucas_primality 1458629 (2 : ZMod 1458629)
  · change (2 : ZMod 1458629)^1458628 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 1458629-1 = 2^2 * 364657^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 1458629)^729314 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_364657 hd
      subst q
      change (2 : ZMod 1458629)^4 ≠ 1
      reduce_mod_char; decide

theorem prime_1478263 : Nat.Prime 1478263 := by
  apply lucas_primality 1478263 (3 : ZMod 1478263)
  · change (3 : ZMod 1478263)^1478262 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 1478263-1 = 2^1 * 3^1 * 433^1 * 569^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 1478263)^739131 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (3 : ZMod 1478263)^492754 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_433 hd
      subst q
      change (3 : ZMod 1478263)^3414 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_569 hd
      subst q
      change (3 : ZMod 1478263)^2598 ≠ 1
      reduce_mod_char; decide

theorem prime_1590731 : Nat.Prime 1590731 := by
  apply lucas_primality 1590731 (2 : ZMod 1590731)
  · change (2 : ZMod 1590731)^1590730 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 1590731-1 = 2^1 * 5^1 * 159073^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 1590731)^795365 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (2 : ZMod 1590731)^318146 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_159073 hd
      subst q
      change (2 : ZMod 1590731)^10 ≠ 1
      reduce_mod_char; decide

theorem prime_1694309 : Nat.Prime 1694309 := by
  apply lucas_primality 1694309 (2 : ZMod 1694309)
  · change (2 : ZMod 1694309)^1694308 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 1694309-1 = 2^2 * 7^1 * 11^1 * 5501^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 1694309)^847154 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (2 : ZMod 1694309)^242044 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_11 hd
      subst q
      change (2 : ZMod 1694309)^154028 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5501 hd
      subst q
      change (2 : ZMod 1694309)^308 ≠ 1
      reduce_mod_char; decide

theorem prime_1698233 : Nat.Prime 1698233 := by
  apply lucas_primality 1698233 (3 : ZMod 1698233)
  · change (3 : ZMod 1698233)^1698232 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 1698233-1 = 2^3 * 17^1 * 12487^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 1698233)^849116 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_17 hd
      subst q
      change (3 : ZMod 1698233)^99896 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_12487 hd
      subst q
      change (3 : ZMod 1698233)^136 ≠ 1
      reduce_mod_char; decide

theorem prime_1909343 : Nat.Prime 1909343 := by
  apply lucas_primality 1909343 (5 : ZMod 1909343)
  · change (5 : ZMod 1909343)^1909342 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 1909343-1 = 2^1 * 954671^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 1909343)^954671 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_954671 hd
      subst q
      change (5 : ZMod 1909343)^2 ≠ 1
      reduce_mod_char; decide

theorem prime_1935341 : Nat.Prime 1935341 := by
  apply lucas_primality 1935341 (2 : ZMod 1935341)
  · change (2 : ZMod 1935341)^1935340 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 1935341-1 = 2^2 * 5^1 * 11^1 * 19^1 * 463^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 1935341)^967670 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (2 : ZMod 1935341)^387068 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_11 hd
      subst q
      change (2 : ZMod 1935341)^175940 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_19 hd
      subst q
      change (2 : ZMod 1935341)^101860 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_463 hd
      subst q
      change (2 : ZMod 1935341)^4180 ≠ 1
      reduce_mod_char; decide

theorem prime_2045129 : Nat.Prime 2045129 := by
  apply lucas_primality 2045129 (3 : ZMod 2045129)
  · change (3 : ZMod 2045129)^2045128 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 2045129-1 = 2^3 * 255641^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 2045129)^1022564 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_255641 hd
      subst q
      change (3 : ZMod 2045129)^8 ≠ 1
      reduce_mod_char; decide

theorem prime_2075573 : Nat.Prime 2075573 := by
  apply lucas_primality 2075573 (2 : ZMod 2075573)
  · change (2 : ZMod 2075573)^2075572 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 2075573-1 = 2^2 * 518893^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 2075573)^1037786 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_518893 hd
      subst q
      change (2 : ZMod 2075573)^4 ≠ 1
      reduce_mod_char; decide

theorem prime_2112569 : Nat.Prime 2112569 := by
  apply lucas_primality 2112569 (3 : ZMod 2112569)
  · change (3 : ZMod 2112569)^2112568 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 2112569-1 = 2^3 * 264071^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 2112569)^1056284 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_264071 hd
      subst q
      change (3 : ZMod 2112569)^8 ≠ 1
      reduce_mod_char; decide

theorem prime_2113603 : Nat.Prime 2113603 := by
  apply lucas_primality 2113603 (2 : ZMod 2113603)
  · change (2 : ZMod 2113603)^2113602 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 2113603-1 = 2^1 * 3^1 * 352267^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 2113603)^1056801 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (2 : ZMod 2113603)^704534 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_352267 hd
      subst q
      change (2 : ZMod 2113603)^6 ≠ 1
      reduce_mod_char; decide

theorem prime_2116307 : Nat.Prime 2116307 := by
  apply lucas_primality 2116307 (2 : ZMod 2116307)
  · change (2 : ZMod 2116307)^2116306 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 2116307-1 = 2^1 * 1058153^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 2116307)^1058153 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1058153 hd
      subst q
      change (2 : ZMod 2116307)^2 ≠ 1
      reduce_mod_char; decide

theorem prime_2139383 : Nat.Prime 2139383 := by
  apply lucas_primality 2139383 (5 : ZMod 2139383)
  · change (5 : ZMod 2139383)^2139382 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 2139383-1 = 2^1 * 7^1 * 17^1 * 89^1 * 101^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 2139383)^1069691 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (5 : ZMod 2139383)^305626 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_17 hd
      subst q
      change (5 : ZMod 2139383)^125846 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_89 hd
      subst q
      change (5 : ZMod 2139383)^24038 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_101 hd
      subst q
      change (5 : ZMod 2139383)^21182 ≠ 1
      reduce_mod_char; decide

theorem prime_2182529 : Nat.Prime 2182529 := by
  apply lucas_primality 2182529 (6 : ZMod 2182529)
  · change (6 : ZMod 2182529)^2182528 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 2182529-1 = 2^7 * 17^2 * 59^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (6 : ZMod 2182529)^1091264 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_17 hd
      subst q
      change (6 : ZMod 2182529)^128384 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_59 hd
      subst q
      change (6 : ZMod 2182529)^36992 ≠ 1
      reduce_mod_char; decide

theorem prime_2185649 : Nat.Prime 2185649 := by
  apply lucas_primality 2185649 (3 : ZMod 2185649)
  · change (3 : ZMod 2185649)^2185648 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 2185649-1 = 2^4 * 136603^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 2185649)^1092824 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_136603 hd
      subst q
      change (3 : ZMod 2185649)^16 ≠ 1
      reduce_mod_char; decide

theorem prime_2324867 : Nat.Prime 2324867 := by
  apply lucas_primality 2324867 (2 : ZMod 2324867)
  · change (2 : ZMod 2324867)^2324866 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 2324867-1 = 2^1 * 503^1 * 2311^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 2324867)^1162433 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_503 hd
      subst q
      change (2 : ZMod 2324867)^4622 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2311 hd
      subst q
      change (2 : ZMod 2324867)^1006 ≠ 1
      reduce_mod_char; decide

theorem prime_2324981 : Nat.Prime 2324981 := by
  apply lucas_primality 2324981 (2 : ZMod 2324981)
  · change (2 : ZMod 2324981)^2324980 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 2324981-1 = 2^2 * 5^1 * 7^1 * 16607^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 2324981)^1162490 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (2 : ZMod 2324981)^464996 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (2 : ZMod 2324981)^332140 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_16607 hd
      subst q
      change (2 : ZMod 2324981)^140 ≠ 1
      reduce_mod_char; decide

theorem prime_2369711 : Nat.Prime 2369711 := by
  apply lucas_primality 2369711 (11 : ZMod 2369711)
  · change (11 : ZMod 2369711)^2369710 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 2369711-1 = 2^1 * 5^1 * 7^1 * 97^1 * 349^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (11 : ZMod 2369711)^1184855 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (11 : ZMod 2369711)^473942 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (11 : ZMod 2369711)^338530 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_97 hd
      subst q
      change (11 : ZMod 2369711)^24430 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_349 hd
      subst q
      change (11 : ZMod 2369711)^6790 ≠ 1
      reduce_mod_char; decide

theorem prime_2456131 : Nat.Prime 2456131 := by
  apply lucas_primality 2456131 (13 : ZMod 2456131)
  · change (13 : ZMod 2456131)^2456130 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 2456131-1 = 2^1 * 3^1 * 5^1 * 19^1 * 31^1 * 139^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (13 : ZMod 2456131)^1228065 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (13 : ZMod 2456131)^818710 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (13 : ZMod 2456131)^491226 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_19 hd
      subst q
      change (13 : ZMod 2456131)^129270 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_31 hd
      subst q
      change (13 : ZMod 2456131)^79230 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_139 hd
      subst q
      change (13 : ZMod 2456131)^17670 ≠ 1
      reduce_mod_char; decide

theorem prime_2467217 : Nat.Prime 2467217 := by
  apply lucas_primality 2467217 (3 : ZMod 2467217)
  · change (3 : ZMod 2467217)^2467216 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 2467217-1 = 2^4 * 41^1 * 3761^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 2467217)^1233608 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_41 hd
      subst q
      change (3 : ZMod 2467217)^60176 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3761 hd
      subst q
      change (3 : ZMod 2467217)^656 ≠ 1
      reduce_mod_char; decide

theorem prime_2471611 : Nat.Prime 2471611 := by
  apply lucas_primality 2471611 (3 : ZMod 2471611)
  · change (3 : ZMod 2471611)^2471610 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 2471611-1 = 2^1 * 3^1 * 5^1 * 82387^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 2471611)^1235805 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (3 : ZMod 2471611)^823870 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (3 : ZMod 2471611)^494322 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_82387 hd
      subst q
      change (3 : ZMod 2471611)^30 ≠ 1
      reduce_mod_char; decide

theorem prime_2502133 : Nat.Prime 2502133 := by
  apply lucas_primality 2502133 (5 : ZMod 2502133)
  · change (5 : ZMod 2502133)^2502132 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 2502133-1 = 2^2 * 3^1 * 208511^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 2502133)^1251066 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (5 : ZMod 2502133)^834044 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_208511 hd
      subst q
      change (5 : ZMod 2502133)^12 ≠ 1
      reduce_mod_char; decide

theorem prime_2506549 : Nat.Prime 2506549 := by
  apply lucas_primality 2506549 (2 : ZMod 2506549)
  · change (2 : ZMod 2506549)^2506548 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 2506549-1 = 2^2 * 3^1 * 11^1 * 17^1 * 1117^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 2506549)^1253274 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (2 : ZMod 2506549)^835516 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_11 hd
      subst q
      change (2 : ZMod 2506549)^227868 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_17 hd
      subst q
      change (2 : ZMod 2506549)^147444 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1117 hd
      subst q
      change (2 : ZMod 2506549)^2244 ≠ 1
      reduce_mod_char; decide

theorem prime_2597591 : Nat.Prime 2597591 := by
  apply lucas_primality 2597591 (19 : ZMod 2597591)
  · change (19 : ZMod 2597591)^2597590 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 2597591-1 = 2^1 * 5^1 * 67^1 * 3877^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (19 : ZMod 2597591)^1298795 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (19 : ZMod 2597591)^519518 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_67 hd
      subst q
      change (19 : ZMod 2597591)^38770 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3877 hd
      subst q
      change (19 : ZMod 2597591)^670 ≠ 1
      reduce_mod_char; decide

theorem prime_2873879 : Nat.Prime 2873879 := by
  apply lucas_primality 2873879 (7 : ZMod 2873879)
  · change (7 : ZMod 2873879)^2873878 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 2873879-1 = 2^1 * 7^1 * 131^1 * 1567^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (7 : ZMod 2873879)^1436939 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (7 : ZMod 2873879)^410554 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_131 hd
      subst q
      change (7 : ZMod 2873879)^21938 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1567 hd
      subst q
      change (7 : ZMod 2873879)^1834 ≠ 1
      reduce_mod_char; decide

theorem prime_2932309 : Nat.Prime 2932309 := by
  apply lucas_primality 2932309 (2 : ZMod 2932309)
  · change (2 : ZMod 2932309)^2932308 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 2932309-1 = 2^2 * 3^3 * 19^1 * 1429^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 2932309)^1466154 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (2 : ZMod 2932309)^977436 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_19 hd
      subst q
      change (2 : ZMod 2932309)^154332 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1429 hd
      subst q
      change (2 : ZMod 2932309)^2052 ≠ 1
      reduce_mod_char; decide

theorem prime_3020993 : Nat.Prime 3020993 := by
  apply lucas_primality 3020993 (5 : ZMod 3020993)
  · change (5 : ZMod 3020993)^3020992 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 3020993-1 = 2^6 * 13^1 * 3631^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 3020993)^1510496 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_13 hd
      subst q
      change (5 : ZMod 3020993)^232384 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3631 hd
      subst q
      change (5 : ZMod 3020993)^832 ≠ 1
      reduce_mod_char; decide

theorem prime_3049073 : Nat.Prime 3049073 := by
  apply lucas_primality 3049073 (3 : ZMod 3049073)
  · change (3 : ZMod 3049073)^3049072 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 3049073-1 = 2^4 * 13^1 * 107^1 * 137^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 3049073)^1524536 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_13 hd
      subst q
      change (3 : ZMod 3049073)^234544 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_107 hd
      subst q
      change (3 : ZMod 3049073)^28496 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_137 hd
      subst q
      change (3 : ZMod 3049073)^22256 ≠ 1
      reduce_mod_char; decide

theorem prime_3176003 : Nat.Prime 3176003 := by
  apply lucas_primality 3176003 (2 : ZMod 3176003)
  · change (2 : ZMod 3176003)^3176002 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 3176003-1 = 2^1 * 19^1 * 83579^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 3176003)^1588001 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_19 hd
      subst q
      change (2 : ZMod 3176003)^167158 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_83579 hd
      subst q
      change (2 : ZMod 3176003)^38 ≠ 1
      reduce_mod_char; decide

theorem prime_3206993 : Nat.Prime 3206993 := by
  apply lucas_primality 3206993 (3 : ZMod 3206993)
  · change (3 : ZMod 3206993)^3206992 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 3206993-1 = 2^4 * 200437^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 3206993)^1603496 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_200437 hd
      subst q
      change (3 : ZMod 3206993)^16 ≠ 1
      reduce_mod_char; decide

theorem prime_3818963 : Nat.Prime 3818963 := by
  apply lucas_primality 3818963 (2 : ZMod 3818963)
  · change (2 : ZMod 3818963)^3818962 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 3818963-1 = 2^1 * 7^3 * 19^1 * 293^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 3818963)^1909481 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (2 : ZMod 3818963)^545566 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_19 hd
      subst q
      change (2 : ZMod 3818963)^200998 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_293 hd
      subst q
      change (2 : ZMod 3818963)^13034 ≠ 1
      reduce_mod_char; decide

theorem prime_4090259 : Nat.Prime 4090259 := by
  apply lucas_primality 4090259 (2 : ZMod 4090259)
  · change (2 : ZMod 4090259)^4090258 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 4090259-1 = 2^1 * 2045129^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 4090259)^2045129 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2045129 hd
      subst q
      change (2 : ZMod 4090259)^2 ≠ 1
      reduce_mod_char; decide

theorem prime_4422773 : Nat.Prime 4422773 := by
  apply lucas_primality 4422773 (2 : ZMod 4422773)
  · change (2 : ZMod 4422773)^4422772 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 4422773-1 = 2^2 * 1105693^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 4422773)^2211386 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1105693 hd
      subst q
      change (2 : ZMod 4422773)^4 ≠ 1
      reduce_mod_char; decide

theorem prime_4991423 : Nat.Prime 4991423 := by
  apply lucas_primality 4991423 (5 : ZMod 4991423)
  · change (5 : ZMod 4991423)^4991422 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 4991423-1 = 2^1 * 29^1 * 41^1 * 2099^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 4991423)^2495711 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_29 hd
      subst q
      change (5 : ZMod 4991423)^172118 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_41 hd
      subst q
      change (5 : ZMod 4991423)^121742 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2099 hd
      subst q
      change (5 : ZMod 4991423)^2378 ≠ 1
      reduce_mod_char; decide

theorem prime_5033393 : Nat.Prime 5033393 := by
  apply lucas_primality 5033393 (5 : ZMod 5033393)
  · change (5 : ZMod 5033393)^5033392 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 5033393-1 = 2^4 * 7^1 * 13^1 * 3457^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 5033393)^2516696 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (5 : ZMod 5033393)^719056 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_13 hd
      subst q
      change (5 : ZMod 5033393)^387184 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3457 hd
      subst q
      change (5 : ZMod 5033393)^1456 ≠ 1
      reduce_mod_char; decide

theorem prime_5301167 : Nat.Prime 5301167 := by
  apply lucas_primality 5301167 (5 : ZMod 5301167)
  · change (5 : ZMod 5301167)^5301166 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 5301167-1 = 2^1 * 13^1 * 53^1 * 3847^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 5301167)^2650583 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_13 hd
      subst q
      change (5 : ZMod 5301167)^407782 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_53 hd
      subst q
      change (5 : ZMod 5301167)^100022 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3847 hd
      subst q
      change (5 : ZMod 5301167)^1378 ≠ 1
      reduce_mod_char; decide

theorem prime_5541737 : Nat.Prime 5541737 := by
  apply lucas_primality 5541737 (3 : ZMod 5541737)
  · change (3 : ZMod 5541737)^5541736 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 5541737-1 = 2^3 * 692717^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 5541737)^2770868 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_692717 hd
      subst q
      change (3 : ZMod 5541737)^8 ≠ 1
      reduce_mod_char; decide

theorem prime_5596037 : Nat.Prime 5596037 := by
  apply lucas_primality 5596037 (2 : ZMod 5596037)
  · change (2 : ZMod 5596037)^5596036 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 5596037-1 = 2^2 * 1399009^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 5596037)^2798018 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1399009 hd
      subst q
      change (2 : ZMod 5596037)^4 ≠ 1
      reduce_mod_char; decide

theorem prime_6375283 : Nat.Prime 6375283 := by
  apply lucas_primality 6375283 (2 : ZMod 6375283)
  · change (2 : ZMod 6375283)^6375282 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 6375283-1 = 2^1 * 3^1 * 1062547^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 6375283)^3187641 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (2 : ZMod 6375283)^2125094 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1062547 hd
      subst q
      change (2 : ZMod 6375283)^6 ≠ 1
      reduce_mod_char; decide

theorem prime_6404921 : Nat.Prime 6404921 := by
  apply lucas_primality 6404921 (6 : ZMod 6404921)
  · change (6 : ZMod 6404921)^6404920 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 6404921-1 = 2^3 * 5^1 * 17^1 * 9419^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (6 : ZMod 6404921)^3202460 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (6 : ZMod 6404921)^1280984 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_17 hd
      subst q
      change (6 : ZMod 6404921)^376760 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_9419 hd
      subst q
      change (6 : ZMod 6404921)^680 ≠ 1
      reduce_mod_char; decide

theorem prime_6517331 : Nat.Prime 6517331 := by
  apply lucas_primality 6517331 (6 : ZMod 6517331)
  · change (6 : ZMod 6517331)^6517330 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 6517331-1 = 2^1 * 5^1 * 651733^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (6 : ZMod 6517331)^3258665 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (6 : ZMod 6517331)^1303466 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_651733 hd
      subst q
      change (6 : ZMod 6517331)^10 ≠ 1
      reduce_mod_char; decide

theorem prime_6652993 : Nat.Prime 6652993 := by
  apply lucas_primality 6652993 (5 : ZMod 6652993)
  · change (5 : ZMod 6652993)^6652992 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 6652993-1 = 2^6 * 3^1 * 34651^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 6652993)^3326496 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (5 : ZMod 6652993)^2217664 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_34651 hd
      subst q
      change (5 : ZMod 6652993)^192 ≠ 1
      reduce_mod_char; decide

theorem prime_7664407 : Nat.Prime 7664407 := by
  apply lucas_primality 7664407 (5 : ZMod 7664407)
  · change (5 : ZMod 7664407)^7664406 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 7664407-1 = 2^1 * 3^1 * 43^1 * 61^1 * 487^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 7664407)^3832203 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (5 : ZMod 7664407)^2554802 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_43 hd
      subst q
      change (5 : ZMod 7664407)^178242 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_61 hd
      subst q
      change (5 : ZMod 7664407)^125646 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_487 hd
      subst q
      change (5 : ZMod 7664407)^15738 ≠ 1
      reduce_mod_char; decide

theorem prime_10092343 : Nat.Prime 10092343 := by
  apply lucas_primality 10092343 (5 : ZMod 10092343)
  · change (5 : ZMod 10092343)^10092342 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 10092343-1 = 2^1 * 3^1 * 13^2 * 37^1 * 269^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 10092343)^5046171 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (5 : ZMod 10092343)^3364114 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_13 hd
      subst q
      change (5 : ZMod 10092343)^776334 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_37 hd
      subst q
      change (5 : ZMod 10092343)^272766 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_269 hd
      subst q
      change (5 : ZMod 10092343)^37518 ≠ 1
      reduce_mod_char; decide

theorem prime_10094053 : Nat.Prime 10094053 := by
  apply lucas_primality 10094053 (2 : ZMod 10094053)
  · change (2 : ZMod 10094053)^10094052 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 10094053-1 = 2^2 * 3^1 * 587^1 * 1433^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 10094053)^5047026 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (2 : ZMod 10094053)^3364684 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_587 hd
      subst q
      change (2 : ZMod 10094053)^17196 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1433 hd
      subst q
      change (2 : ZMod 10094053)^7044 ≠ 1
      reduce_mod_char; decide

theorem prime_10774229 : Nat.Prime 10774229 := by
  apply lucas_primality 10774229 (2 : ZMod 10774229)
  · change (2 : ZMod 10774229)^10774228 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 10774229-1 = 2^2 * 137^1 * 19661^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 10774229)^5387114 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_137 hd
      subst q
      change (2 : ZMod 10774229)^78644 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_19661 hd
      subst q
      change (2 : ZMod 10774229)^548 ≠ 1
      reduce_mod_char; decide

theorem prime_11043953 : Nat.Prime 11043953 := by
  apply lucas_primality 11043953 (3 : ZMod 11043953)
  · change (3 : ZMod 11043953)^11043952 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 11043953-1 = 2^4 * 743^1 * 929^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 11043953)^5521976 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_743 hd
      subst q
      change (3 : ZMod 11043953)^14864 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_929 hd
      subst q
      change (3 : ZMod 11043953)^11888 ≠ 1
      reduce_mod_char; decide

theorem prime_11405101 : Nat.Prime 11405101 := by
  apply lucas_primality 11405101 (10 : ZMod 11405101)
  · change (10 : ZMod 11405101)^11405100 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 11405101-1 = 2^2 * 3^1 * 5^2 * 7^1 * 5431^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (10 : ZMod 11405101)^5702550 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (10 : ZMod 11405101)^3801700 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (10 : ZMod 11405101)^2281020 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (10 : ZMod 11405101)^1629300 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5431 hd
      subst q
      change (10 : ZMod 11405101)^2100 ≠ 1
      reduce_mod_char; decide

theorem prime_12048923 : Nat.Prime 12048923 := by
  apply lucas_primality 12048923 (2 : ZMod 12048923)
  · change (2 : ZMod 12048923)^12048922 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 12048923-1 = 2^1 * 79^1 * 76259^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 12048923)^6024461 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_79 hd
      subst q
      change (2 : ZMod 12048923)^152518 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_76259 hd
      subst q
      change (2 : ZMod 12048923)^158 ≠ 1
      reduce_mod_char; decide

theorem prime_12438947 : Nat.Prime 12438947 := by
  apply lucas_primality 12438947 (2 : ZMod 12438947)
  · change (2 : ZMod 12438947)^12438946 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 12438947-1 = 2^1 * 13^1 * 478421^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 12438947)^6219473 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_13 hd
      subst q
      change (2 : ZMod 12438947)^956842 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_478421 hd
      subst q
      change (2 : ZMod 12438947)^26 ≠ 1
      reduce_mod_char; decide

theorem prime_16003441 : Nat.Prime 16003441 := by
  apply lucas_primality 16003441 (7 : ZMod 16003441)
  · change (7 : ZMod 16003441)^16003440 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 16003441-1 = 2^4 * 3^3 * 5^1 * 31^1 * 239^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (7 : ZMod 16003441)^8001720 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (7 : ZMod 16003441)^5334480 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (7 : ZMod 16003441)^3200688 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_31 hd
      subst q
      change (7 : ZMod 16003441)^516240 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_239 hd
      subst q
      change (7 : ZMod 16003441)^66960 ≠ 1
      reduce_mod_char; decide

theorem prime_16590851 : Nat.Prime 16590851 := by
  apply lucas_primality 16590851 (6 : ZMod 16590851)
  · change (6 : ZMod 16590851)^16590850 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 16590851-1 = 2^1 * 5^2 * 389^1 * 853^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (6 : ZMod 16590851)^8295425 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (6 : ZMod 16590851)^3318170 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_389 hd
      subst q
      change (6 : ZMod 16590851)^42650 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_853 hd
      subst q
      change (6 : ZMod 16590851)^19450 ≠ 1
      reduce_mod_char; decide

theorem prime_17559601 : Nat.Prime 17559601 := by
  apply lucas_primality 17559601 (7 : ZMod 17559601)
  · change (7 : ZMod 17559601)^17559600 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 17559601-1 = 2^4 * 3^1 * 5^2 * 14633^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (7 : ZMod 17559601)^8779800 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (7 : ZMod 17559601)^5853200 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (7 : ZMod 17559601)^3511920 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_14633 hd
      subst q
      change (7 : ZMod 17559601)^1200 ≠ 1
      reduce_mod_char; decide

theorem prime_17987257 : Nat.Prime 17987257 := by
  apply lucas_primality 17987257 (10 : ZMod 17987257)
  · change (10 : ZMod 17987257)^17987256 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 17987257-1 = 2^3 * 3^2 * 7^1 * 89^1 * 401^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (10 : ZMod 17987257)^8993628 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (10 : ZMod 17987257)^5995752 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (10 : ZMod 17987257)^2569608 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_89 hd
      subst q
      change (10 : ZMod 17987257)^202104 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_401 hd
      subst q
      change (10 : ZMod 17987257)^44856 ≠ 1
      reduce_mod_char; decide

theorem prime_18080747 : Nat.Prime 18080747 := by
  apply lucas_primality 18080747 (2 : ZMod 18080747)
  · change (2 : ZMod 18080747)^18080746 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 18080747-1 = 2^1 * 29^1 * 311737^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 18080747)^9040373 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_29 hd
      subst q
      change (2 : ZMod 18080747)^623474 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_311737 hd
      subst q
      change (2 : ZMod 18080747)^58 ≠ 1
      reduce_mod_char; decide

theorem prime_19048831 : Nat.Prime 19048831 := by
  apply lucas_primality 19048831 (3 : ZMod 19048831)
  · change (3 : ZMod 19048831)^19048830 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 19048831-1 = 2^1 * 3^1 * 5^1 * 19^1 * 23^1 * 1453^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 19048831)^9524415 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (3 : ZMod 19048831)^6349610 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (3 : ZMod 19048831)^3809766 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_19 hd
      subst q
      change (3 : ZMod 19048831)^1002570 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_23 hd
      subst q
      change (3 : ZMod 19048831)^828210 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1453 hd
      subst q
      change (3 : ZMod 19048831)^13110 ≠ 1
      reduce_mod_char; decide

theorem prime_21429041 : Nat.Prime 21429041 := by
  apply lucas_primality 21429041 (3 : ZMod 21429041)
  · change (3 : ZMod 21429041)^21429040 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 21429041-1 = 2^4 * 5^1 * 267863^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 21429041)^10714520 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (3 : ZMod 21429041)^4285808 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_267863 hd
      subst q
      change (3 : ZMod 21429041)^80 ≠ 1
      reduce_mod_char; decide

theorem prime_22014631 : Nat.Prime 22014631 := by
  apply lucas_primality 22014631 (6 : ZMod 22014631)
  · change (6 : ZMod 22014631)^22014630 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 22014631-1 = 2^1 * 3^2 * 5^1 * 11^1 * 37^1 * 601^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (6 : ZMod 22014631)^11007315 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (6 : ZMod 22014631)^7338210 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (6 : ZMod 22014631)^4402926 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_11 hd
      subst q
      change (6 : ZMod 22014631)^2001330 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_37 hd
      subst q
      change (6 : ZMod 22014631)^594990 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_601 hd
      subst q
      change (6 : ZMod 22014631)^36630 ≠ 1
      reduce_mod_char; decide

theorem prime_22377037 : Nat.Prime 22377037 := by
  apply lucas_primality 22377037 (2 : ZMod 22377037)
  · change (2 : ZMod 22377037)^22377036 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 22377037-1 = 2^2 * 3^1 * 11^1 * 169523^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 22377037)^11188518 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (2 : ZMod 22377037)^7459012 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_11 hd
      subst q
      change (2 : ZMod 22377037)^2034276 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_169523 hd
      subst q
      change (2 : ZMod 22377037)^132 ≠ 1
      reduce_mod_char; decide

theorem prime_24097847 : Nat.Prime 24097847 := by
  apply lucas_primality 24097847 (5 : ZMod 24097847)
  · change (5 : ZMod 24097847)^24097846 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 24097847-1 = 2^1 * 12048923^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 24097847)^12048923 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_12048923 hd
      subst q
      change (5 : ZMod 24097847)^2 ≠ 1
      reduce_mod_char; decide

theorem prime_26277749 : Nat.Prime 26277749 := by
  apply lucas_primality 26277749 (2 : ZMod 26277749)
  · change (2 : ZMod 26277749)^26277748 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 26277749-1 = 2^2 * 7^1 * 938491^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 26277749)^13138874 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (2 : ZMod 26277749)^3753964 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_938491 hd
      subst q
      change (2 : ZMod 26277749)^28 ≠ 1
      reduce_mod_char; decide

theorem prime_27088153 : Nat.Prime 27088153 := by
  apply lucas_primality 27088153 (10 : ZMod 27088153)
  · change (10 : ZMod 27088153)^27088152 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 27088153-1 = 2^3 * 3^1 * 7^1 * 13^1 * 79^1 * 157^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (10 : ZMod 27088153)^13544076 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (10 : ZMod 27088153)^9029384 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (10 : ZMod 27088153)^3869736 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_13 hd
      subst q
      change (10 : ZMod 27088153)^2083704 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_79 hd
      subst q
      change (10 : ZMod 27088153)^342888 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_157 hd
      subst q
      change (10 : ZMod 27088153)^172536 ≠ 1
      reduce_mod_char; decide

theorem prime_30078589 : Nat.Prime 30078589 := by
  apply lucas_primality 30078589 (2 : ZMod 30078589)
  · change (2 : ZMod 30078589)^30078588 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 30078589-1 = 2^2 * 3^1 * 2506549^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 30078589)^15039294 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (2 : ZMod 30078589)^10026196 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2506549 hd
      subst q
      change (2 : ZMod 30078589)^12 ≠ 1
      reduce_mod_char; decide

theorem prime_30419353 : Nat.Prime 30419353 := by
  apply lucas_primality 30419353 (5 : ZMod 30419353)
  · change (5 : ZMod 30419353)^30419352 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 30419353-1 = 2^3 * 3^2 * 647^1 * 653^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 30419353)^15209676 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (5 : ZMod 30419353)^10139784 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_647 hd
      subst q
      change (5 : ZMod 30419353)^47016 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_653 hd
      subst q
      change (5 : ZMod 30419353)^46584 ≠ 1
      reduce_mod_char; decide

theorem prime_31369409 : Nat.Prime 31369409 := by
  apply lucas_primality 31369409 (3 : ZMod 31369409)
  · change (3 : ZMod 31369409)^31369408 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 31369409-1 = 2^6 * 7^3 * 1429^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 31369409)^15684704 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (3 : ZMod 31369409)^4481344 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1429 hd
      subst q
      change (3 : ZMod 31369409)^21952 ≠ 1
      reduce_mod_char; decide

theorem prime_31413211 : Nat.Prime 31413211 := by
  apply lucas_primality 31413211 (3 : ZMod 31413211)
  · change (3 : ZMod 31413211)^31413210 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 31413211-1 = 2^1 * 3^1 * 5^1 * 1047107^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 31413211)^15706605 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (3 : ZMod 31413211)^10471070 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (3 : ZMod 31413211)^6282642 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1047107 hd
      subst q
      change (3 : ZMod 31413211)^30 ≠ 1
      reduce_mod_char; decide

theorem prime_31807003 : Nat.Prime 31807003 := by
  apply lucas_primality 31807003 (2 : ZMod 31807003)
  · change (2 : ZMod 31807003)^31807002 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 31807003-1 = 2^1 * 3^1 * 5301167^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 31807003)^15903501 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (2 : ZMod 31807003)^10602334 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5301167 hd
      subst q
      change (2 : ZMod 31807003)^6 ≠ 1
      reduce_mod_char; decide

theorem prime_33016807 : Nat.Prime 33016807 := by
  apply lucas_primality 33016807 (5 : ZMod 33016807)
  · change (5 : ZMod 33016807)^33016806 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 33016807-1 = 2^1 * 3^2 * 197^1 * 9311^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 33016807)^16508403 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (5 : ZMod 33016807)^11005602 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_197 hd
      subst q
      change (5 : ZMod 33016807)^167598 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_9311 hd
      subst q
      change (5 : ZMod 33016807)^3546 ≠ 1
      reduce_mod_char; decide

theorem prime_35187709 : Nat.Prime 35187709 := by
  apply lucas_primality 35187709 (2 : ZMod 35187709)
  · change (2 : ZMod 35187709)^35187708 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 35187709-1 = 2^2 * 3^1 * 2932309^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 35187709)^17593854 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (2 : ZMod 35187709)^11729236 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2932309 hd
      subst q
      change (2 : ZMod 35187709)^12 ≠ 1
      reduce_mod_char; decide

theorem prime_37326187 : Nat.Prime 37326187 := by
  apply lucas_primality 37326187 (2 : ZMod 37326187)
  · change (2 : ZMod 37326187)^37326186 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 37326187-1 = 2^1 * 3^2 * 17^1 * 223^1 * 547^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 37326187)^18663093 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (2 : ZMod 37326187)^12442062 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_17 hd
      subst q
      change (2 : ZMod 37326187)^2195658 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_223 hd
      subst q
      change (2 : ZMod 37326187)^167382 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_547 hd
      subst q
      change (2 : ZMod 37326187)^68238 ≠ 1
      reduce_mod_char; decide

theorem prime_37477049 : Nat.Prime 37477049 := by
  apply lucas_primality 37477049 (3 : ZMod 37477049)
  · change (3 : ZMod 37477049)^37477048 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 37477049-1 = 2^3 * 7^1 * 29^1 * 47^1 * 491^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 37477049)^18738524 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (3 : ZMod 37477049)^5353864 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_29 hd
      subst q
      change (3 : ZMod 37477049)^1292312 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_47 hd
      subst q
      change (3 : ZMod 37477049)^797384 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_491 hd
      subst q
      change (3 : ZMod 37477049)^76328 ≠ 1
      reduce_mod_char; decide

theorem prime_38186861 : Nat.Prime 38186861 := by
  apply lucas_primality 38186861 (2 : ZMod 38186861)
  · change (2 : ZMod 38186861)^38186860 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 38186861-1 = 2^2 * 5^1 * 1909343^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 38186861)^19093430 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (2 : ZMod 38186861)^7637372 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1909343 hd
      subst q
      change (2 : ZMod 38186861)^20 ≠ 1
      reduce_mod_char; decide

theorem prime_42251381 : Nat.Prime 42251381 := by
  apply lucas_primality 42251381 (2 : ZMod 42251381)
  · change (2 : ZMod 42251381)^42251380 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 42251381-1 = 2^2 * 5^1 * 2112569^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 42251381)^21125690 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (2 : ZMod 42251381)^8450276 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2112569 hd
      subst q
      change (2 : ZMod 42251381)^20 ≠ 1
      reduce_mod_char; decide

theorem prime_43111517 : Nat.Prime 43111517 := by
  apply lucas_primality 43111517 (2 : ZMod 43111517)
  · change (2 : ZMod 43111517)^43111516 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 43111517-1 = 2^2 * 7^1 * 29^1 * 53093^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 43111517)^21555758 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (2 : ZMod 43111517)^6158788 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_29 hd
      subst q
      change (2 : ZMod 43111517)^1486604 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_53093 hd
      subst q
      change (2 : ZMod 43111517)^812 ≠ 1
      reduce_mod_char; decide

theorem prime_50606737 : Nat.Prime 50606737 := by
  apply lucas_primality 50606737 (5 : ZMod 50606737)
  · change (5 : ZMod 50606737)^50606736 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 50606737-1 = 2^4 * 3^1 * 461^1 * 2287^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 50606737)^25303368 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (5 : ZMod 50606737)^16868912 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_461 hd
      subst q
      change (5 : ZMod 50606737)^109776 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2287 hd
      subst q
      change (5 : ZMod 50606737)^22128 ≠ 1
      reduce_mod_char; decide

theorem prime_53666729 : Nat.Prime 53666729 := by
  apply lucas_primality 53666729 (3 : ZMod 53666729)
  · change (3 : ZMod 53666729)^53666728 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 53666729-1 = 2^3 * 23^1 * 263^1 * 1109^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 53666729)^26833364 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_23 hd
      subst q
      change (3 : ZMod 53666729)^2333336 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_263 hd
      subst q
      change (3 : ZMod 53666729)^204056 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1109 hd
      subst q
      change (3 : ZMod 53666729)^48392 ≠ 1
      reduce_mod_char; decide

theorem prime_61173061 : Nat.Prime 61173061 := by
  apply lucas_primality 61173061 (7 : ZMod 61173061)
  · change (7 : ZMod 61173061)^61173060 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 61173061-1 = 2^2 * 3^1 * 5^1 * 13^1 * 78427^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (7 : ZMod 61173061)^30586530 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (7 : ZMod 61173061)^20391020 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (7 : ZMod 61173061)^12234612 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_13 hd
      subst q
      change (7 : ZMod 61173061)^4705620 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_78427 hd
      subst q
      change (7 : ZMod 61173061)^780 ≠ 1
      reduce_mod_char; decide

theorem prime_66263719 : Nat.Prime 66263719 := by
  apply lucas_primality 66263719 (7 : ZMod 66263719)
  · change (7 : ZMod 66263719)^66263718 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 66263719-1 = 2^1 * 3^1 * 11043953^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (7 : ZMod 66263719)^33131859 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (7 : ZMod 66263719)^22087906 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_11043953 hd
      subst q
      change (7 : ZMod 66263719)^6 ≠ 1
      reduce_mod_char; decide

theorem prime_67110083 : Nat.Prime 67110083 := by
  apply lucas_primality 67110083 (2 : ZMod 67110083)
  · change (2 : ZMod 67110083)^67110082 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 67110083-1 = 2^1 * 13^1 * 37^1 * 69761^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 67110083)^33555041 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_13 hd
      subst q
      change (2 : ZMod 67110083)^5162314 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_37 hd
      subst q
      change (2 : ZMod 67110083)^1813786 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_69761 hd
      subst q
      change (2 : ZMod 67110083)^962 ≠ 1
      reduce_mod_char; decide

theorem prime_77888749 : Nat.Prime 77888749 := by
  apply lucas_primality 77888749 (6 : ZMod 77888749)
  · change (6 : ZMod 77888749)^77888748 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 77888749-1 = 2^2 * 3^1 * 7^1 * 419^1 * 2213^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (6 : ZMod 77888749)^38944374 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (6 : ZMod 77888749)^25962916 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (6 : ZMod 77888749)^11126964 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_419 hd
      subst q
      change (6 : ZMod 77888749)^185892 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2213 hd
      subst q
      change (6 : ZMod 77888749)^35196 ≠ 1
      reduce_mod_char; decide

theorem prime_90496157 : Nat.Prime 90496157 := by
  apply lucas_primality 90496157 (2 : ZMod 90496157)
  · change (2 : ZMod 90496157)^90496156 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 90496157-1 = 2^2 * 193^1 * 117223^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 90496157)^45248078 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_193 hd
      subst q
      change (2 : ZMod 90496157)^468892 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_117223 hd
      subst q
      change (2 : ZMod 90496157)^772 ≠ 1
      reduce_mod_char; decide

theorem prime_100715077 : Nat.Prime 100715077 := by
  apply lucas_primality 100715077 (5 : ZMod 100715077)
  · change (5 : ZMod 100715077)^100715076 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 100715077-1 = 2^2 * 3^4 * 7^1 * 11^2 * 367^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 100715077)^50357538 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (5 : ZMod 100715077)^33571692 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (5 : ZMod 100715077)^14387868 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_11 hd
      subst q
      change (5 : ZMod 100715077)^9155916 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_367 hd
      subst q
      change (5 : ZMod 100715077)^274428 ≠ 1
      reduce_mod_char; decide

theorem prime_110856313 : Nat.Prime 110856313 := by
  apply lucas_primality 110856313 (5 : ZMod 110856313)
  · change (5 : ZMod 110856313)^110856312 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 110856313-1 = 2^3 * 3^2 * 7^1 * 219953^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 110856313)^55428156 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (5 : ZMod 110856313)^36952104 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (5 : ZMod 110856313)^15836616 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_219953 hd
      subst q
      change (5 : ZMod 110856313)^504 ≠ 1
      reduce_mod_char; decide

theorem prime_118940167 : Nat.Prime 118940167 := by
  apply lucas_primality 118940167 (3 : ZMod 118940167)
  · change (3 : ZMod 118940167)^118940166 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 118940167-1 = 2^1 * 3^2 * 2441^1 * 2707^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 118940167)^59470083 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (3 : ZMod 118940167)^39646722 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2441 hd
      subst q
      change (3 : ZMod 118940167)^48726 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2707 hd
      subst q
      change (3 : ZMod 118940167)^43938 ≠ 1
      reduce_mod_char; decide

theorem prime_126881707 : Nat.Prime 126881707 := by
  apply lucas_primality 126881707 (7 : ZMod 126881707)
  · change (7 : ZMod 126881707)^126881706 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 126881707-1 = 2^1 * 3^1 * 7^1 * 3020993^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (7 : ZMod 126881707)^63440853 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (7 : ZMod 126881707)^42293902 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (7 : ZMod 126881707)^18125958 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3020993 hd
      subst q
      change (7 : ZMod 126881707)^42 ≠ 1
      reduce_mod_char; decide

theorem prime_133455827 : Nat.Prime 133455827 := by
  apply lucas_primality 133455827 (2 : ZMod 133455827)
  · change (2 : ZMod 133455827)^133455826 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 133455827-1 = 2^1 * 7^1 * 67^1 * 73^1 * 1949^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 133455827)^66727913 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (2 : ZMod 133455827)^19065118 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_67 hd
      subst q
      change (2 : ZMod 133455827)^1991878 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_73 hd
      subst q
      change (2 : ZMod 133455827)^1828162 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1949 hd
      subst q
      change (2 : ZMod 133455827)^68474 ≠ 1
      reduce_mod_char; decide

theorem prime_134220167 : Nat.Prime 134220167 := by
  apply lucas_primality 134220167 (5 : ZMod 134220167)
  · change (5 : ZMod 134220167)^134220166 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 134220167-1 = 2^1 * 67110083^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 134220167)^67110083 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_67110083 hd
      subst q
      change (5 : ZMod 134220167)^2 ≠ 1
      reduce_mod_char; decide

theorem prime_136861213 : Nat.Prime 136861213 := by
  apply lucas_primality 136861213 (2 : ZMod 136861213)
  · change (2 : ZMod 136861213)^136861212 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 136861213-1 = 2^2 * 3^1 * 11405101^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 136861213)^68430606 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (2 : ZMod 136861213)^45620404 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_11405101 hd
      subst q
      change (2 : ZMod 136861213)^12 ≠ 1
      reduce_mod_char; decide

theorem prime_138763909 : Nat.Prime 138763909 := by
  apply lucas_primality 138763909 (2 : ZMod 138763909)
  · change (2 : ZMod 138763909)^138763908 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 138763909-1 = 2^2 * 3^3 * 1284851^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 138763909)^69381954 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (2 : ZMod 138763909)^46254636 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1284851 hd
      subst q
      change (2 : ZMod 138763909)^108 ≠ 1
      reduce_mod_char; decide

theorem prime_148554983 : Nat.Prime 148554983 := by
  apply lucas_primality 148554983 (5 : ZMod 148554983)
  · change (5 : ZMod 148554983)^148554982 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 148554983-1 = 2^1 * 1789^1 * 41519^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 148554983)^74277491 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1789 hd
      subst q
      change (5 : ZMod 148554983)^83038 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_41519 hd
      subst q
      change (5 : ZMod 148554983)^3578 ≠ 1
      reduce_mod_char; decide

theorem prime_152576041 : Nat.Prime 152576041 := by
  apply lucas_primality 152576041 (11 : ZMod 152576041)
  · change (11 : ZMod 152576041)^152576040 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 152576041-1 = 2^3 * 3^1 * 5^1 * 43^1 * 29569^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (11 : ZMod 152576041)^76288020 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (11 : ZMod 152576041)^50858680 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (11 : ZMod 152576041)^30515208 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_43 hd
      subst q
      change (11 : ZMod 152576041)^3548280 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_29569 hd
      subst q
      change (11 : ZMod 152576041)^5160 ≠ 1
      reduce_mod_char; decide

theorem prime_161131573 : Nat.Prime 161131573 := by
  apply lucas_primality 161131573 (2 : ZMod 161131573)
  · change (2 : ZMod 161131573)^161131572 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 161131573-1 = 2^2 * 3^3 * 7^1 * 131^1 * 1627^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 161131573)^80565786 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (2 : ZMod 161131573)^53710524 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (2 : ZMod 161131573)^23018796 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_131 hd
      subst q
      change (2 : ZMod 161131573)^1230012 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1627 hd
      subst q
      change (2 : ZMod 161131573)^99036 ≠ 1
      reduce_mod_char; decide

theorem prime_166319479 : Nat.Prime 166319479 := by
  apply lucas_primality 166319479 (3 : ZMod 166319479)
  · change (3 : ZMod 166319479)^166319478 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 166319479-1 = 2^1 * 3^2 * 13^1 * 449^1 * 1583^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 166319479)^83159739 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (3 : ZMod 166319479)^55439826 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_13 hd
      subst q
      change (3 : ZMod 166319479)^12793806 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_449 hd
      subst q
      change (3 : ZMod 166319479)^370422 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1583 hd
      subst q
      change (3 : ZMod 166319479)^105066 ≠ 1
      reduce_mod_char; decide

theorem prime_173875969 : Nat.Prime 173875969 := by
  apply lucas_primality 173875969 (17 : ZMod 173875969)
  · change (17 : ZMod 173875969)^173875968 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 173875969-1 = 2^8 * 3^2 * 7^1 * 10781^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (17 : ZMod 173875969)^86937984 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (17 : ZMod 173875969)^57958656 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (17 : ZMod 173875969)^24839424 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_10781 hd
      subst q
      change (17 : ZMod 173875969)^16128 ≠ 1
      reduce_mod_char; decide

theorem prime_183597107 : Nat.Prime 183597107 := by
  apply lucas_primality 183597107 (5 : ZMod 183597107)
  · change (5 : ZMod 183597107)^183597106 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 183597107-1 = 2^1 * 7^1 * 11^1 * 79^1 * 15091^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 183597107)^91798553 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (5 : ZMod 183597107)^26228158 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_11 hd
      subst q
      change (5 : ZMod 183597107)^16690646 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_79 hd
      subst q
      change (5 : ZMod 183597107)^2324014 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_15091 hd
      subst q
      change (5 : ZMod 183597107)^12166 ≠ 1
      reduce_mod_char; decide

theorem prime_195518231 : Nat.Prime 195518231 := by
  apply lucas_primality 195518231 (19 : ZMod 195518231)
  · change (19 : ZMod 195518231)^195518230 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 195518231-1 = 2^1 * 5^1 * 3301^1 * 5923^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (19 : ZMod 195518231)^97759115 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (19 : ZMod 195518231)^39103646 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3301 hd
      subst q
      change (19 : ZMod 195518231)^59230 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5923 hd
      subst q
      change (19 : ZMod 195518231)^33010 ≠ 1
      reduce_mod_char; decide

theorem prime_195950093 : Nat.Prime 195950093 := by
  apply lucas_primality 195950093 (2 : ZMod 195950093)
  · change (2 : ZMod 195950093)^195950092 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 195950093-1 = 2^2 * 13^2 * 17^3 * 59^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 195950093)^97975046 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_13 hd
      subst q
      change (2 : ZMod 195950093)^15073084 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_17 hd
      subst q
      change (2 : ZMod 195950093)^11526476 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_59 hd
      subst q
      change (2 : ZMod 195950093)^3321188 ≠ 1
      reduce_mod_char; decide

theorem prime_198177167 : Nat.Prime 198177167 := by
  apply lucas_primality 198177167 (5 : ZMod 198177167)
  · change (5 : ZMod 198177167)^198177166 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 198177167-1 = 2^1 * 11^1 * 61^1 * 147673^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 198177167)^99088583 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_11 hd
      subst q
      change (5 : ZMod 198177167)^18016106 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_61 hd
      subst q
      change (5 : ZMod 198177167)^3248806 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_147673 hd
      subst q
      change (5 : ZMod 198177167)^1342 ≠ 1
      reduce_mod_char; decide

theorem prime_199200901 : Nat.Prime 199200901 := by
  apply lucas_primality 199200901 (10 : ZMod 199200901)
  · change (10 : ZMod 199200901)^199200900 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 199200901-1 = 2^2 * 3^1 * 5^2 * 17^1 * 139^1 * 281^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (10 : ZMod 199200901)^99600450 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (10 : ZMod 199200901)^66400300 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (10 : ZMod 199200901)^39840180 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_17 hd
      subst q
      change (10 : ZMod 199200901)^11717700 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_139 hd
      subst q
      change (10 : ZMod 199200901)^1433100 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_281 hd
      subst q
      change (10 : ZMod 199200901)^708900 ≠ 1
      reduce_mod_char; decide

theorem prime_200253643 : Nat.Prime 200253643 := by
  apply lucas_primality 200253643 (5 : ZMod 200253643)
  · change (5 : ZMod 200253643)^200253642 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 200253643-1 = 2^1 * 3^1 * 17^1 * 29^1 * 67699^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 200253643)^100126821 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (5 : ZMod 200253643)^66751214 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_17 hd
      subst q
      change (5 : ZMod 200253643)^11779626 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_29 hd
      subst q
      change (5 : ZMod 200253643)^6905298 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_67699 hd
      subst q
      change (5 : ZMod 200253643)^2958 ≠ 1
      reduce_mod_char; decide

theorem prime_210182689 : Nat.Prime 210182689 := by
  apply lucas_primality 210182689 (7 : ZMod 210182689)
  · change (7 : ZMod 210182689)^210182688 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 210182689-1 = 2^5 * 3^4 * 131^1 * 619^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (7 : ZMod 210182689)^105091344 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (7 : ZMod 210182689)^70060896 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_131 hd
      subst q
      change (7 : ZMod 210182689)^1604448 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_619 hd
      subst q
      change (7 : ZMod 210182689)^339552 ≠ 1
      reduce_mod_char; decide

theorem prime_231690443 : Nat.Prime 231690443 := by
  apply lucas_primality 231690443 (2 : ZMod 231690443)
  · change (2 : ZMod 231690443)^231690442 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 231690443-1 = 2^1 * 373^1 * 310577^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 231690443)^115845221 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_373 hd
      subst q
      change (2 : ZMod 231690443)^621154 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_310577 hd
      subst q
      change (2 : ZMod 231690443)^746 ≠ 1
      reduce_mod_char; decide

theorem prime_261806131 : Nat.Prime 261806131 := by
  apply lucas_primality 261806131 (3 : ZMod 261806131)
  · change (3 : ZMod 261806131)^261806130 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 261806131-1 = 2^1 * 3^2 * 5^1 * 19^1 * 283^1 * 541^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 261806131)^130903065 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (3 : ZMod 261806131)^87268710 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (3 : ZMod 261806131)^52361226 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_19 hd
      subst q
      change (3 : ZMod 261806131)^13779270 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_283 hd
      subst q
      change (3 : ZMod 261806131)^925110 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_541 hd
      subst q
      change (3 : ZMod 261806131)^483930 ≠ 1
      reduce_mod_char; decide

theorem prime_262209091 : Nat.Prime 262209091 := by
  apply lucas_primality 262209091 (2 : ZMod 262209091)
  · change (2 : ZMod 262209091)^262209090 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 262209091-1 = 2^1 * 3^1 * 5^1 * 11^1 * 13^1 * 61121^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 262209091)^131104545 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (2 : ZMod 262209091)^87403030 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (2 : ZMod 262209091)^52441818 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_11 hd
      subst q
      change (2 : ZMod 262209091)^23837190 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_13 hd
      subst q
      change (2 : ZMod 262209091)^20169930 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_61121 hd
      subst q
      change (2 : ZMod 262209091)^4290 ≠ 1
      reduce_mod_char; decide

theorem prime_290799979 : Nat.Prime 290799979 := by
  apply lucas_primality 290799979 (2 : ZMod 290799979)
  · change (2 : ZMod 290799979)^290799978 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 290799979-1 = 2^1 * 3^1 * 7^1 * 19^1 * 364411^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 290799979)^145399989 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (2 : ZMod 290799979)^96933326 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (2 : ZMod 290799979)^41542854 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_19 hd
      subst q
      change (2 : ZMod 290799979)^15305262 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_364411 hd
      subst q
      change (2 : ZMod 290799979)^798 ≠ 1
      reduce_mod_char; decide

theorem prime_295762969 : Nat.Prime 295762969 := by
  apply lucas_primality 295762969 (7 : ZMod 295762969)
  · change (7 : ZMod 295762969)^295762968 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 295762969-1 = 2^3 * 3^3 * 19^2 * 3793^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (7 : ZMod 295762969)^147881484 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (7 : ZMod 295762969)^98587656 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_19 hd
      subst q
      change (7 : ZMod 295762969)^15566472 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3793 hd
      subst q
      change (7 : ZMod 295762969)^77976 ≠ 1
      reduce_mod_char; decide

theorem prime_303662033 : Nat.Prime 303662033 := by
  apply lucas_primality 303662033 (3 : ZMod 303662033)
  · change (3 : ZMod 303662033)^303662032 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 303662033-1 = 2^4 * 487^1 * 38971^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 303662033)^151831016 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_487 hd
      subst q
      change (3 : ZMod 303662033)^623536 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_38971 hd
      subst q
      change (3 : ZMod 303662033)^7792 ≠ 1
      reduce_mod_char; decide

theorem prime_369761009 : Nat.Prime 369761009 := by
  apply lucas_primality 369761009 (3 : ZMod 369761009)
  · change (3 : ZMod 369761009)^369761008 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 369761009-1 = 2^4 * 127^1 * 283^1 * 643^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 369761009)^184880504 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_127 hd
      subst q
      change (3 : ZMod 369761009)^2911504 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_283 hd
      subst q
      change (3 : ZMod 369761009)^1306576 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_643 hd
      subst q
      change (3 : ZMod 369761009)^575056 ≠ 1
      reduce_mod_char; decide

theorem prime_377412341 : Nat.Prime 377412341 := by
  apply lucas_primality 377412341 (2 : ZMod 377412341)
  · change (2 : ZMod 377412341)^377412340 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 377412341-1 = 2^2 * 5^1 * 67^1 * 281651^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 377412341)^188706170 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (2 : ZMod 377412341)^75482468 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_67 hd
      subst q
      change (2 : ZMod 377412341)^5633020 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_281651 hd
      subst q
      change (2 : ZMod 377412341)^1340 ≠ 1
      reduce_mod_char; decide

theorem prime_386658277 : Nat.Prime 386658277 := by
  apply lucas_primality 386658277 (2 : ZMod 386658277)
  · change (2 : ZMod 386658277)^386658276 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 386658277-1 = 2^2 * 3^1 * 29^1 * 1111087^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 386658277)^193329138 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (2 : ZMod 386658277)^128886092 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_29 hd
      subst q
      change (2 : ZMod 386658277)^13333044 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1111087 hd
      subst q
      change (2 : ZMod 386658277)^348 ≠ 1
      reduce_mod_char; decide

theorem prime_402860309 : Nat.Prime 402860309 := by
  apply lucas_primality 402860309 (2 : ZMod 402860309)
  · change (2 : ZMod 402860309)^402860308 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 402860309-1 = 2^2 * 100715077^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 402860309)^201430154 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_100715077 hd
      subst q
      change (2 : ZMod 402860309)^4 ≠ 1
      reduce_mod_char; decide

theorem prime_424097969 : Nat.Prime 424097969 := by
  apply lucas_primality 424097969 (3 : ZMod 424097969)
  · change (3 : ZMod 424097969)^424097968 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 424097969-1 = 2^4 * 7^1 * 97^1 * 103^1 * 379^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 424097969)^212048984 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (3 : ZMod 424097969)^60585424 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_97 hd
      subst q
      change (3 : ZMod 424097969)^4372144 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_103 hd
      subst q
      change (3 : ZMod 424097969)^4117456 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_379 hd
      subst q
      change (3 : ZMod 424097969)^1118992 ≠ 1
      reduce_mod_char; decide

theorem prime_460833311 : Nat.Prime 460833311 := by
  apply lucas_primality 460833311 (14 : ZMod 460833311)
  · change (14 : ZMod 460833311)^460833310 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 460833311-1 = 2^1 * 5^1 * 7^1 * 71^1 * 92723^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (14 : ZMod 460833311)^230416655 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (14 : ZMod 460833311)^92166662 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (14 : ZMod 460833311)^65833330 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_71 hd
      subst q
      change (14 : ZMod 460833311)^6490610 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_92723 hd
      subst q
      change (14 : ZMod 460833311)^4970 ≠ 1
      reduce_mod_char; decide

theorem prime_486709649 : Nat.Prime 486709649 := by
  apply lucas_primality 486709649 (3 : ZMod 486709649)
  · change (3 : ZMod 486709649)^486709648 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 486709649-1 = 2^4 * 30419353^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 486709649)^243354824 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_30419353 hd
      subst q
      change (3 : ZMod 486709649)^16 ≠ 1
      reduce_mod_char; decide

theorem prime_501959317 : Nat.Prime 501959317 := by
  apply lucas_primality 501959317 (2 : ZMod 501959317)
  · change (2 : ZMod 501959317)^501959316 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 501959317-1 = 2^2 * 3^1 * 31^1 * 37^1 * 36469^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 501959317)^250979658 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (2 : ZMod 501959317)^167319772 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_31 hd
      subst q
      change (2 : ZMod 501959317)^16192236 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_37 hd
      subst q
      change (2 : ZMod 501959317)^13566468 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_36469 hd
      subst q
      change (2 : ZMod 501959317)^13764 ≠ 1
      reduce_mod_char; decide

theorem prime_757409033 : Nat.Prime 757409033 := by
  apply lucas_primality 757409033 (3 : ZMod 757409033)
  · change (3 : ZMod 757409033)^757409032 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 757409033-1 = 2^3 * 4793^1 * 19753^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 757409033)^378704516 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_4793 hd
      subst q
      change (3 : ZMod 757409033)^158024 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_19753 hd
      subst q
      change (3 : ZMod 757409033)^38344 ≠ 1
      reduce_mod_char; decide

theorem prime_767993419 : Nat.Prime 767993419 := by
  apply lucas_primality 767993419 (2 : ZMod 767993419)
  · change (2 : ZMod 767993419)^767993418 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 767993419-1 = 2^1 * 3^2 * 2237^1 * 19073^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 767993419)^383996709 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (2 : ZMod 767993419)^255997806 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2237 hd
      subst q
      change (2 : ZMod 767993419)^343314 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_19073 hd
      subst q
      change (2 : ZMod 767993419)^40266 ≠ 1
      reduce_mod_char; decide

theorem prime_848195939 : Nat.Prime 848195939 := by
  apply lucas_primality 848195939 (2 : ZMod 848195939)
  · change (2 : ZMod 848195939)^848195938 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 848195939-1 = 2^1 * 424097969^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 848195939)^424097969 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_424097969 hd
      subst q
      change (2 : ZMod 848195939)^2 ≠ 1
      reduce_mod_char; decide

theorem prime_868507603 : Nat.Prime 868507603 := by
  apply lucas_primality 868507603 (5 : ZMod 868507603)
  · change (5 : ZMod 868507603)^868507602 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 868507603-1 = 2^1 * 3^1 * 29^1 * 4991423^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 868507603)^434253801 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (5 : ZMod 868507603)^289502534 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_29 hd
      subst q
      change (5 : ZMod 868507603)^29948538 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_4991423 hd
      subst q
      change (5 : ZMod 868507603)^174 ≠ 1
      reduce_mod_char; decide

theorem prime_973419299 : Nat.Prime 973419299 := by
  apply lucas_primality 973419299 (2 : ZMod 973419299)
  · change (2 : ZMod 973419299)^973419298 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 973419299-1 = 2^1 * 486709649^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 973419299)^486709649 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_486709649 hd
      subst q
      change (2 : ZMod 973419299)^2 ≠ 1
      reduce_mod_char; decide

theorem prime_1298993309 : Nat.Prime 1298993309 := by
  apply lucas_primality 1298993309 (2 : ZMod 1298993309)
  · change (2 : ZMod 1298993309)^1298993308 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 1298993309-1 = 2^2 * 113^1 * 2873879^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 1298993309)^649496654 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_113 hd
      subst q
      change (2 : ZMod 1298993309)^11495516 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2873879 hd
      subst q
      change (2 : ZMod 1298993309)^452 ≠ 1
      reduce_mod_char; decide

theorem prime_1774558003 : Nat.Prime 1774558003 := by
  apply lucas_primality 1774558003 (3 : ZMod 1774558003)
  · change (3 : ZMod 1774558003)^1774558002 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 1774558003-1 = 2^1 * 3^1 * 7^1 * 42251381^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 1774558003)^887279001 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (3 : ZMod 1774558003)^591519334 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (3 : ZMod 1774558003)^253508286 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_42251381 hd
      subst q
      change (3 : ZMod 1774558003)^42 ≠ 1
      reduce_mod_char; decide

theorem prime_1833242339 : Nat.Prime 1833242339 := by
  apply lucas_primality 1833242339 (2 : ZMod 1833242339)
  · change (2 : ZMod 1833242339)^1833242338 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 1833242339-1 = 2^1 * 541^1 * 1694309^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 1833242339)^916621169 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_541 hd
      subst q
      change (2 : ZMod 1833242339)^3388618 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1694309 hd
      subst q
      change (2 : ZMod 1833242339)^1082 ≠ 1
      reduce_mod_char; decide

theorem prime_2062790357 : Nat.Prime 2062790357 := by
  apply lucas_primality 2062790357 (2 : ZMod 2062790357)
  · change (2 : ZMod 2062790357)^2062790356 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 2062790357-1 = 2^2 * 11^1 * 5711^1 * 8209^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 2062790357)^1031395178 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_11 hd
      subst q
      change (2 : ZMod 2062790357)^187526396 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5711 hd
      subst q
      change (2 : ZMod 2062790357)^361196 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_8209 hd
      subst q
      change (2 : ZMod 2062790357)^251284 ≠ 1
      reduce_mod_char; decide

theorem prime_2324389213 : Nat.Prime 2324389213 := by
  apply lucas_primality 2324389213 (2 : ZMod 2324389213)
  · change (2 : ZMod 2324389213)^2324389212 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 2324389213-1 = 2^2 * 3^2 * 257^1 * 251231^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 2324389213)^1162194606 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (2 : ZMod 2324389213)^774796404 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_257 hd
      subst q
      change (2 : ZMod 2324389213)^9044316 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_251231 hd
      subst q
      change (2 : ZMod 2324389213)^9252 ≠ 1
      reduce_mod_char; decide

theorem prime_2610543487 : Nat.Prime 2610543487 := by
  apply lucas_primality 2610543487 (6 : ZMod 2610543487)
  · change (6 : ZMod 2610543487)^2610543486 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 2610543487-1 = 2^1 * 3^1 * 17047^1 * 25523^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (6 : ZMod 2610543487)^1305271743 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (6 : ZMod 2610543487)^870181162 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_17047 hd
      subst q
      change (6 : ZMod 2610543487)^153138 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_25523 hd
      subst q
      change (6 : ZMod 2610543487)^102282 ≠ 1
      reduce_mod_char; decide

theorem prime_2883312083 : Nat.Prime 2883312083 := by
  apply lucas_primality 2883312083 (2 : ZMod 2883312083)
  · change (2 : ZMod 2883312083)^2883312082 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 2883312083-1 = 2^1 * 7^1 * 151^1 * 1363913^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 2883312083)^1441656041 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (2 : ZMod 2883312083)^411901726 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_151 hd
      subst q
      change (2 : ZMod 2883312083)^19094782 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1363913 hd
      subst q
      change (2 : ZMod 2883312083)^2114 ≠ 1
      reduce_mod_char; decide

theorem prime_3160203071 : Nat.Prime 3160203071 := by
  apply lucas_primality 3160203071 (7 : ZMod 3160203071)
  · change (7 : ZMod 3160203071)^3160203070 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 3160203071-1 = 2^1 * 5^1 * 67^1 * 257^1 * 18353^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (7 : ZMod 3160203071)^1580101535 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (7 : ZMod 3160203071)^632040614 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_67 hd
      subst q
      change (7 : ZMod 3160203071)^47167210 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_257 hd
      subst q
      change (7 : ZMod 3160203071)^12296510 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_18353 hd
      subst q
      change (7 : ZMod 3160203071)^172190 ≠ 1
      reduce_mod_char; decide

theorem prime_3218067539 : Nat.Prime 3218067539 := by
  apply lucas_primality 3218067539 (2 : ZMod 3218067539)
  · change (2 : ZMod 3218067539)^3218067538 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 3218067539-1 = 2^1 * 7^1 * 97^1 * 2369711^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 3218067539)^1609033769 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (2 : ZMod 3218067539)^459723934 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_97 hd
      subst q
      change (2 : ZMod 3218067539)^33175954 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2369711 hd
      subst q
      change (2 : ZMod 3218067539)^1358 ≠ 1
      reduce_mod_char; decide

theorem prime_3230125417 : Nat.Prime 3230125417 := by
  apply lucas_primality 3230125417 (5 : ZMod 3230125417)
  · change (5 : ZMod 3230125417)^3230125416 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 3230125417-1 = 2^3 * 3^2 * 7^1 * 89^1 * 107^1 * 673^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 3230125417)^1615062708 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (5 : ZMod 3230125417)^1076708472 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (5 : ZMod 3230125417)^461446488 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_89 hd
      subst q
      change (5 : ZMod 3230125417)^36293544 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_107 hd
      subst q
      change (5 : ZMod 3230125417)^30188088 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_673 hd
      subst q
      change (5 : ZMod 3230125417)^4799592 ≠ 1
      reduce_mod_char; decide

theorem prime_5836496977 : Nat.Prime 5836496977 := by
  apply lucas_primality 5836496977 (7 : ZMod 5836496977)
  · change (7 : ZMod 5836496977)^5836496976 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 5836496977-1 = 2^4 * 3^2 * 31^1 * 251^1 * 5209^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (7 : ZMod 5836496977)^2918248488 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (7 : ZMod 5836496977)^1945498992 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_31 hd
      subst q
      change (7 : ZMod 5836496977)^188274096 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_251 hd
      subst q
      change (7 : ZMod 5836496977)^23252976 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5209 hd
      subst q
      change (7 : ZMod 5836496977)^1120464 ≠ 1
      reduce_mod_char; decide

theorem prime_6867657119 : Nat.Prime 6867657119 := by
  apply lucas_primality 6867657119 (7 : ZMod 6867657119)
  · change (7 : ZMod 6867657119)^6867657118 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 6867657119-1 = 2^1 * 7^1 * 211^1 * 2324867^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (7 : ZMod 6867657119)^3433828559 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (7 : ZMod 6867657119)^981093874 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_211 hd
      subst q
      change (7 : ZMod 6867657119)^32548138 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2324867 hd
      subst q
      change (7 : ZMod 6867657119)^2954 ≠ 1
      reduce_mod_char; decide

theorem prime_6994047323 : Nat.Prime 6994047323 := by
  apply lucas_primality 6994047323 (2 : ZMod 6994047323)
  · change (2 : ZMod 6994047323)^6994047322 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 6994047323-1 = 2^1 * 23^1 * 37^1 * 67^1 * 61333^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 6994047323)^3497023661 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_23 hd
      subst q
      change (2 : ZMod 6994047323)^304089014 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_37 hd
      subst q
      change (2 : ZMod 6994047323)^189028306 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_67 hd
      subst q
      change (2 : ZMod 6994047323)^104388766 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_61333 hd
      subst q
      change (2 : ZMod 6994047323)^114034 ≠ 1
      reduce_mod_char; decide

theorem prime_8010145721 : Nat.Prime 8010145721 := by
  apply lucas_primality 8010145721 (6 : ZMod 8010145721)
  · change (6 : ZMod 8010145721)^8010145720 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 8010145721-1 = 2^3 * 5^1 * 200253643^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (6 : ZMod 8010145721)^4005072860 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (6 : ZMod 8010145721)^1602029144 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_200253643 hd
      subst q
      change (6 : ZMod 8010145721)^40 ≠ 1
      reduce_mod_char; decide

theorem prime_8504567023 : Nat.Prime 8504567023 := by
  apply lucas_primality 8504567023 (3 : ZMod 8504567023)
  · change (3 : ZMod 8504567023)^8504567022 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 8504567023-1 = 2^1 * 3^1 * 7^1 * 709^1 * 285599^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 8504567023)^4252283511 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (3 : ZMod 8504567023)^2834855674 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (3 : ZMod 8504567023)^1214938146 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_709 hd
      subst q
      change (3 : ZMod 8504567023)^11995158 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_285599 hd
      subst q
      change (3 : ZMod 8504567023)^29778 ≠ 1
      reduce_mod_char; decide

theorem prime_9369105853 : Nat.Prime 9369105853 := by
  apply lucas_primality 9369105853 (6 : ZMod 9369105853)
  · change (6 : ZMod 9369105853)^9369105852 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 9369105853-1 = 2^2 * 3^1 * 131^1 * 1129^1 * 5279^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (6 : ZMod 9369105853)^4684552926 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (6 : ZMod 9369105853)^3123035284 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_131 hd
      subst q
      change (6 : ZMod 9369105853)^71519892 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1129 hd
      subst q
      change (6 : ZMod 9369105853)^8298588 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5279 hd
      subst q
      change (6 : ZMod 9369105853)^1774788 ≠ 1
      reduce_mod_char; decide

theorem prime_9439527277 : Nat.Prime 9439527277 := by
  apply lucas_primality 9439527277 (2 : ZMod 9439527277)
  · change (2 : ZMod 9439527277)^9439527276 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 9439527277-1 = 2^2 * 3^2 * 262209091^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 9439527277)^4719763638 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (2 : ZMod 9439527277)^3146509092 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_262209091 hd
      subst q
      change (2 : ZMod 9439527277)^36 ≠ 1
      reduce_mod_char; decide

theorem prime_10868518867 : Nat.Prime 10868518867 := by
  apply lucas_primality 10868518867 (2 : ZMod 10868518867)
  · change (2 : ZMod 10868518867)^10868518866 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 10868518867-1 = 2^1 * 3^1 * 41^1 * 311^1 * 142061^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 10868518867)^5434259433 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (2 : ZMod 10868518867)^3622839622 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_41 hd
      subst q
      change (2 : ZMod 10868518867)^265085826 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_311 hd
      subst q
      change (2 : ZMod 10868518867)^34947006 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_142061 hd
      subst q
      change (2 : ZMod 10868518867)^76506 ≠ 1
      reduce_mod_char; decide

theorem prime_11940115633 : Nat.Prime 11940115633 := by
  apply lucas_primality 11940115633 (5 : ZMod 11940115633)
  · change (5 : ZMod 11940115633)^11940115632 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 11940115633-1 = 2^4 * 3^1 * 941^1 * 264349^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 11940115633)^5970057816 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (5 : ZMod 11940115633)^3980038544 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_941 hd
      subst q
      change (5 : ZMod 11940115633)^12688752 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_264349 hd
      subst q
      change (5 : ZMod 11940115633)^45168 ≠ 1
      reduce_mod_char; decide

theorem prime_11985001727 : Nat.Prime 11985001727 := by
  apply lucas_primality 11985001727 (5 : ZMod 11985001727)
  · change (5 : ZMod 11985001727)^11985001726 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 11985001727-1 = 2^1 * 139^1 * 43111517^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 11985001727)^5992500863 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_139 hd
      subst q
      change (5 : ZMod 11985001727)^86223034 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_43111517 hd
      subst q
      change (5 : ZMod 11985001727)^278 ≠ 1
      reduce_mod_char; decide

theorem prime_17726927539 : Nat.Prime 17726927539 := by
  apply lucas_primality 17726927539 (3 : ZMod 17726927539)
  · change (3 : ZMod 17726927539)^17726927538 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 17726927539-1 = 2^1 * 3^1 * 1381^1 * 2139383^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 17726927539)^8863463769 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (3 : ZMod 17726927539)^5908975846 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1381 hd
      subst q
      change (3 : ZMod 17726927539)^12836298 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2139383 hd
      subst q
      change (3 : ZMod 17726927539)^8286 ≠ 1
      reduce_mod_char; decide

theorem prime_19449033581 : Nat.Prime 19449033581 := by
  apply lucas_primality 19449033581 (2 : ZMod 19449033581)
  · change (2 : ZMod 19449033581)^19449033580 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 19449033581-1 = 2^2 * 5^1 * 31^1 * 31369409^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 19449033581)^9724516790 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (2 : ZMod 19449033581)^3889806716 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_31 hd
      subst q
      change (2 : ZMod 19449033581)^627388180 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_31369409 hd
      subst q
      change (2 : ZMod 19449033581)^620 ≠ 1
      reduce_mod_char; decide

theorem prime_21297264413 : Nat.Prime 21297264413 := by
  apply lucas_primality 21297264413 (2 : ZMod 21297264413)
  · change (2 : ZMod 21297264413)^21297264412 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 21297264413-1 = 2^2 * 29^1 * 183597107^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 21297264413)^10648632206 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_29 hd
      subst q
      change (2 : ZMod 21297264413)^734388428 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_183597107 hd
      subst q
      change (2 : ZMod 21297264413)^116 ≠ 1
      reduce_mod_char; decide

theorem prime_23751441787 : Nat.Prime 23751441787 := by
  apply lucas_primality 23751441787 (2 : ZMod 23751441787)
  · change (2 : ZMod 23751441787)^23751441786 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 23751441787-1 = 2^1 * 3^1 * 23^1 * 29^1 * 1427^1 * 4159^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 23751441787)^11875720893 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (2 : ZMod 23751441787)^7917147262 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_23 hd
      subst q
      change (2 : ZMod 23751441787)^1032671382 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_29 hd
      subst q
      change (2 : ZMod 23751441787)^819015234 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1427 hd
      subst q
      change (2 : ZMod 23751441787)^16644318 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_4159 hd
      subst q
      change (2 : ZMod 23751441787)^5710854 ≠ 1
      reduce_mod_char; decide

theorem prime_27035597353 : Nat.Prime 27035597353 := by
  apply lucas_primality 27035597353 (5 : ZMod 27035597353)
  · change (5 : ZMod 27035597353)^27035597352 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 27035597353-1 = 2^3 * 3^1 * 17^1 * 66263719^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 27035597353)^13517798676 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (5 : ZMod 27035597353)^9011865784 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_17 hd
      subst q
      change (5 : ZMod 27035597353)^1590329256 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_66263719 hd
      subst q
      change (5 : ZMod 27035597353)^408 ≠ 1
      reduce_mod_char; decide

theorem prime_32652399697 : Nat.Prime 32652399697 := by
  apply lucas_primality 32652399697 (5 : ZMod 32652399697)
  · change (5 : ZMod 32652399697)^32652399696 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 32652399697-1 = 2^4 * 3^1 * 7^2 * 23^1 * 31^1 * 19471^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 32652399697)^16326199848 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (5 : ZMod 32652399697)^10884133232 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (5 : ZMod 32652399697)^4664628528 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_23 hd
      subst q
      change (5 : ZMod 32652399697)^1419669552 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_31 hd
      subst q
      change (5 : ZMod 32652399697)^1053303216 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_19471 hd
      subst q
      change (5 : ZMod 32652399697)^1676976 ≠ 1
      reduce_mod_char; decide

theorem prime_35018981863 : Nat.Prime 35018981863 := by
  apply lucas_primality 35018981863 (5 : ZMod 35018981863)
  · change (5 : ZMod 35018981863)^35018981862 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 35018981863-1 = 2^1 * 3^1 * 5836496977^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 35018981863)^17509490931 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (5 : ZMod 35018981863)^11672993954 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5836496977 hd
      subst q
      change (5 : ZMod 35018981863)^6 ≠ 1
      reduce_mod_char; decide

theorem prime_48133259717 : Nat.Prime 48133259717 := by
  apply lucas_primality 48133259717 (2 : ZMod 48133259717)
  · change (2 : ZMod 48133259717)^48133259716 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 48133259717-1 = 2^2 * 139^1 * 557^1 * 155423^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 48133259717)^24066629858 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_139 hd
      subst q
      change (2 : ZMod 48133259717)^346282444 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_557 hd
      subst q
      change (2 : ZMod 48133259717)^86415188 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_155423 hd
      subst q
      change (2 : ZMod 48133259717)^309692 ≠ 1
      reduce_mod_char; decide

theorem prime_48217233079 : Nat.Prime 48217233079 := by
  apply lucas_primality 48217233079 (7 : ZMod 48217233079)
  · change (7 : ZMod 48217233079)^48217233078 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 48217233079-1 = 2^1 * 3^2 * 7^1 * 479^1 * 587^1 * 1361^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (7 : ZMod 48217233079)^24108616539 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (7 : ZMod 48217233079)^16072411026 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (7 : ZMod 48217233079)^6888176154 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_479 hd
      subst q
      change (7 : ZMod 48217233079)^100662282 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_587 hd
      subst q
      change (7 : ZMod 48217233079)^82141794 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1361 hd
      subst q
      change (7 : ZMod 48217233079)^35427798 ≠ 1
      reduce_mod_char; decide

theorem prime_54649305791 : Nat.Prime 54649305791 := by
  apply lucas_primality 54649305791 (11 : ZMod 54649305791)
  · change (11 : ZMod 54649305791)^54649305790 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 54649305791-1 = 2^1 * 5^1 * 87721^1 * 62299^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (11 : ZMod 54649305791)^27324652895 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (11 : ZMod 54649305791)^10929861158 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_87721 hd
      subst q
      change (11 : ZMod 54649305791)^622990 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_62299 hd
      subst q
      change (11 : ZMod 54649305791)^877210 ≠ 1
      reduce_mod_char; decide

theorem prime_57544740581 : Nat.Prime 57544740581 := by
  apply lucas_primality 57544740581 (2 : ZMod 57544740581)
  · change (2 : ZMod 57544740581)^57544740580 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 57544740581-1 = 2^2 * 5^1 * 17^1 * 331^1 * 511327^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 57544740581)^28772370290 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (2 : ZMod 57544740581)^11508948116 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_17 hd
      subst q
      change (2 : ZMod 57544740581)^3384984740 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_331 hd
      subst q
      change (2 : ZMod 57544740581)^173851180 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_511327 hd
      subst q
      change (2 : ZMod 57544740581)^112540 ≠ 1
      reduce_mod_char; decide

theorem prime_65921282113 : Nat.Prime 65921282113 := by
  apply lucas_primality 65921282113 (5 : ZMod 65921282113)
  · change (5 : ZMod 65921282113)^65921282112 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 65921282113-1 = 2^6 * 3^1 * 7^2 * 331^1 * 21169^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 65921282113)^32960641056 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (5 : ZMod 65921282113)^21973760704 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (5 : ZMod 65921282113)^9417326016 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_331 hd
      subst q
      change (5 : ZMod 65921282113)^199157952 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_21169 hd
      subst q
      change (5 : ZMod 65921282113)^3114048 ≠ 1
      reduce_mod_char; decide

theorem prime_96876305011 : Nat.Prime 96876305011 := by
  apply lucas_primality 96876305011 (2 : ZMod 96876305011)
  · change (2 : ZMod 96876305011)^96876305010 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 96876305011-1 = 2^1 * 3^2 * 5^1 * 991^1 * 1086179^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 96876305011)^48438152505 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (2 : ZMod 96876305011)^32292101670 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (2 : ZMod 96876305011)^19375261002 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_991 hd
      subst q
      change (2 : ZMod 96876305011)^97756110 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1086179 hd
      subst q
      change (2 : ZMod 96876305011)^89190 ≠ 1
      reduce_mod_char; decide

theorem prime_96903762511 : Nat.Prime 96903762511 := by
  apply lucas_primality 96903762511 (3 : ZMod 96903762511)
  · change (3 : ZMod 96903762511)^96903762510 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 96903762511-1 = 2^1 * 3^1 * 5^1 * 3230125417^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 96903762511)^48451881255 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (3 : ZMod 96903762511)^32301254170 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (3 : ZMod 96903762511)^19380752502 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3230125417 hd
      subst q
      change (3 : ZMod 96903762511)^30 ≠ 1
      reduce_mod_char; decide

theorem prime_103936999633 : Nat.Prime 103936999633 := by
  apply lucas_primality 103936999633 (5 : ZMod 103936999633)
  · change (5 : ZMod 103936999633)^103936999632 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 103936999633-1 = 2^4 * 3^1 * 23^1 * 251^1 * 375083^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 103936999633)^51968499816 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (5 : ZMod 103936999633)^34645666544 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_23 hd
      subst q
      change (5 : ZMod 103936999633)^4518999984 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_251 hd
      subst q
      change (5 : ZMod 103936999633)^414091632 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_375083 hd
      subst q
      change (5 : ZMod 103936999633)^277104 ≠ 1
      reduce_mod_char; decide

theorem prime_119974418611 : Nat.Prime 119974418611 := by
  apply lucas_primality 119974418611 (10 : ZMod 119974418611)
  · change (10 : ZMod 119974418611)^119974418610 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 119974418611-1 = 2^1 * 3^1 * 5^1 * 23^1 * 173875969^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (10 : ZMod 119974418611)^59987209305 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (10 : ZMod 119974418611)^39991472870 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (10 : ZMod 119974418611)^23994883722 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_23 hd
      subst q
      change (10 : ZMod 119974418611)^5216279070 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_173875969 hd
      subst q
      change (10 : ZMod 119974418611)^690 ≠ 1
      reduce_mod_char; decide

theorem prime_136670584361 : Nat.Prime 136670584361 := by
  apply lucas_primality 136670584361 (6 : ZMod 136670584361)
  · change (6 : ZMod 136670584361)^136670584360 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 136670584361-1 = 2^3 * 5^1 * 23^1 * 148554983^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (6 : ZMod 136670584361)^68335292180 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (6 : ZMod 136670584361)^27334116872 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_23 hd
      subst q
      change (6 : ZMod 136670584361)^5942199320 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_148554983 hd
      subst q
      change (6 : ZMod 136670584361)^920 ≠ 1
      reduce_mod_char; decide

theorem prime_149743185983 : Nat.Prime 149743185983 := by
  apply lucas_primality 149743185983 (5 : ZMod 149743185983)
  · change (5 : ZMod 149743185983)^149743185982 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 149743185983-1 = 2^1 * 13^1 * 43^1 * 1667^1 * 80347^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 149743185983)^74871592991 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_13 hd
      subst q
      change (5 : ZMod 149743185983)^11518706614 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_43 hd
      subst q
      change (5 : ZMod 149743185983)^3482399674 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1667 hd
      subst q
      change (5 : ZMod 149743185983)^89827946 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_80347 hd
      subst q
      change (5 : ZMod 149743185983)^1863706 ≠ 1
      reduce_mod_char; decide

theorem prime_151544319221 : Nat.Prime 151544319221 := by
  apply lucas_primality 151544319221 (2 : ZMod 151544319221)
  · change (2 : ZMod 151544319221)^151544319220 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 151544319221-1 = 2^2 * 5^1 * 7^1 * 29^1 * 37326187^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 151544319221)^75772159610 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (2 : ZMod 151544319221)^30308863844 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (2 : ZMod 151544319221)^21649188460 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_29 hd
      subst q
      change (2 : ZMod 151544319221)^5225666180 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_37326187 hd
      subst q
      change (2 : ZMod 151544319221)^4060 ≠ 1
      reduce_mod_char; decide

theorem prime_153237199637 : Nat.Prime 153237199637 := by
  apply lucas_primality 153237199637 (2 : ZMod 153237199637)
  · change (2 : ZMod 153237199637)^153237199636 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 153237199637-1 = 2^2 * 757^1 * 50606737^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 153237199637)^76618599818 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_757 hd
      subst q
      change (2 : ZMod 153237199637)^202426948 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_50606737 hd
      subst q
      change (2 : ZMod 153237199637)^3028 ≠ 1
      reduce_mod_char; decide

theorem prime_155915159971 : Nat.Prime 155915159971 := by
  apply lucas_primality 155915159971 (15 : ZMod 155915159971)
  · change (15 : ZMod 155915159971)^155915159970 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 155915159971-1 = 2^1 * 3^1 * 5^1 * 59^1 * 89^1 * 989749^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (15 : ZMod 155915159971)^77957579985 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (15 : ZMod 155915159971)^51971719990 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (15 : ZMod 155915159971)^31183031994 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_59 hd
      subst q
      change (15 : ZMod 155915159971)^2642629830 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_89 hd
      subst q
      change (15 : ZMod 155915159971)^1751855730 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_989749 hd
      subst q
      change (15 : ZMod 155915159971)^157530 ≠ 1
      reduce_mod_char; decide

theorem prime_202761668651 : Nat.Prime 202761668651 := by
  apply lucas_primality 202761668651 (2 : ZMod 202761668651)
  · change (2 : ZMod 202761668651)^202761668650 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 202761668651-1 = 2^1 * 5^2 * 71^1 * 113^1 * 269^1 * 1879^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 202761668651)^101380834325 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (2 : ZMod 202761668651)^40552333730 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_71 hd
      subst q
      change (2 : ZMod 202761668651)^2855798150 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_113 hd
      subst q
      change (2 : ZMod 202761668651)^1794351050 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_269 hd
      subst q
      change (2 : ZMod 202761668651)^753760850 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1879 hd
      subst q
      change (2 : ZMod 202761668651)^107909350 ≠ 1
      reduce_mod_char; decide

theorem prime_245253273007 : Nat.Prime 245253273007 := by
  apply lucas_primality 245253273007 (6 : ZMod 245253273007)
  · change (6 : ZMod 245253273007)^245253273006 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 245253273007-1 = 2^1 * 3^1 * 7^1 * 17^1 * 29^1 * 37^1 * 157^1 * 2039^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (6 : ZMod 245253273007)^122626636503 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (6 : ZMod 245253273007)^81751091002 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (6 : ZMod 245253273007)^35036181858 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_17 hd
      subst q
      change (6 : ZMod 245253273007)^14426663118 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_29 hd
      subst q
      change (6 : ZMod 245253273007)^8457009414 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_37 hd
      subst q
      change (6 : ZMod 245253273007)^6628466838 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_157 hd
      subst q
      change (6 : ZMod 245253273007)^1562122758 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2039 hd
      subst q
      change (6 : ZMod 245253273007)^120281154 ≠ 1
      reduce_mod_char; decide

theorem prime_352327811053 : Nat.Prime 352327811053 := by
  apply lucas_primality 352327811053 (6 : ZMod 352327811053)
  · change (6 : ZMod 352327811053)^352327811052 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 352327811053-1 = 2^2 * 3^1 * 7^1 * 17^1 * 181^1 * 1363139^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (6 : ZMod 352327811053)^176163905526 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (6 : ZMod 352327811053)^117442603684 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (6 : ZMod 352327811053)^50332544436 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_17 hd
      subst q
      change (6 : ZMod 352327811053)^20725165356 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_181 hd
      subst q
      change (6 : ZMod 352327811053)^1946562492 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1363139 hd
      subst q
      change (6 : ZMod 352327811053)^258468 ≠ 1
      reduce_mod_char; decide

theorem prime_378303935743 : Nat.Prime 378303935743 := by
  apply lucas_primality 378303935743 (3 : ZMod 378303935743)
  · change (3 : ZMod 378303935743)^378303935742 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 378303935743-1 = 2^1 * 3^2 * 41^1 * 653^1 * 785003^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 378303935743)^189151967871 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (3 : ZMod 378303935743)^126101311914 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_41 hd
      subst q
      change (3 : ZMod 378303935743)^9226925262 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_653 hd
      subst q
      change (3 : ZMod 378303935743)^579332214 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_785003 hd
      subst q
      change (3 : ZMod 378303935743)^481914 ≠ 1
      reduce_mod_char; decide

theorem prime_497882846753 : Nat.Prime 497882846753 := by
  apply lucas_primality 497882846753 (3 : ZMod 497882846753)
  · change (3 : ZMod 497882846753)^497882846752 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 497882846753-1 = 2^5 * 31^1 * 127^1 * 631^1 * 6263^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 497882846753)^248941423376 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_31 hd
      subst q
      change (3 : ZMod 497882846753)^16060736992 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_127 hd
      subst q
      change (3 : ZMod 497882846753)^3920337376 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_631 hd
      subst q
      change (3 : ZMod 497882846753)^789037792 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_6263 hd
      subst q
      change (3 : ZMod 497882846753)^79495904 ≠ 1
      reduce_mod_char; decide

theorem prime_581665803791 : Nat.Prime 581665803791 := by
  apply lucas_primality 581665803791 (7 : ZMod 581665803791)
  · change (7 : ZMod 581665803791)^581665803790 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 581665803791-1 = 2^1 * 5^1 * 29^1 * 919^1 * 2182529^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (7 : ZMod 581665803791)^290832901895 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (7 : ZMod 581665803791)^116333160758 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_29 hd
      subst q
      change (7 : ZMod 581665803791)^20057441510 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_919 hd
      subst q
      change (7 : ZMod 581665803791)^632933410 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2182529 hd
      subst q
      change (7 : ZMod 581665803791)^266510 ≠ 1
      reduce_mod_char; decide

theorem prime_626788156349 : Nat.Prime 626788156349 := by
  apply lucas_primality 626788156349 (2 : ZMod 626788156349)
  · change (2 : ZMod 626788156349)^626788156348 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 626788156349-1 = 2^2 * 179^1 * 1061^1 * 825073^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 626788156349)^313394078174 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_179 hd
      subst q
      change (2 : ZMod 626788156349)^3501609812 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1061 hd
      subst q
      change (2 : ZMod 626788156349)^590752268 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_825073 hd
      subst q
      change (2 : ZMod 626788156349)^759676 ≠ 1
      reduce_mod_char; decide

theorem prime_660766909391 : Nat.Prime 660766909391 := by
  apply lucas_primality 660766909391 (21 : ZMod 660766909391)
  · change (21 : ZMod 660766909391)^660766909390 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 660766909391-1 = 2^1 * 5^1 * 7^1 * 9439527277^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (21 : ZMod 660766909391)^330383454695 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (21 : ZMod 660766909391)^132153381878 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (21 : ZMod 660766909391)^94395272770 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_9439527277 hd
      subst q
      change (21 : ZMod 660766909391)^70 ≠ 1
      reduce_mod_char; decide

theorem prime_744530956639 : Nat.Prime 744530956639 := by
  apply lucas_primality 744530956639 (3 : ZMod 744530956639)
  · change (3 : ZMod 744530956639)^744530956638 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 744530956639-1 = 2^1 * 3^1 * 7^1 * 17726927539^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 744530956639)^372265478319 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (3 : ZMod 744530956639)^248176985546 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (3 : ZMod 744530956639)^106361565234 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_17726927539 hd
      subst q
      change (3 : ZMod 744530956639)^42 ≠ 1
      reduce_mod_char; decide

theorem prime_1054740513809 : Nat.Prime 1054740513809 := by
  apply lucas_primality 1054740513809 (3 : ZMod 1054740513809)
  · change (3 : ZMod 1054740513809)^1054740513808 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 1054740513809-1 = 2^4 * 65921282113^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 1054740513809)^527370256904 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_65921282113 hd
      subst q
      change (3 : ZMod 1054740513809)^16 ≠ 1
      reduce_mod_char; decide

theorem prime_1299557924911 : Nat.Prime 1299557924911 := by
  apply lucas_primality 1299557924911 (7 : ZMod 1299557924911)
  · change (7 : ZMod 1299557924911)^1299557924910 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 1299557924911-1 = 2^1 * 3^2 * 5^1 * 7^1 * 2062790357^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (7 : ZMod 1299557924911)^649778962455 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (7 : ZMod 1299557924911)^433185974970 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (7 : ZMod 1299557924911)^259911584982 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (7 : ZMod 1299557924911)^185651132130 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2062790357 hd
      subst q
      change (7 : ZMod 1299557924911)^630 ≠ 1
      reduce_mod_char; decide

theorem prime_1313533017521 : Nat.Prime 1313533017521 := by
  apply lucas_primality 1313533017521 (3 : ZMod 1313533017521)
  · change (3 : ZMod 1313533017521)^1313533017520 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 1313533017521-1 = 2^4 * 5^1 * 53^1 * 373^1 * 830551^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 1313533017521)^656766508760 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (3 : ZMod 1313533017521)^262706603504 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_53 hd
      subst q
      change (3 : ZMod 1313533017521)^24783641840 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_373 hd
      subst q
      change (3 : ZMod 1313533017521)^3521536240 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_830551 hd
      subst q
      change (3 : ZMod 1313533017521)^1581520 ≠ 1
      reduce_mod_char; decide

theorem prime_1613288955359 : Nat.Prime 1613288955359 := by
  apply lucas_primality 1613288955359 (7 : ZMod 1613288955359)
  · change (7 : ZMod 1613288955359)^1613288955358 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 1613288955359-1 = 2^1 * 1129^1 * 12653^1 * 56467^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (7 : ZMod 1613288955359)^806644477679 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1129 hd
      subst q
      change (7 : ZMod 1613288955359)^1428953902 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_12653 hd
      subst q
      change (7 : ZMod 1613288955359)^127502486 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_56467 hd
      subst q
      change (7 : ZMod 1613288955359)^28570474 ≠ 1
      reduce_mod_char; decide

theorem prime_1888013879107 : Nat.Prime 1888013879107 := by
  apply lucas_primality 1888013879107 (2 : ZMod 1888013879107)
  · change (2 : ZMod 1888013879107)^1888013879106 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 1888013879107-1 = 2^1 * 3^1 * 37^1 * 8504567023^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 1888013879107)^944006939553 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (2 : ZMod 1888013879107)^629337959702 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_37 hd
      subst q
      change (2 : ZMod 1888013879107)^51027402138 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_8504567023 hd
      subst q
      change (2 : ZMod 1888013879107)^222 ≠ 1
      reduce_mod_char; decide

theorem prime_2964951350897 : Nat.Prime 2964951350897 := by
  apply lucas_primality 2964951350897 (3 : ZMod 2964951350897)
  · change (3 : ZMod 2964951350897)^2964951350896 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 2964951350897-1 = 2^4 * 491^1 * 377412341^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 2964951350897)^1482475675448 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_491 hd
      subst q
      change (3 : ZMod 2964951350897)^6038597456 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_377412341 hd
      subst q
      change (3 : ZMod 2964951350897)^7856 ≠ 1
      reduce_mod_char; decide

theorem prime_3159309742349 : Nat.Prime 3159309742349 := by
  apply lucas_primality 3159309742349 (2 : ZMod 3159309742349)
  · change (2 : ZMod 3159309742349)^3159309742348 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 3159309742349-1 = 2^2 * 229^1 * 541^1 * 6375283^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 3159309742349)^1579654871174 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_229 hd
      subst q
      change (2 : ZMod 3159309742349)^13796112412 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_541 hd
      subst q
      change (2 : ZMod 3159309742349)^5839759228 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_6375283 hd
      subst q
      change (2 : ZMod 3159309742349)^495556 ≠ 1
      reduce_mod_char; decide

theorem prime_3275177337689 : Nat.Prime 3275177337689 := by
  apply lucas_primality 3275177337689 (3 : ZMod 3275177337689)
  · change (3 : ZMod 3275177337689)^3275177337688 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 3275177337689-1 = 2^3 * 37^1 * 9283^1 * 1191941^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 3275177337689)^1637588668844 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_37 hd
      subst q
      change (3 : ZMod 3275177337689)^88518306424 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_9283 hd
      subst q
      change (3 : ZMod 3275177337689)^352814536 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1191941 hd
      subst q
      change (3 : ZMod 3275177337689)^2747768 ≠ 1
      reduce_mod_char; decide

theorem prime_3833045286481 : Nat.Prime 3833045286481 := by
  apply lucas_primality 3833045286481 (7 : ZMod 3833045286481)
  · change (7 : ZMod 3833045286481)^3833045286480 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 3833045286481-1 = 2^4 * 3^3 * 5^1 * 1774558003^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (7 : ZMod 3833045286481)^1916522643240 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (7 : ZMod 3833045286481)^1277681762160 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (7 : ZMod 3833045286481)^766609057296 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1774558003 hd
      subst q
      change (7 : ZMod 3833045286481)^2160 ≠ 1
      reduce_mod_char; decide

theorem prime_3942739336643 : Nat.Prime 3942739336643 := by
  apply lucas_primality 3942739336643 (2 : ZMod 3942739336643)
  · change (2 : ZMod 3942739336643)^3942739336642 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 3942739336643-1 = 2^1 * 83^1 * 23751441787^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 3942739336643)^1971369668321 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_83 hd
      subst q
      change (2 : ZMod 3942739336643)^47502883574 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_23751441787 hd
      subst q
      change (2 : ZMod 3942739336643)^166 ≠ 1
      reduce_mod_char; decide

theorem prime_4460580654097 : Nat.Prime 4460580654097 := by
  apply lucas_primality 4460580654097 (15 : ZMod 4460580654097)
  · change (15 : ZMod 4460580654097)^4460580654096 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 4460580654097-1 = 2^4 * 3^1 * 7^1 * 97^1 * 136861213^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (15 : ZMod 4460580654097)^2230290327048 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (15 : ZMod 4460580654097)^1486860218032 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (15 : ZMod 4460580654097)^637225807728 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_97 hd
      subst q
      change (15 : ZMod 4460580654097)^45985367568 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_136861213 hd
      subst q
      change (15 : ZMod 4460580654097)^32592 ≠ 1
      reduce_mod_char; decide

theorem prime_4501287571309 : Nat.Prime 4501287571309 := by
  apply lucas_primality 4501287571309 (2 : ZMod 4501287571309)
  · change (2 : ZMod 4501287571309)^4501287571308 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 4501287571309-1 = 2^2 * 3^1 * 11^1 * 1549^1 * 22014631^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 4501287571309)^2250643785654 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (2 : ZMod 4501287571309)^1500429190436 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_11 hd
      subst q
      change (2 : ZMod 4501287571309)^409207961028 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1549 hd
      subst q
      change (2 : ZMod 4501287571309)^2905931292 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_22014631 hd
      subst q
      change (2 : ZMod 4501287571309)^204468 ≠ 1
      reduce_mod_char; decide

theorem prime_4530330652807 : Nat.Prime 4530330652807 := by
  apply lucas_primality 4530330652807 (3 : ZMod 4530330652807)
  · change (3 : ZMod 4530330652807)^4530330652806 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 4530330652807-1 = 2^1 * 3^3 * 7^1 * 11985001727^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 4530330652807)^2265165326403 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (3 : ZMod 4530330652807)^1510110217602 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (3 : ZMod 4530330652807)^647190093258 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_11985001727 hd
      subst q
      change (3 : ZMod 4530330652807)^378 ≠ 1
      reduce_mod_char; decide

theorem prime_6146772686141 : Nat.Prime 6146772686141 := by
  apply lucas_primality 6146772686141 (2 : ZMod 6146772686141)
  · change (2 : ZMod 6146772686141)^6146772686140 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 6146772686141-1 = 2^2 * 5^1 * 96769^1 * 3176003^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 6146772686141)^3073386343070 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (2 : ZMod 6146772686141)^1229354537228 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_96769 hd
      subst q
      change (2 : ZMod 6146772686141)^63520060 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3176003 hd
      subst q
      change (2 : ZMod 6146772686141)^1935380 ≠ 1
      reduce_mod_char; decide

theorem prime_6318619484699 : Nat.Prime 6318619484699 := by
  apply lucas_primality 6318619484699 (2 : ZMod 6318619484699)
  · change (2 : ZMod 6318619484699)^6318619484698 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 6318619484699-1 = 2^1 * 3159309742349^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 6318619484699)^3159309742349 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3159309742349 hd
      subst q
      change (2 : ZMod 6318619484699)^2 ≠ 1
      reduce_mod_char; decide

theorem prime_7215927819323 : Nat.Prime 7215927819323 := by
  apply lucas_primality 7215927819323 (2 : ZMod 7215927819323)
  · change (2 : ZMod 7215927819323)^7215927819322 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 7215927819323-1 = 2^1 * 29^1 * 127^1 * 179^1 * 467^1 * 11719^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 7215927819323)^3607963909661 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_29 hd
      subst q
      change (2 : ZMod 7215927819323)^248825097218 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_127 hd
      subst q
      change (2 : ZMod 7215927819323)^56818329286 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_179 hd
      subst q
      change (2 : ZMod 7215927819323)^40312445918 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_467 hd
      subst q
      change (2 : ZMod 7215927819323)^15451665566 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_11719 hd
      subst q
      change (2 : ZMod 7215927819323)^615746038 ≠ 1
      reduce_mod_char; decide

theorem prime_7900067514247 : Nat.Prime 7900067514247 := by
  apply lucas_primality 7900067514247 (3 : ZMod 7900067514247)
  · change (3 : ZMod 7900067514247)^7900067514246 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 7900067514247-1 = 2^1 * 3^1 * 59^1 * 4027^1 * 5541737^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 7900067514247)^3950033757123 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (3 : ZMod 7900067514247)^2633355838082 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_59 hd
      subst q
      change (3 : ZMod 7900067514247)^133899449394 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_4027 hd
      subst q
      change (3 : ZMod 7900067514247)^1961774898 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5541737 hd
      subst q
      change (3 : ZMod 7900067514247)^1425558 ≠ 1
      reduce_mod_char; decide

theorem prime_8395468570921 : Nat.Prime 8395468570921 := by
  apply lucas_primality 8395468570921 (7 : ZMod 8395468570921)
  · change (7 : ZMod 8395468570921)^8395468570920 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 8395468570921-1 = 2^3 * 3^1 * 5^1 * 41^1 * 467^1 * 1429^1 * 2557^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (7 : ZMod 8395468570921)^4197734285460 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (7 : ZMod 8395468570921)^2798489523640 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (7 : ZMod 8395468570921)^1679093714184 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_41 hd
      subst q
      change (7 : ZMod 8395468570921)^204767526120 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_467 hd
      subst q
      change (7 : ZMod 8395468570921)^17977448760 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1429 hd
      subst q
      change (7 : ZMod 8395468570921)^5875065480 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2557 hd
      subst q
      change (7 : ZMod 8395468570921)^3283327560 ≠ 1
      reduce_mod_char; decide

theorem prime_10903247952587 : Nat.Prime 10903247952587 := by
  apply lucas_primality 10903247952587 (2 : ZMod 10903247952587)
  · change (2 : ZMod 10903247952587)^10903247952586 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 10903247952587-1 = 2^1 * 11^1 * 190793^1 * 2597591^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 10903247952587)^5451623976293 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_11 hd
      subst q
      change (2 : ZMod 10903247952587)^991204359326 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_190793 hd
      subst q
      change (2 : ZMod 10903247952587)^57147002 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2597591 hd
      subst q
      change (2 : ZMod 10903247952587)^4197446 ≠ 1
      reduce_mod_char; decide

theorem prime_14339101755689 : Nat.Prime 14339101755689 := by
  apply lucas_primality 14339101755689 (3 : ZMod 14339101755689)
  · change (3 : ZMod 14339101755689)^14339101755688 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 14339101755689-1 = 2^3 * 17^1 * 227^1 * 229^1 * 883^1 * 2297^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 14339101755689)^7169550877844 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_17 hd
      subst q
      change (3 : ZMod 14339101755689)^843476573864 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_227 hd
      subst q
      change (3 : ZMod 14339101755689)^63167849144 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_229 hd
      subst q
      change (3 : ZMod 14339101755689)^62616164872 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_883 hd
      subst q
      change (3 : ZMod 14339101755689)^16239073336 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2297 hd
      subst q
      change (3 : ZMod 14339101755689)^6242534504 ≠ 1
      reduce_mod_char; decide

theorem prime_19407052054381 : Nat.Prime 19407052054381 := by
  apply lucas_primality 19407052054381 (6 : ZMod 19407052054381)
  · change (6 : ZMod 19407052054381)^19407052054380 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 19407052054381-1 = 2^2 * 3^1 * 5^1 * 179^1 * 359^1 * 5033393^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (6 : ZMod 19407052054381)^9703526027190 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (6 : ZMod 19407052054381)^6469017351460 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (6 : ZMod 19407052054381)^3881410410876 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_179 hd
      subst q
      change (6 : ZMod 19407052054381)^108419285220 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_359 hd
      subst q
      change (6 : ZMod 19407052054381)^54058640820 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5033393 hd
      subst q
      change (6 : ZMod 19407052054381)^3855660 ≠ 1
      reduce_mod_char; decide

theorem prime_22306944255413 : Nat.Prime 22306944255413 := by
  apply lucas_primality 22306944255413 (2 : ZMod 22306944255413)
  · change (2 : ZMod 22306944255413)^22306944255412 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 22306944255413-1 = 2^2 * 101^1 * 5471^1 * 10092343^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 22306944255413)^11153472127706 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_101 hd
      subst q
      change (2 : ZMod 22306944255413)^220860834212 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5471 hd
      subst q
      change (2 : ZMod 22306944255413)^4077306572 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_10092343 hd
      subst q
      change (2 : ZMod 22306944255413)^2210284 ≠ 1
      reduce_mod_char; decide

theorem prime_26653020246257 : Nat.Prime 26653020246257 := by
  apply lucas_primality 26653020246257 (3 : ZMod 26653020246257)
  · change (3 : ZMod 26653020246257)^26653020246256 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 26653020246257-1 = 2^4 * 17^1 * 29^1 * 151^1 * 22377037^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 26653020246257)^13326510123128 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_17 hd
      subst q
      change (3 : ZMod 26653020246257)^1567824720368 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_29 hd
      subst q
      change (3 : ZMod 26653020246257)^919069663664 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_151 hd
      subst q
      change (3 : ZMod 26653020246257)^176510067856 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_22377037 hd
      subst q
      change (3 : ZMod 26653020246257)^1191088 ≠ 1
      reduce_mod_char; decide

theorem prime_27697095869299 : Nat.Prime 27697095869299 := by
  apply lucas_primality 27697095869299 (2 : ZMod 27697095869299)
  · change (2 : ZMod 27697095869299)^27697095869298 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 27697095869299-1 = 2^1 * 3^1 * 1601^1 * 2883312083^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 27697095869299)^13848547934649 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (2 : ZMod 27697095869299)^9232365289766 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1601 hd
      subst q
      change (2 : ZMod 27697095869299)^17299872498 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2883312083 hd
      subst q
      change (2 : ZMod 27697095869299)^9606 ≠ 1
      reduce_mod_char; decide

theorem prime_33880216498103 : Nat.Prime 33880216498103 := by
  apply lucas_primality 33880216498103 (5 : ZMod 33880216498103)
  · change (5 : ZMod 33880216498103)^33880216498102 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 33880216498103-1 = 2^1 * 13^1 * 67^1 * 19449033581^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 33880216498103)^16940108249051 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_13 hd
      subst q
      change (5 : ZMod 33880216498103)^2606170499854 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_67 hd
      subst q
      change (5 : ZMod 33880216498103)^505674873106 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_19449033581 hd
      subst q
      change (5 : ZMod 33880216498103)^1742 ≠ 1
      reduce_mod_char; decide

theorem prime_34263680287247 : Nat.Prime 34263680287247 := by
  apply lucas_primality 34263680287247 (5 : ZMod 34263680287247)
  · change (5 : ZMod 34263680287247)^34263680287246 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 34263680287247-1 = 2^1 * 31^1 * 43^1 * 10093^1 * 1273367^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 34263680287247)^17131840143623 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_31 hd
      subst q
      change (5 : ZMod 34263680287247)^1105280009266 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_43 hd
      subst q
      change (5 : ZMod 34263680287247)^796829774122 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_10093 hd
      subst q
      change (5 : ZMod 34263680287247)^3394796422 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1273367 hd
      subst q
      change (5 : ZMod 34263680287247)^26907938 ≠ 1
      reduce_mod_char; decide

theorem prime_42090321931421 : Nat.Prime 42090321931421 := by
  apply lucas_primality 42090321931421 (10 : ZMod 42090321931421)
  · change (10 : ZMod 42090321931421)^42090321931420 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 42090321931421-1 = 2^2 * 5^1 * 7^1 * 7873^1 * 38186861^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (10 : ZMod 42090321931421)^21045160965710 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (10 : ZMod 42090321931421)^8418064386284 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (10 : ZMod 42090321931421)^6012903133060 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7873 hd
      subst q
      change (10 : ZMod 42090321931421)^5346160540 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_38186861 hd
      subst q
      change (10 : ZMod 42090321931421)^1102220 ≠ 1
      reduce_mod_char; decide

theorem prime_61425239322203 : Nat.Prime 61425239322203 := by
  apply lucas_primality 61425239322203 (2 : ZMod 61425239322203)
  · change (2 : ZMod 61425239322203)^61425239322202 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 61425239322203-1 = 2^1 * 7^2 * 626788156349^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 61425239322203)^30712619661101 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (2 : ZMod 61425239322203)^8775034188886 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_626788156349 hd
      subst q
      change (2 : ZMod 61425239322203)^98 ≠ 1
      reduce_mod_char; decide

theorem prime_63912152142493 : Nat.Prime 63912152142493 := by
  apply lucas_primality 63912152142493 (6 : ZMod 63912152142493)
  · change (6 : ZMod 63912152142493)^63912152142492 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 63912152142493-1 = 2^2 * 3^1 * 197^1 * 27035597353^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (6 : ZMod 63912152142493)^31956076071246 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (6 : ZMod 63912152142493)^21304050714164 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_197 hd
      subst q
      change (6 : ZMod 63912152142493)^324427168236 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_27035597353 hd
      subst q
      change (6 : ZMod 63912152142493)^2364 ≠ 1
      reduce_mod_char; decide

theorem prime_72485290444913 : Nat.Prime 72485290444913 := by
  apply lucas_primality 72485290444913 (3 : ZMod 72485290444913)
  · change (3 : ZMod 72485290444913)^72485290444912 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 72485290444913-1 = 2^4 * 4530330652807^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 72485290444913)^36242645222456 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_4530330652807 hd
      subst q
      change (3 : ZMod 72485290444913)^16 ≠ 1
      reduce_mod_char; decide

theorem prime_83933627089561 : Nat.Prime 83933627089561 := by
  apply lucas_primality 83933627089561 (23 : ZMod 83933627089561)
  · change (23 : ZMod 83933627089561)^83933627089560 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 83933627089561-1 = 2^3 * 3^1 * 5^1 * 183151^1 * 3818963^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (23 : ZMod 83933627089561)^41966813544780 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (23 : ZMod 83933627089561)^27977875696520 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (23 : ZMod 83933627089561)^16786725417912 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_183151 hd
      subst q
      change (23 : ZMod 83933627089561)^458275560 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3818963 hd
      subst q
      change (23 : ZMod 83933627089561)^21978120 ≠ 1
      reduce_mod_char; decide

theorem prime_110111993412767 : Nat.Prime 110111993412767 := by
  apply lucas_primality 110111993412767 (5 : ZMod 110111993412767)
  · change (5 : ZMod 110111993412767)^110111993412766 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 110111993412767-1 = 2^1 * 113^1 * 1861^1 * 261806131^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 110111993412767)^55055996706383 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_113 hd
      subst q
      change (5 : ZMod 110111993412767)^974442419582 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1861 hd
      subst q
      change (5 : ZMod 110111993412767)^59168185606 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_261806131 hd
      subst q
      change (5 : ZMod 110111993412767)^420586 ≠ 1
      reduce_mod_char; decide

theorem prime_113855175551899 : Nat.Prime 113855175551899 := by
  apply lucas_primality 113855175551899 (10 : ZMod 113855175551899)
  · change (10 : ZMod 113855175551899)^113855175551898 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 113855175551899-1 = 2^1 * 3^5 * 11^1 * 21297264413^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (10 : ZMod 113855175551899)^56927587775949 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (10 : ZMod 113855175551899)^37951725183966 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_11 hd
      subst q
      change (10 : ZMod 113855175551899)^10350470504718 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_21297264413 hd
      subst q
      change (10 : ZMod 113855175551899)^5346 ≠ 1
      reduce_mod_char; decide

theorem prime_115591165866791 : Nat.Prime 115591165866791 := by
  apply lucas_primality 115591165866791 (23 : ZMod 115591165866791)
  · change (23 : ZMod 115591165866791)^115591165866790 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 115591165866791-1 = 2^1 * 5^1 * 658279^1 * 17559601^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (23 : ZMod 115591165866791)^57795582933395 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (23 : ZMod 115591165866791)^23118233173358 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_658279 hd
      subst q
      change (23 : ZMod 115591165866791)^175596010 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_17559601 hd
      subst q
      change (23 : ZMod 115591165866791)^6582790 ≠ 1
      reduce_mod_char; decide

theorem prime_117033437386147 : Nat.Prime 117033437386147 := by
  apply lucas_primality 117033437386147 (2 : ZMod 117033437386147)
  · change (2 : ZMod 117033437386147)^117033437386146 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 117033437386147-1 = 2^1 * 3^1 * 557^1 * 35018981863^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 117033437386147)^58516718693073 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (2 : ZMod 117033437386147)^39011145795382 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_557 hd
      subst q
      change (2 : ZMod 117033437386147)^210113891178 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_35018981863 hd
      subst q
      change (2 : ZMod 117033437386147)^3342 ≠ 1
      reduce_mod_char; decide

theorem prime_178674574776743 : Nat.Prime 178674574776743 := by
  apply lucas_primality 178674574776743 (10 : ZMod 178674574776743)
  · change (10 : ZMod 178674574776743)^178674574776742 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 178674574776743-1 = 2^1 * 11^1 * 53^1 * 153237199637^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (10 : ZMod 178674574776743)^89337287388371 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_11 hd
      subst q
      change (10 : ZMod 178674574776743)^16243143161522 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_53 hd
      subst q
      change (10 : ZMod 178674574776743)^3371218392014 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_153237199637 hd
      subst q
      change (10 : ZMod 178674574776743)^1166 ≠ 1
      reduce_mod_char; decide

theorem prime_193566923461781 : Nat.Prime 193566923461781 := by
  apply lucas_primality 193566923461781 (3 : ZMod 193566923461781)
  · change (3 : ZMod 193566923461781)^193566923461780 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 193566923461781-1 = 2^2 * 5^1 * 11^2 * 37^1 * 709^1 * 3049073^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 193566923461781)^96783461730890 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (3 : ZMod 193566923461781)^38713384692356 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_11 hd
      subst q
      change (3 : ZMod 193566923461781)^17596993041980 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_37 hd
      subst q
      change (3 : ZMod 193566923461781)^5231538471940 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_709 hd
      subst q
      change (3 : ZMod 193566923461781)^273013996420 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3049073 hd
      subst q
      change (3 : ZMod 193566923461781)^63483860 ≠ 1
      reduce_mod_char; decide

theorem prime_194195595762271 : Nat.Prime 194195595762271 := by
  apply lucas_primality 194195595762271 (6 : ZMod 194195595762271)
  · change (6 : ZMod 194195595762271)^194195595762270 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 194195595762271-1 = 2^1 * 3^2 * 5^1 * 928063^1 * 2324981^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (6 : ZMod 194195595762271)^97097797881135 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (6 : ZMod 194195595762271)^64731865254090 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (6 : ZMod 194195595762271)^38839119152454 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_928063 hd
      subst q
      change (6 : ZMod 194195595762271)^209248290 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2324981 hd
      subst q
      change (6 : ZMod 194195595762271)^83525670 ≠ 1
      reduce_mod_char; decide

theorem prime_205582081723483 : Nat.Prime 205582081723483 := by
  apply lucas_primality 205582081723483 (2 : ZMod 205582081723483)
  · change (2 : ZMod 205582081723483)^205582081723482 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 205582081723483-1 = 2^1 * 3^1 * 34263680287247^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 205582081723483)^102791040861741 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (2 : ZMod 205582081723483)^68527360574494 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_34263680287247 hd
      subst q
      change (2 : ZMod 205582081723483)^6 ≠ 1
      reduce_mod_char; decide

theorem prime_251356819336213 : Nat.Prime 251356819336213 := by
  apply lucas_primality 251356819336213 (5 : ZMod 251356819336213)
  · change (5 : ZMod 251356819336213)^251356819336212 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 251356819336213-1 = 2^2 * 3^1 * 23^1 * 283^1 * 3218067539^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 251356819336213)^125678409668106 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (5 : ZMod 251356819336213)^83785606445404 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_23 hd
      subst q
      change (5 : ZMod 251356819336213)^10928557362444 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_283 hd
      subst q
      change (5 : ZMod 251356819336213)^888186640764 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3218067539 hd
      subst q
      change (5 : ZMod 251356819336213)^78108 ≠ 1
      reduce_mod_char; decide

theorem prime_251957238865823 : Nat.Prime 251957238865823 := by
  apply lucas_primality 251957238865823 (5 : ZMod 251957238865823)
  · change (5 : ZMod 251957238865823)^251957238865822 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 251957238865823-1 = 2^1 * 7^1 * 1693^1 * 5023^1 * 2116307^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 251957238865823)^125978619432911 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (5 : ZMod 251957238865823)^35993891266546 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1693 hd
      subst q
      change (5 : ZMod 251957238865823)^148822940854 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5023 hd
      subst q
      change (5 : ZMod 251957238865823)^50160708514 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2116307 hd
      subst q
      change (5 : ZMod 251957238865823)^119055146 ≠ 1
      reduce_mod_char; decide

theorem prime_288971199939739 : Nat.Prime 288971199939739 := by
  apply lucas_primality 288971199939739 (2 : ZMod 288971199939739)
  · change (2 : ZMod 288971199939739)^288971199939738 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 288971199939739-1 = 2^1 * 3^1 * 49477^1 * 973419299^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 288971199939739)^144485599969869 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (2 : ZMod 288971199939739)^96323733313246 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_49477 hd
      subst q
      change (2 : ZMod 288971199939739)^5840515794 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_973419299 hd
      subst q
      change (2 : ZMod 288971199939739)^296862 ≠ 1
      reduce_mod_char; decide

theorem prime_374675185994143 : Nat.Prime 374675185994143 := by
  apply lucas_primality 374675185994143 (3 : ZMod 374675185994143)
  · change (3 : ZMod 374675185994143)^374675185994142 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 374675185994143-1 = 2^1 * 3^1 * 11^1 * 29^1 * 1283^1 * 152576041^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 374675185994143)^187337592997071 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (3 : ZMod 374675185994143)^124891728664714 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_11 hd
      subst q
      change (3 : ZMod 374675185994143)^34061380544922 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_29 hd
      subst q
      change (3 : ZMod 374675185994143)^12919833999798 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1283 hd
      subst q
      change (3 : ZMod 374675185994143)^292030542474 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_152576041 hd
      subst q
      change (3 : ZMod 374675185994143)^2455662 ≠ 1
      reduce_mod_char; decide

theorem prime_454322717367587 : Nat.Prime 454322717367587 := by
  apply lucas_primality 454322717367587 (2 : ZMod 454322717367587)
  · change (2 : ZMod 454322717367587)^454322717367586 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 454322717367587-1 = 2^1 * 1171^1 * 527447^1 * 367789^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 454322717367587)^227161358683793 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1171 hd
      subst q
      change (2 : ZMod 454322717367587)^387978409366 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_527447 hd
      subst q
      change (2 : ZMod 454322717367587)^861361838 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_367789 hd
      subst q
      change (2 : ZMod 454322717367587)^1235280874 ≠ 1
      reduce_mod_char; decide

theorem prime_528751583251687 : Nat.Prime 528751583251687 := by
  apply lucas_primality 528751583251687 (3 : ZMod 528751583251687)
  · change (3 : ZMod 528751583251687)^528751583251686 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 528751583251687-1 = 2^1 * 3^2 * 59^1 * 497882846753^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 528751583251687)^264375791625843 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (3 : ZMod 528751583251687)^176250527750562 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_59 hd
      subst q
      change (3 : ZMod 528751583251687)^8961891241554 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_497882846753 hd
      subst q
      change (3 : ZMod 528751583251687)^1062 ≠ 1
      reduce_mod_char; decide

theorem prime_543090613832917 : Nat.Prime 543090613832917 := by
  apply lucas_primality 543090613832917 (2 : ZMod 543090613832917)
  · change (2 : ZMod 543090613832917)^543090613832916 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 543090613832917-1 = 2^2 * 3^1 * 5003^1 * 96763^1 * 93487^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 543090613832917)^271545306916458 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (2 : ZMod 543090613832917)^181030204610972 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5003 hd
      subst q
      change (2 : ZMod 543090613832917)^108552990972 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_96763 hd
      subst q
      change (2 : ZMod 543090613832917)^5612585532 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_93487 hd
      subst q
      change (2 : ZMod 543090613832917)^5809263468 ≠ 1
      reduce_mod_char; decide

theorem prime_959378781044249 : Nat.Prime 959378781044249 := by
  apply lucas_primality 959378781044249 (3 : ZMod 959378781044249)
  · change (3 : ZMod 959378781044249)^959378781044248 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 959378781044249-1 = 2^3 * 317^1 * 378303935743^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 959378781044249)^479689390522124 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_317 hd
      subst q
      change (3 : ZMod 959378781044249)^3026431485944 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_378303935743 hd
      subst q
      change (3 : ZMod 959378781044249)^2536 ≠ 1
      reduce_mod_char; decide

theorem prime_1392568748488279 : Nat.Prime 1392568748488279 := by
  apply lucas_primality 1392568748488279 (6 : ZMod 1392568748488279)
  · change (6 : ZMod 1392568748488279)^1392568748488278 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 1392568748488279-1 = 2^1 * 3^2 * 7664407^1 * 10094053^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (6 : ZMod 1392568748488279)^696284374244139 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (6 : ZMod 1392568748488279)^464189582829426 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7664407 hd
      subst q
      change (6 : ZMod 1392568748488279)^181692954 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_10094053 hd
      subst q
      change (6 : ZMod 1392568748488279)^137959326 ≠ 1
      reduce_mod_char; decide

theorem prime_1880216068390787 : Nat.Prime 1880216068390787 := by
  apply lucas_primality 1880216068390787 (5 : ZMod 1880216068390787)
  · change (5 : ZMod 1880216068390787)^1880216068390786 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 1880216068390787-1 = 2^1 * 7^1 * 17^1 * 7900067514247^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 1880216068390787)^940108034195393 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (5 : ZMod 1880216068390787)^268602295484398 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_17 hd
      subst q
      change (5 : ZMod 1880216068390787)^110600945199458 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7900067514247 hd
      subst q
      change (5 : ZMod 1880216068390787)^238 ≠ 1
      reduce_mod_char; decide

theorem prime_2032812989886181 : Nat.Prime 2032812989886181 := by
  apply lucas_primality 2032812989886181 (7 : ZMod 2032812989886181)
  · change (7 : ZMod 2032812989886181)^2032812989886180 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 2032812989886181-1 = 2^2 * 3^1 * 5^1 * 33880216498103^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (7 : ZMod 2032812989886181)^1016406494943090 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (7 : ZMod 2032812989886181)^677604329962060 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (7 : ZMod 2032812989886181)^406562597977236 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_33880216498103 hd
      subst q
      change (7 : ZMod 2032812989886181)^60 ≠ 1
      reduce_mod_char; decide

theorem prime_2779967302282931 : Nat.Prime 2779967302282931 := by
  apply lucas_primality 2779967302282931 (2 : ZMod 2779967302282931)
  · change (2 : ZMod 2779967302282931)^2779967302282930 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 2779967302282931-1 = 2^1 * 5^1 * 1783^1 * 155915159971^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 2779967302282931)^1389983651141465 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (2 : ZMod 2779967302282931)^555993460456586 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1783 hd
      subst q
      change (2 : ZMod 2779967302282931)^1559151599710 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_155915159971 hd
      subst q
      change (2 : ZMod 2779967302282931)^17830 ≠ 1
      reduce_mod_char; decide

theorem prime_3233300117178569 : Nat.Prime 3233300117178569 := by
  apply lucas_primality 3233300117178569 (3 : ZMod 3233300117178569)
  · change (3 : ZMod 3233300117178569)^3233300117178568 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 3233300117178569-1 = 2^3 * 311^1 * 1299557924911^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 3233300117178569)^1616650058589284 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_311 hd
      subst q
      change (3 : ZMod 3233300117178569)^10396463399288 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1299557924911 hd
      subst q
      change (3 : ZMod 3233300117178569)^2488 ≠ 1
      reduce_mod_char; decide

theorem prime_5062526521026199 : Nat.Prime 5062526521026199 := by
  apply lucas_primality 5062526521026199 (6 : ZMod 5062526521026199)
  · change (6 : ZMod 5062526521026199)^5062526521026198 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 5062526521026199-1 = 2^1 * 3^1 * 7^1 * 43^1 * 3701^1 * 757409033^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (6 : ZMod 5062526521026199)^2531263260513099 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (6 : ZMod 5062526521026199)^1687508840342066 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (6 : ZMod 5062526521026199)^723218074432314 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_43 hd
      subst q
      change (6 : ZMod 5062526521026199)^117733174907586 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3701 hd
      subst q
      change (6 : ZMod 5062526521026199)^1367880713598 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_757409033 hd
      subst q
      change (6 : ZMod 5062526521026199)^6684006 ≠ 1
      reduce_mod_char; decide

theorem prime_5465048426491153 : Nat.Prime 5465048426491153 := by
  apply lucas_primality 5465048426491153 (5 : ZMod 5465048426491153)
  · change (5 : ZMod 5465048426491153)^5465048426491152 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 5465048426491153-1 = 2^4 * 3^1 * 113855175551899^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 5465048426491153)^2732524213245576 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (5 : ZMod 5465048426491153)^1821682808830384 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_113855175551899 hd
      subst q
      change (5 : ZMod 5465048426491153)^48 ≠ 1
      reduce_mod_char; decide

theorem prime_5905808786024429 : Nat.Prime 5905808786024429 := by
  apply lucas_primality 5905808786024429 (2 : ZMod 5905808786024429)
  · change (2 : ZMod 5905808786024429)^5905808786024428 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 5905808786024429-1 = 2^2 * 331^1 * 4460580654097^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 5905808786024429)^2952904393012214 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_331 hd
      subst q
      change (2 : ZMod 5905808786024429)^17842322616388 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_4460580654097 hd
      subst q
      change (2 : ZMod 5905808786024429)^1324 ≠ 1
      reduce_mod_char; decide

theorem prime_6970607679383123 : Nat.Prime 6970607679383123 := by
  apply lucas_primality 6970607679383123 (2 : ZMod 6970607679383123)
  · change (2 : ZMod 6970607679383123)^6970607679383122 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 6970607679383123-1 = 2^1 * 17^1 * 23^1 * 163^1 * 431^1 * 126881707^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 6970607679383123)^3485303839691561 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_17 hd
      subst q
      change (2 : ZMod 6970607679383123)^410035745846066 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_23 hd
      subst q
      change (2 : ZMod 6970607679383123)^303069899103614 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_163 hd
      subst q
      change (2 : ZMod 6970607679383123)^42764464290694 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_431 hd
      subst q
      change (2 : ZMod 6970607679383123)^16173103664462 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_126881707 hd
      subst q
      change (2 : ZMod 6970607679383123)^54937846 ≠ 1
      reduce_mod_char; decide

theorem prime_7908117825317543 : Nat.Prime 7908117825317543 := by
  apply lucas_primality 7908117825317543 (5 : ZMod 7908117825317543)
  · change (5 : ZMod 7908117825317543)^7908117825317542 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 7908117825317543-1 = 2^1 * 7^2 * 29^1 * 47^1 * 83^1 * 797^1 * 887^1 * 1009^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 7908117825317543)^3954058912658771 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (5 : ZMod 7908117825317543)^1129731117902506 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_29 hd
      subst q
      change (5 : ZMod 7908117825317543)^272693718114398 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_47 hd
      subst q
      change (5 : ZMod 7908117825317543)^168257826070586 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_83 hd
      subst q
      change (5 : ZMod 7908117825317543)^95278528015874 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_797 hd
      subst q
      change (5 : ZMod 7908117825317543)^9922356117086 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_887 hd
      subst q
      change (5 : ZMod 7908117825317543)^8915578157066 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1009 hd
      subst q
      change (5 : ZMod 7908117825317543)^7837579608838 ≠ 1
      reduce_mod_char; decide

theorem prime_11213046439705163 : Nat.Prime 11213046439705163 := by
  apply lucas_primality 11213046439705163 (2 : ZMod 11213046439705163)
  · change (2 : ZMod 11213046439705163)^11213046439705162 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 11213046439705163-1 = 2^1 * 13^1 * 281^1 * 349^1 * 661^1 * 6652993^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 11213046439705163)^5606523219852581 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_13 hd
      subst q
      change (2 : ZMod 11213046439705163)^862542033823474 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_281 hd
      subst q
      change (2 : ZMod 11213046439705163)^39904079856602 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_349 hd
      subst q
      change (2 : ZMod 11213046439705163)^32129072893138 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_661 hd
      subst q
      change (2 : ZMod 11213046439705163)^16963761633442 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_6652993 hd
      subst q
      change (2 : ZMod 11213046439705163)^1685413834 ≠ 1
      reduce_mod_char; decide

theorem prime_12187628690151269 : Nat.Prime 12187628690151269 := by
  apply lucas_primality 12187628690151269 (2 : ZMod 12187628690151269)
  · change (2 : ZMod 12187628690151269)^12187628690151268 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 12187628690151269-1 = 2^2 * 157^1 * 19407052054381^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 12187628690151269)^6093814345075634 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_157 hd
      subst q
      change (2 : ZMod 12187628690151269)^77628208217524 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_19407052054381 hd
      subst q
      change (2 : ZMod 12187628690151269)^628 ≠ 1
      reduce_mod_char; decide

theorem prime_12612440537414863 : Nat.Prime 12612440537414863 := by
  apply lucas_primality 12612440537414863 (3 : ZMod 12612440537414863)
  · change (3 : ZMod 12612440537414863)^12612440537414862 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 12612440537414863-1 = 2^1 * 3^1 * 29^1 * 72485290444913^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 12612440537414863)^6306220268707431 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (3 : ZMod 12612440537414863)^4204146845804954 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_29 hd
      subst q
      change (3 : ZMod 12612440537414863)^434911742669478 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_72485290444913 hd
      subst q
      change (3 : ZMod 12612440537414863)^174 ≠ 1
      reduce_mod_char; decide

theorem prime_13482723888569339 : Nat.Prime 13482723888569339 := by
  apply lucas_primality 13482723888569339 (2 : ZMod 13482723888569339)
  · change (2 : ZMod 13482723888569339)^13482723888569338 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 13482723888569339-1 = 2^1 * 13^1 * 210182689^1 * 2467217^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 13482723888569339)^6741361944284669 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_13 hd
      subst q
      change (2 : ZMod 13482723888569339)^1037132606813026 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_210182689 hd
      subst q
      change (2 : ZMod 13482723888569339)^64147642 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2467217 hd
      subst q
      change (2 : ZMod 13482723888569339)^5464749914 ≠ 1
      reduce_mod_char; decide

theorem prime_18362316867775759 : Nat.Prime 18362316867775759 := by
  apply lucas_primality 18362316867775759 (3 : ZMod 18362316867775759)
  · change (3 : ZMod 18362316867775759)^18362316867775758 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 18362316867775759-1 = 2^1 * 3^2 * 49877^1 * 113957^1 * 179479^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 18362316867775759)^9181158433887879 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (3 : ZMod 18362316867775759)^6120772289258586 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_49877 hd
      subst q
      change (3 : ZMod 18362316867775759)^368151991254 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_113957 hd
      subst q
      change (3 : ZMod 18362316867775759)^161133733494 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_179479 hd
      subst q
      change (3 : ZMod 18362316867775759)^102308999202 ≠ 1
      reduce_mod_char; decide

theorem prime_21054506077260013 : Nat.Prime 21054506077260013 := by
  apply lucas_primality 21054506077260013 (5 : ZMod 21054506077260013)
  · change (5 : ZMod 21054506077260013)^21054506077260012 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 21054506077260013-1 = 2^2 * 3^1 * 7^1 * 36497^1 * 6867657119^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 21054506077260013)^10527253038630006 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (5 : ZMod 21054506077260013)^7018168692420004 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (5 : ZMod 21054506077260013)^3007786582465716 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_36497 hd
      subst q
      change (5 : ZMod 21054506077260013)^576883197996 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_6867657119 hd
      subst q
      change (5 : ZMod 21054506077260013)^3065748 ≠ 1
      reduce_mod_char; decide

theorem prime_22244935337339807 : Nat.Prime 22244935337339807 := by
  apply lucas_primality 22244935337339807 (5 : ZMod 22244935337339807)
  · change (5 : ZMod 22244935337339807)^22244935337339806 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 22244935337339807-1 = 2^1 * 7^1 * 13^1 * 31^1 * 3942739336643^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 22244935337339807)^11122467668669903 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (5 : ZMod 22244935337339807)^3177847905334258 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_13 hd
      subst q
      change (5 : ZMod 22244935337339807)^1711148872103062 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_31 hd
      subst q
      change (5 : ZMod 22244935337339807)^717578559269026 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3942739336643 hd
      subst q
      change (5 : ZMod 22244935337339807)^5642 ≠ 1
      reduce_mod_char; decide

theorem prime_30090304034150467 : Nat.Prime 30090304034150467 := by
  apply lucas_primality 30090304034150467 (3 : ZMod 30090304034150467)
  · change (3 : ZMod 30090304034150467)^30090304034150466 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 30090304034150467-1 = 2^1 * 3^1 * 41801^1 * 119974418611^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 30090304034150467)^15045152017075233 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (3 : ZMod 30090304034150467)^10030101344716822 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_41801 hd
      subst q
      change (3 : ZMod 30090304034150467)^719846511666 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_119974418611 hd
      subst q
      change (3 : ZMod 30090304034150467)^250806 ≠ 1
      reduce_mod_char; decide

theorem prime_40172404482853133 : Nat.Prime 40172404482853133 := by
  apply lucas_primality 40172404482853133 (2 : ZMod 40172404482853133)
  · change (2 : ZMod 40172404482853133)^40172404482853132 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 40172404482853133-1 = 2^2 * 7^1 * 139^1 * 20563^1 * 501959317^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 40172404482853133)^20086202241426566 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (2 : ZMod 40172404482853133)^5738914926121876 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_139 hd
      subst q
      change (2 : ZMod 40172404482853133)^289010104193188 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_20563 hd
      subst q
      change (2 : ZMod 40172404482853133)^1953625661764 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_501959317 hd
      subst q
      change (2 : ZMod 40172404482853133)^80031196 ≠ 1
      reduce_mod_char; decide

theorem prime_66223177997501773 : Nat.Prime 66223177997501773 := by
  apply lucas_primality 66223177997501773 (2 : ZMod 66223177997501773)
  · change (2 : ZMod 66223177997501773)^66223177997501772 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 66223177997501773-1 = 2^2 * 3^2 * 13^1 * 2459^1 * 57544740581^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 66223177997501773)^33111588998750886 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (2 : ZMod 66223177997501773)^22074392665833924 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_13 hd
      subst q
      change (2 : ZMod 66223177997501773)^5094090615192444 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2459 hd
      subst q
      change (2 : ZMod 66223177997501773)^26930938591908 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_57544740581 hd
      subst q
      change (2 : ZMod 66223177997501773)^1150812 ≠ 1
      reduce_mod_char; decide

theorem prime_90897801423270073 : Nat.Prime 90897801423270073 := by
  apply lucas_primality 90897801423270073 (13 : ZMod 90897801423270073)
  · change (13 : ZMod 90897801423270073)^90897801423270072 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 90897801423270073-1 = 2^3 * 3^1 * 7^1 * 11^1 * 37^1 * 269^1 * 2381^1 * 2075573^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (13 : ZMod 90897801423270073)^45448900711635036 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (13 : ZMod 90897801423270073)^30299267141090024 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (13 : ZMod 90897801423270073)^12985400203324296 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_11 hd
      subst q
      change (13 : ZMod 90897801423270073)^8263436493024552 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_37 hd
      subst q
      change (13 : ZMod 90897801423270073)^2456697335764056 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_269 hd
      subst q
      change (13 : ZMod 90897801423270073)^337910042465688 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2381 hd
      subst q
      change (13 : ZMod 90897801423270073)^38176313071512 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2075573 hd
      subst q
      change (13 : ZMod 90897801423270073)^43794075864 ≠ 1
      reduce_mod_char; decide

theorem prime_886412648270964343 : Nat.Prime 886412648270964343 := by
  apply lucas_primality 886412648270964343 (5 : ZMod 886412648270964343)
  · change (5 : ZMod 886412648270964343)^886412648270964342 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 886412648270964343-1 = 2^1 * 3^1 * 11^1 * 1163^1 * 49843^1 * 231690443^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 886412648270964343)^443206324135482171 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (5 : ZMod 886412648270964343)^295470882756988114 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_11 hd
      subst q
      change (5 : ZMod 886412648270964343)^80582968024633122 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1163 hd
      subst q
      change (5 : ZMod 886412648270964343)^762177685529634 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_49843 hd
      subst q
      change (5 : ZMod 886412648270964343)^17784095023794 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_231690443 hd
      subst q
      change (5 : ZMod 886412648270964343)^3825848994 ≠ 1
      reduce_mod_char; decide

theorem prime_1133921549395529623 : Nat.Prime 1133921549395529623 := by
  apply lucas_primality 1133921549395529623 (3 : ZMod 1133921549395529623)
  · change (3 : ZMod 1133921549395529623)^1133921549395529622 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 1133921549395529623-1 = 2^1 * 3^2 * 7^1 * 13^1 * 19^1 * 107^1 * 9677^1 * 35187709^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 1133921549395529623)^566960774697764811 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (3 : ZMod 1133921549395529623)^377973849798509874 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (3 : ZMod 1133921549395529623)^161988792770789946 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_13 hd
      subst q
      change (3 : ZMod 1133921549395529623)^87224734568886894 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_19 hd
      subst q
      change (3 : ZMod 1133921549395529623)^59680081547133138 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_107 hd
      subst q
      change (3 : ZMod 1133921549395529623)^10597397657902146 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_9677 hd
      subst q
      change (3 : ZMod 1133921549395529623)^117176971106286 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_35187709 hd
      subst q
      change (3 : ZMod 1133921549395529623)^32224932558 ≠ 1
      reduce_mod_char; decide

theorem prime_1301880317056459879 : Nat.Prime 1301880317056459879 := by
  apply lucas_primality 1301880317056459879 (3 : ZMod 1301880317056459879)
  · change (3 : ZMod 1301880317056459879)^1301880317056459878 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 1301880317056459879-1 = 2^1 * 3^1 * 27088153^1 * 8010145721^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 1301880317056459879)^650940158528229939 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (3 : ZMod 1301880317056459879)^433960105685486626 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_27088153 hd
      subst q
      change (3 : ZMod 1301880317056459879)^48060874326 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_8010145721 hd
      subst q
      change (3 : ZMod 1301880317056459879)^162528918 ≠ 1
      reduce_mod_char; decide

theorem prime_1456909915945039007 : Nat.Prime 1456909915945039007 := by
  apply lucas_primality 1456909915945039007 (5 : ZMod 1456909915945039007)
  · change (5 : ZMod 1456909915945039007)^1456909915945039006 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 1456909915945039007-1 = 2^1 * 11^1 * 66223177997501773^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 1456909915945039007)^728454957972519503 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_11 hd
      subst q
      change (5 : ZMod 1456909915945039007)^132446355995003546 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_66223177997501773 hd
      subst q
      change (5 : ZMod 1456909915945039007)^22 ≠ 1
      reduce_mod_char; decide

theorem prime_1460615187017562767 : Nat.Prime 1460615187017562767 := by
  apply lucas_primality 1460615187017562767 (5 : ZMod 1460615187017562767)
  · change (5 : ZMod 1460615187017562767)^1460615187017562766 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 1460615187017562767-1 = 2^1 * 127^1 * 23447^1 * 245253273007^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 1460615187017562767)^730307593508781383 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_127 hd
      subst q
      change (5 : ZMod 1460615187017562767)^11500906984390258 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_23447 hd
      subst q
      change (5 : ZMod 1460615187017562767)^62294331343778 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_245253273007 hd
      subst q
      change (5 : ZMod 1460615187017562767)^5955538 ≠ 1
      reduce_mod_char; decide

theorem prime_1526327238623658907 : Nat.Prime 1526327238623658907 := by
  apply lucas_primality 1526327238623658907 (3 : ZMod 1526327238623658907)
  · change (3 : ZMod 1526327238623658907)^1526327238623658906 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 1526327238623658907-1 = 2^1 * 3^1 * 1833242339^1 * 138763909^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 1526327238623658907)^763163619311829453 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (3 : ZMod 1526327238623658907)^508775746207886302 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1833242339 hd
      subst q
      change (3 : ZMod 1526327238623658907)^832583454 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_138763909 hd
      subst q
      change (3 : ZMod 1526327238623658907)^10999454034 ≠ 1
      reduce_mod_char; decide

theorem prime_1592373790767357809 : Nat.Prime 1592373790767357809 := by
  apply lucas_primality 1592373790767357809 (3 : ZMod 1592373790767357809)
  · change (3 : ZMod 1592373790767357809)^1592373790767357808 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 1592373790767357809-1 = 2^4 * 7^1 * 146719^1 * 96903762511^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 1592373790767357809)^796186895383678904 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (3 : ZMod 1592373790767357809)^227481970109622544 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_146719 hd
      subst q
      change (3 : ZMod 1592373790767357809)^10853221401232 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_96903762511 hd
      subst q
      change (3 : ZMod 1592373790767357809)^16432528 ≠ 1
      reduce_mod_char; decide

theorem prime_2737230796230102517 : Nat.Prime 2737230796230102517 := by
  apply lucas_primality 2737230796230102517 (2 : ZMod 2737230796230102517)
  · change (2 : ZMod 2737230796230102517)^2737230796230102516 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 2737230796230102517-1 = 2^2 * 3^1 * 19^1 * 73^1 * 70753^1 * 2324389213^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 2737230796230102517)^1368615398115051258 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (2 : ZMod 2737230796230102517)^912410265410034172 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_19 hd
      subst q
      change (2 : ZMod 2737230796230102517)^144064778748952764 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_73 hd
      subst q
      change (2 : ZMod 2737230796230102517)^37496312277124692 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_70753 hd
      subst q
      change (2 : ZMod 2737230796230102517)^38687134061172 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2324389213 hd
      subst q
      change (2 : ZMod 2737230796230102517)^1177612932 ≠ 1
      reduce_mod_char; decide

theorem prime_4113658410867358109 : Nat.Prime 4113658410867358109 := by
  apply lucas_primality 4113658410867358109 (3 : ZMod 4113658410867358109)
  · change (3 : ZMod 4113658410867358109)^4113658410867358108 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 4113658410867358109-1 = 2^2 * 7^1 * 31^1 * 41^1 * 115591165866791^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 4113658410867358109)^2056829205433679054 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (3 : ZMod 4113658410867358109)^587665487266765444 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_31 hd
      subst q
      change (3 : ZMod 4113658410867358109)^132698658415076068 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_41 hd
      subst q
      change (3 : ZMod 4113658410867358109)^100333131972374588 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_115591165866791 hd
      subst q
      change (3 : ZMod 4113658410867358109)^35588 ≠ 1
      reduce_mod_char; decide

theorem prime_18930015376558443517 : Nat.Prime 18930015376558443517 := by
  apply lucas_primality 18930015376558443517 (5 : ZMod 18930015376558443517)
  · change (5 : ZMod 18930015376558443517)^18930015376558443516 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 18930015376558443517-1 = 2^2 * 3^1 * 839^1 * 1880216068390787^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 18930015376558443517)^9465007688279221758 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (5 : ZMod 18930015376558443517)^6310005125519481172 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_839 hd
      subst q
      change (5 : ZMod 18930015376558443517)^22562592820689444 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1880216068390787 hd
      subst q
      change (5 : ZMod 18930015376558443517)^10068 ≠ 1
      reduce_mod_char; decide

theorem prime_30192981138665905561 : Nat.Prime 30192981138665905561 := by
  apply lucas_primality 30192981138665905561 (23 : ZMod 30192981138665905561)
  · change (23 : ZMod 30192981138665905561)^30192981138665905560 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 30192981138665905561-1 = 2^3 * 3^1 * 5^1 * 7^1 * 11^1 * 13^1 * 251356819336213^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (23 : ZMod 30192981138665905561)^15096490569332952780 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (23 : ZMod 30192981138665905561)^10064327046221968520 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (23 : ZMod 30192981138665905561)^6038596227733181112 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (23 : ZMod 30192981138665905561)^4313283019809415080 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_11 hd
      subst q
      change (23 : ZMod 30192981138665905561)^2744816467151445960 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_13 hd
      subst q
      change (23 : ZMod 30192981138665905561)^2322537010666608120 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_251356819336213 hd
      subst q
      change (23 : ZMod 30192981138665905561)^120120 ≠ 1
      reduce_mod_char; decide

theorem prime_37092970450544802851 : Nat.Prime 37092970450544802851 := by
  apply lucas_primality 37092970450544802851 (2 : ZMod 37092970450544802851)
  · change (2 : ZMod 37092970450544802851)^37092970450544802850 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 37092970450544802851-1 = 2^1 * 5^2 * 7^1 * 461^1 * 264697^1 * 868507603^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 37092970450544802851)^18546485225272401425 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (2 : ZMod 37092970450544802851)^7418594090108960570 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (2 : ZMod 37092970450544802851)^5298995778649257550 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_461 hd
      subst q
      change (2 : ZMod 37092970450544802851)^80461974946951850 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_264697 hd
      subst q
      change (2 : ZMod 37092970450544802851)^140133701744050 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_868507603 hd
      subst q
      change (2 : ZMod 37092970450544802851)^42708860950 ≠ 1
      reduce_mod_char; decide

theorem prime_65717224010584619929 : Nat.Prime 65717224010584619929 := by
  apply lucas_primality 65717224010584619929 (31 : ZMod 65717224010584619929)
  · change (31 : ZMod 65717224010584619929)^65717224010584619928 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 65717224010584619929-1 = 2^3 * 3^1 * 7^1 * 13^1 * 30090304034150467^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (31 : ZMod 65717224010584619929)^32858612005292309964 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (31 : ZMod 65717224010584619929)^21905741336861539976 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (31 : ZMod 65717224010584619929)^9388174858654945704 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_13 hd
      subst q
      change (31 : ZMod 65717224010584619929)^5055171077737278456 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_30090304034150467 hd
      subst q
      change (31 : ZMod 65717224010584619929)^2184 ≠ 1
      reduce_mod_char; decide

theorem prime_66879699212229027979 : Nat.Prime 66879699212229027979 := by
  apply lucas_primality 66879699212229027979 (7 : ZMod 66879699212229027979)
  · change (7 : ZMod 66879699212229027979)^66879699212229027978 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 66879699212229027979-1 = 2^1 * 3^1 * 7^1 * 1592373790767357809^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (7 : ZMod 66879699212229027979)^33439849606114513989 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (7 : ZMod 66879699212229027979)^22293233070743009326 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (7 : ZMod 66879699212229027979)^9554242744604146854 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1592373790767357809 hd
      subst q
      change (7 : ZMod 66879699212229027979)^42 ≠ 1
      reduce_mod_char; decide

theorem prime_74185940901089605703 : Nat.Prime 74185940901089605703 := by
  apply lucas_primality 74185940901089605703 (5 : ZMod 74185940901089605703)
  · change (5 : ZMod 74185940901089605703)^74185940901089605702 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 74185940901089605703-1 = 2^1 * 37092970450544802851^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 74185940901089605703)^37092970450544802851 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_37092970450544802851 hd
      subst q
      change (5 : ZMod 74185940901089605703)^2 ≠ 1
      reduce_mod_char; decide

theorem prime_79472823000875272453 : Nat.Prime 79472823000875272453 := by
  apply lucas_primality 79472823000875272453 (2 : ZMod 79472823000875272453)
  · change (2 : ZMod 79472823000875272453)^79472823000875272452 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 79472823000875272453-1 = 2^2 * 3^1 * 11^1 * 2837^1 * 4409^1 * 48133259717^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 79472823000875272453)^39736411500437636226 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (2 : ZMod 79472823000875272453)^26490941000291757484 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_11 hd
      subst q
      change (2 : ZMod 79472823000875272453)^7224802090988661132 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2837 hd
      subst q
      change (2 : ZMod 79472823000875272453)^28012979556177396 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_4409 hd
      subst q
      change (2 : ZMod 79472823000875272453)^18025135631861028 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_48133259717 hd
      subst q
      change (2 : ZMod 79472823000875272453)^1651099956 ≠ 1
      reduce_mod_char; decide

theorem prime_183267392954645335409 : Nat.Prime 183267392954645335409 := by
  apply lucas_primality 183267392954645335409 (6 : ZMod 183267392954645335409)
  · change (6 : ZMod 183267392954645335409)^183267392954645335408 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 183267392954645335409-1 = 2^4 * 23^1 * 2456131^1 * 202761668651^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (6 : ZMod 183267392954645335409)^91633696477322667704 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_23 hd
      subst q
      change (6 : ZMod 183267392954645335409)^7968147519767188496 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2456131 hd
      subst q
      change (6 : ZMod 183267392954645335409)^74616294063568 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_202761668651 hd
      subst q
      change (6 : ZMod 183267392954645335409)^903856208 ≠ 1
      reduce_mod_char; decide

theorem prime_191092656603611918161 : Nat.Prime 191092656603611918161 := by
  apply lucas_primality 191092656603611918161 (11 : ZMod 191092656603611918161)
  · change (11 : ZMod 191092656603611918161)^191092656603611918160 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 191092656603611918161-1 = 2^4 * 3^2 * 5^1 * 1291^1 * 205582081723483^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (11 : ZMod 191092656603611918161)^95546328301805959080 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (11 : ZMod 191092656603611918161)^63697552201203972720 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (11 : ZMod 191092656603611918161)^38218531320722383632 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1291 hd
      subst q
      change (11 : ZMod 191092656603611918161)^148019098840907760 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_205582081723483 hd
      subst q
      change (11 : ZMod 191092656603611918161)^929520 ≠ 1
      reduce_mod_char; decide

theorem prime_278499540794759093561 : Nat.Prime 278499540794759093561 := by
  apply lucas_primality 278499540794759093561 (3 : ZMod 278499540794759093561)
  · change (3 : ZMod 278499540794759093561)^278499540794759093560 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 278499540794759093561-1 = 2^3 * 5^1 * 239^1 * 1093^1 * 26653020246257^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 278499540794759093561)^139249770397379546780 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (3 : ZMod 278499540794759093561)^55699908158951818712 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_239 hd
      subst q
      change (3 : ZMod 278499540794759093561)^1165270045166356040 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1093 hd
      subst q
      change (3 : ZMod 278499540794759093561)^254802873554216920 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_26653020246257 hd
      subst q
      change (3 : ZMod 278499540794759093561)^10449080 ≠ 1
      reduce_mod_char; decide

theorem prime_411478719836887143979 : Nat.Prime 411478719836887143979 := by
  apply lucas_primality 411478719836887143979 (3 : ZMod 411478719836887143979)
  · change (3 : ZMod 411478719836887143979)^411478719836887143978 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 411478719836887143979-1 = 2^1 * 3^1 * 17^1 * 331^1 * 12187628690151269^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 411478719836887143979)^205739359918443571989 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (3 : ZMod 411478719836887143979)^137159573278962381326 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_17 hd
      subst q
      change (3 : ZMod 411478719836887143979)^24204630578640420234 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_331 hd
      subst q
      change (3 : ZMod 411478719836887143979)^1243138126395429438 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_12187628690151269 hd
      subst q
      change (3 : ZMod 411478719836887143979)^33762 ≠ 1
      reduce_mod_char; decide

theorem prime_486357344171281450619 : Nat.Prime 486357344171281450619 := by
  apply lucas_primality 486357344171281450619 (2 : ZMod 486357344171281450619)
  · change (2 : ZMod 486357344171281450619)^486357344171281450618 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 486357344171281450619-1 = 2^1 * 17^4 * 109^1 * 257^1 * 103936999633^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 486357344171281450619)^243178672085640725309 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_17 hd
      subst q
      change (2 : ZMod 486357344171281450619)^28609255539487144154 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_109 hd
      subst q
      change (2 : ZMod 486357344171281450619)^4461993983222765602 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_257 hd
      subst q
      change (2 : ZMod 486357344171281450619)^1892441027903818874 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_103936999633 hd
      subst q
      change (2 : ZMod 486357344171281450619)^4679347546 ≠ 1
      reduce_mod_char; decide

theorem prime_1265549164460028861671 : Nat.Prime 1265549164460028861671 := by
  apply lucas_primality 1265549164460028861671 (11 : ZMod 1265549164460028861671)
  · change (11 : ZMod 1265549164460028861671)^1265549164460028861670 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 1265549164460028861671-1 = 2^1 * 5^1 * 33016807^1 * 3833045286481^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (11 : ZMod 1265549164460028861671)^632774582230014430835 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (11 : ZMod 1265549164460028861671)^253109832892005772334 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_33016807 hd
      subst q
      change (11 : ZMod 1265549164460028861671)^38330452864810 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3833045286481 hd
      subst q
      change (11 : ZMod 1265549164460028861671)^330168070 ≠ 1
      reduce_mod_char; decide

theorem prime_2054063666178754380211 : Nat.Prime 2054063666178754380211 := by
  apply lucas_primality 2054063666178754380211 (2 : ZMod 2054063666178754380211)
  · change (2 : ZMod 2054063666178754380211)^2054063666178754380210 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 2054063666178754380211-1 = 2^1 * 3^1 * 5^1 * 1483^1 * 62011^1 * 744530956639^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 2054063666178754380211)^1027031833089377190105 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (2 : ZMod 2054063666178754380211)^684687888726251460070 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (2 : ZMod 2054063666178754380211)^410812733235750876042 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1483 hd
      subst q
      change (2 : ZMod 2054063666178754380211)^1385073274564230870 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_62011 hd
      subst q
      change (2 : ZMod 2054063666178754380211)^33124182260869110 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_744530956639 hd
      subst q
      change (2 : ZMod 2054063666178754380211)^2758869390 ≠ 1
      reduce_mod_char; decide

theorem prime_2230114855995916010477 : Nat.Prime 2230114855995916010477 := by
  apply lucas_primality 2230114855995916010477 (2 : ZMod 2230114855995916010477)
  · change (2 : ZMod 2230114855995916010477)^2230114855995916010476 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 2230114855995916010477-1 = 2^2 * 59083^1 * 16223^1 * 581665803791^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 2230114855995916010477)^1115057427997958005238 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_59083 hd
      subst q
      change (2 : ZMod 2230114855995916010477)^37745457339605572 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_16223 hd
      subst q
      change (2 : ZMod 2230114855995916010477)^137466242741534612 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_581665803791 hd
      subst q
      change (2 : ZMod 2230114855995916010477)^3834014036 ≠ 1
      reduce_mod_char; decide

theorem prime_2344705128402938821349 : Nat.Prime 2344705128402938821349 := by
  apply lucas_primality 2344705128402938821349 (2 : ZMod 2344705128402938821349)
  · change (2 : ZMod 2344705128402938821349)^2344705128402938821348 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 2344705128402938821349-1 = 2^2 * 26277749^1 * 22306944255413^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 2344705128402938821349)^1172352564201469410674 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_26277749 hd
      subst q
      change (2 : ZMod 2344705128402938821349)^89227777021652 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_22306944255413 hd
      subst q
      change (2 : ZMod 2344705128402938821349)^105110996 ≠ 1
      reduce_mod_char; decide

theorem prime_3981492221962471408711 : Nat.Prime 3981492221962471408711 := by
  apply lucas_primality 3981492221962471408711 (19 : ZMod 3981492221962471408711)
  · change (19 : ZMod 3981492221962471408711)^3981492221962471408710 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 3981492221962471408711-1 = 2^1 * 3^2 * 5^1 * 7^1 * 29^1 * 71^1 * 19048831^1 * 161131573^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (19 : ZMod 3981492221962471408711)^1990746110981235704355 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (19 : ZMod 3981492221962471408711)^1327164073987490469570 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (19 : ZMod 3981492221962471408711)^796298444392494281742 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (19 : ZMod 3981492221962471408711)^568784603137495915530 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_29 hd
      subst q
      change (19 : ZMod 3981492221962471408711)^137292835240085220990 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_71 hd
      subst q
      change (19 : ZMod 3981492221962471408711)^56077355238908048010 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_19048831 hd
      subst q
      change (19 : ZMod 3981492221962471408711)^209015042548410 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_161131573 hd
      subst q
      change (19 : ZMod 3981492221962471408711)^24709572108270 ≠ 1
      reduce_mod_char; decide

theorem prime_15664120388473291492031 : Nat.Prime 15664120388473291492031 := by
  apply lucas_primality 15664120388473291492031 (14 : ZMod 15664120388473291492031)
  · change (14 : ZMod 15664120388473291492031)^15664120388473291492030 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 15664120388473291492031-1 = 2^1 * 5^1 * 7^1 * 13^2 * 463^1 * 133455827^1 * 21429041^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (14 : ZMod 15664120388473291492031)^7832060194236645746015 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (14 : ZMod 15664120388473291492031)^3132824077694658298406 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (14 : ZMod 15664120388473291492031)^2237731484067613070290 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_13 hd
      subst q
      change (14 : ZMod 15664120388473291492031)^1204932337574868576310 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_463 hd
      subst q
      change (14 : ZMod 15664120388473291492031)^33831793495622659810 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_133455827 hd
      subst q
      change (14 : ZMod 15664120388473291492031)^117373071978890 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_21429041 hd
      subst q
      change (14 : ZMod 15664120388473291492031)^730976266668830 ≠ 1
      reduce_mod_char; decide

theorem prime_20878474930391255435677 : Nat.Prime 20878474930391255435677 := by
  apply lucas_primality 20878474930391255435677 (15 : ZMod 20878474930391255435677)
  · change (15 : ZMod 20878474930391255435677)^20878474930391255435676 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 20878474930391255435677-1 = 2^2 * 3^2 * 11^1 * 59^1 * 113^1 * 7908117825317543^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (15 : ZMod 20878474930391255435677)^10439237465195627717838 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (15 : ZMod 20878474930391255435677)^6959491643463751811892 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_11 hd
      subst q
      change (15 : ZMod 20878474930391255435677)^1898043175490114130516 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_59 hd
      subst q
      change (15 : ZMod 20878474930391255435677)^353872456447309414164 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_113 hd
      subst q
      change (15 : ZMod 20878474930391255435677)^184765264870719074652 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7908117825317543 hd
      subst q
      change (15 : ZMod 20878474930391255435677)^2640132 ≠ 1
      reduce_mod_char; decide

theorem prime_31328240776946582984063 : Nat.Prime 31328240776946582984063 := by
  apply lucas_primality 31328240776946582984063 (5 : ZMod 31328240776946582984063)
  · change (5 : ZMod 31328240776946582984063)^31328240776946582984062 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 31328240776946582984063-1 = 2^1 * 15664120388473291492031^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 31328240776946582984063)^15664120388473291492031 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_15664120388473291492031 hd
      subst q
      change (5 : ZMod 31328240776946582984063)^2 ≠ 1
      reduce_mod_char; decide

theorem prime_47830606686699061144519 : Nat.Prime 47830606686699061144519 := by
  apply lucas_primality 47830606686699061144519 (6 : ZMod 47830606686699061144519)
  · change (6 : ZMod 47830606686699061144519)^47830606686699061144518 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 47830606686699061144519-1 = 2^1 * 3^3 * 19^1 * 1107583^1 * 42090321931421^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (6 : ZMod 47830606686699061144519)^23915303343349530572259 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (6 : ZMod 47830606686699061144519)^15943535562233020381506 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_19 hd
      subst q
      change (6 : ZMod 47830606686699061144519)^2517400351931529533922 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1107583 hd
      subst q
      change (6 : ZMod 47830606686699061144519)^43184670301637946 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_42090321931421 hd
      subst q
      change (6 : ZMod 47830606686699061144519)^1136380158 ≠ 1
      reduce_mod_char; decide

theorem prime_61901496032330247247789 : Nat.Prime 61901496032330247247789 := by
  apply lucas_primality 61901496032330247247789 (6 : ZMod 61901496032330247247789)
  · change (6 : ZMod 61901496032330247247789)^61901496032330247247788 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 61901496032330247247789-1 = 2^2 * 3^1 * 31^1 * 79^1 * 32957^1 * 63912152142493^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (6 : ZMod 61901496032330247247789)^30950748016165123623894 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (6 : ZMod 61901496032330247247789)^20633832010776749082596 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_31 hd
      subst q
      change (6 : ZMod 61901496032330247247789)^1996822452655814427348 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_79 hd
      subst q
      change (6 : ZMod 61901496032330247247789)^783563240915572749972 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_32957 hd
      subst q
      change (6 : ZMod 61901496032330247247789)^1878250327163584284 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_63912152142493 hd
      subst q
      change (6 : ZMod 61901496032330247247789)^968540316 ≠ 1
      reduce_mod_char; decide

theorem prime_98012396179428150684679 : Nat.Prime 98012396179428150684679 := by
  apply lucas_primality 98012396179428150684679 (7 : ZMod 98012396179428150684679)
  · change (7 : ZMod 98012396179428150684679)^98012396179428150684678 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 98012396179428150684679-1 = 2^1 * 3^1 * 30078589^1 * 543090613832917^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (7 : ZMod 98012396179428150684679)^49006198089714075342339 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (7 : ZMod 98012396179428150684679)^32670798726476050228226 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_30078589 hd
      subst q
      change (7 : ZMod 98012396179428150684679)^3258543682997502 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_543090613832917 hd
      subst q
      change (7 : ZMod 98012396179428150684679)^180471534 ≠ 1
      reduce_mod_char; decide

theorem prime_110047630602297566326867 : Nat.Prime 110047630602297566326867 := by
  apply lucas_primality 110047630602297566326867 (2 : ZMod 110047630602297566326867)
  · change (2 : ZMod 110047630602297566326867)^110047630602297566326866 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 110047630602297566326867-1 = 2^1 * 3^1 * 1077641^1 * 521243^1 * 32652399697^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 110047630602297566326867)^55023815301148783163433 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (2 : ZMod 110047630602297566326867)^36682543534099188775622 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1077641 hd
      subst q
      change (2 : ZMod 110047630602297566326867)^102119008651580226 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_521243 hd
      subst q
      change (2 : ZMod 110047630602297566326867)^211125387971248662 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_32652399697 hd
      subst q
      change (2 : ZMod 110047630602297566326867)^3370276966578 ≠ 1
      reduce_mod_char; decide

theorem prime_155732400850495921075103 : Nat.Prime 155732400850495921075103 := by
  apply lucas_primality 155732400850495921075103 (5 : ZMod 155732400850495921075103)
  · change (5 : ZMod 155732400850495921075103)^155732400850495921075102 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 155732400850495921075103-1 = 2^1 * 23^1 * 3469^1 * 6517331^1 * 149743185983^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 155732400850495921075103)^77866200425247960537551 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_23 hd
      subst q
      change (5 : ZMod 155732400850495921075103)^6770973950021561785874 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3469 hd
      subst q
      change (5 : ZMod 155732400850495921075103)^44892591770105483158 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_6517331 hd
      subst q
      change (5 : ZMod 155732400850495921075103)^23895119160051242 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_149743185983 hd
      subst q
      change (5 : ZMod 155732400850495921075103)^1039996576994 ≠ 1
      reduce_mod_char; decide

theorem prime_625555821487051961031233 : Nat.Prime 625555821487051961031233 := by
  apply lucas_primality 625555821487051961031233 (3 : ZMod 625555821487051961031233)
  · change (3 : ZMod 625555821487051961031233)^625555821487051961031232 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 625555821487051961031233-1 = 2^6 * 7^1 * 166319479^1 * 8395468570921^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 625555821487051961031233)^312777910743525980515616 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (3 : ZMod 625555821487051961031233)^89365117355293137290176 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_166319479 hd
      subst q
      change (3 : ZMod 625555821487051961031233)^3761169919772608 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_8395468570921 hd
      subst q
      change (3 : ZMod 625555821487051961031233)^74511126592 ≠ 1
      reduce_mod_char; decide

theorem prime_3550403413147459195314881 : Nat.Prime 3550403413147459195314881 := by
  apply lucas_primality 3550403413147459195314881 (3 : ZMod 3550403413147459195314881)
  · change (3 : ZMod 3550403413147459195314881)^3550403413147459195314880 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 3550403413147459195314881-1 = 2^6 * 5^1 * 281^1 * 967^1 * 846823^1 * 48217233079^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 3550403413147459195314881)^1775201706573729597657440 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (3 : ZMod 3550403413147459195314881)^710080682629491839062976 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_281 hd
      subst q
      change (3 : ZMod 3550403413147459195314881)^12634887591272096780480 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_967 hd
      subst q
      change (3 : ZMod 3550403413147459195314881)^3671565060131808888640 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_846823 hd
      subst q
      change (3 : ZMod 3550403413147459195314881)^4192615709714378560 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_48217233079 hd
      subst q
      change (3 : ZMod 3550403413147459195314881)^73633495462720 ≠ 1
      reduce_mod_char; decide

theorem prime_7403585737612807830706231 : Nat.Prime 7403585737612807830706231 := by
  apply lucas_primality 7403585737612807830706231 (6 : ZMod 7403585737612807830706231)
  · change (6 : ZMod 7403585737612807830706231)^7403585737612807830706230 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 7403585737612807830706231-1 = 2^1 * 3^1 * 5^1 * 31^1 * 53^1 * 3739^1 * 40172404482853133^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (6 : ZMod 7403585737612807830706231)^3701792868806403915353115 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (6 : ZMod 7403585737612807830706231)^2467861912537602610235410 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (6 : ZMod 7403585737612807830706231)^1480717147522561566141246 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_31 hd
      subst q
      change (6 : ZMod 7403585737612807830706231)^238825346374606704216330 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_53 hd
      subst q
      change (6 : ZMod 7403585737612807830706231)^139690296936090713786910 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3739 hd
      subst q
      change (6 : ZMod 7403585737612807830706231)^1980097816959830925570 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_40172404482853133 hd
      subst q
      change (6 : ZMod 7403585737612807830706231)^184295310 ≠ 1
      reduce_mod_char; decide

theorem prime_9743335272634825232208797 : Nat.Prime 9743335272634825232208797 := by
  apply lucas_primality 9743335272634825232208797 (2 : ZMod 9743335272634825232208797)
  · change (2 : ZMod 9743335272634825232208797)^9743335272634825232208796 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 9743335272634825232208797-1 = 2^2 * 7^1 * 3160203071^1 * 110111993412767^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 9743335272634825232208797)^4871667636317412616104398 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (2 : ZMod 9743335272634825232208797)^1391905038947832176029828 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3160203071 hd
      subst q
      change (2 : ZMod 9743335272634825232208797)^3083135815557476 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_110111993412767 hd
      subst q
      change (2 : ZMod 9743335272634825232208797)^88485685988 ≠ 1
      reduce_mod_char; decide

theorem prime_10770860309625463021115287 : Nat.Prime 10770860309625463021115287 := by
  apply lucas_primality 10770860309625463021115287 (5 : ZMod 10770860309625463021115287)
  · change (5 : ZMod 10770860309625463021115287)^10770860309625463021115286 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 10770860309625463021115287-1 = 2^1 * 3^1 * 29^1 * 61901496032330247247789^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 10770860309625463021115287)^5385430154812731510557643 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (5 : ZMod 10770860309625463021115287)^3590286769875154340371762 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_29 hd
      subst q
      change (5 : ZMod 10770860309625463021115287)^371408976193981483486734 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_61901496032330247247789 hd
      subst q
      change (5 : ZMod 10770860309625463021115287)^174 ≠ 1
      reduce_mod_char; decide

theorem prime_13050420375483546536891243 : Nat.Prime 13050420375483546536891243 := by
  apply lucas_primality 13050420375483546536891243 (2 : ZMod 13050420375483546536891243)
  · change (2 : ZMod 13050420375483546536891243)^13050420375483546536891242 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 13050420375483546536891243-1 = 2^1 * 7^2 * 460833311^1 * 288971199939739^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 13050420375483546536891243)^6525210187741773268445621 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (2 : ZMod 13050420375483546536891243)^1864345767926220933841606 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_460833311 hd
      subst q
      change (2 : ZMod 13050420375483546536891243)^28319177594094422 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_288971199939739 hd
      subst q
      change (2 : ZMod 13050420375483546536891243)^45161664478 ≠ 1
      reduce_mod_char; decide

theorem prime_19522677665697233410873397 : Nat.Prime 19522677665697233410873397 := by
  apply lucas_primality 19522677665697233410873397 (2 : ZMod 19522677665697233410873397)
  · change (2 : ZMod 19522677665697233410873397)^19522677665697233410873396 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 19522677665697233410873397-1 = 2^2 * 89^1 * 125117^1 * 3206993^1 * 136670584361^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 19522677665697233410873397)^9761338832848616705436698 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_89 hd
      subst q
      change (2 : ZMod 19522677665697233410873397)^219355928828058802369364 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_125117 hd
      subst q
      change (2 : ZMod 19522677665697233410873397)^156035372217182584388 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3206993 hd
      subst q
      change (2 : ZMod 19522677665697233410873397)^6087533607244304372 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_136670584361 hd
      subst q
      change (2 : ZMod 19522677665697233410873397)^142844766172436 ≠ 1
      reduce_mod_char; decide

theorem prime_21332605830040746987050579 : Nat.Prime 21332605830040746987050579 := by
  apply lucas_primality 21332605830040746987050579 (6 : ZMod 21332605830040746987050579)
  · change (6 : ZMod 21332605830040746987050579)^21332605830040746987050578 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 21332605830040746987050579-1 = 2^1 * 7^1 * 13^1 * 241^1 * 486357344171281450619^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (6 : ZMod 21332605830040746987050579)^10666302915020373493525289 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (6 : ZMod 21332605830040746987050579)^3047515118577249569578654 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_13 hd
      subst q
      change (6 : ZMod 21332605830040746987050579)^1640969679233903614388506 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_241 hd
      subst q
      change (6 : ZMod 21332605830040746987050579)^88517036639173224012658 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_486357344171281450619 hd
      subst q
      change (6 : ZMod 21332605830040746987050579)^43862 ≠ 1
      reduce_mod_char; decide

theorem prime_107708603096254630211152871 : Nat.Prime 107708603096254630211152871 := by
  apply lucas_primality 107708603096254630211152871 (13 : ZMod 107708603096254630211152871)
  · change (13 : ZMod 107708603096254630211152871)^107708603096254630211152870 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 107708603096254630211152871-1 = 2^1 * 5^1 * 10770860309625463021115287^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (13 : ZMod 107708603096254630211152871)^53854301548127315105576435 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (13 : ZMod 107708603096254630211152871)^21541720619250926042230574 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_10770860309625463021115287 hd
      subst q
      change (13 : ZMod 107708603096254630211152871)^10 ≠ 1
      reduce_mod_char; decide

theorem prime_161591808067143950311993091 : Nat.Prime 161591808067143950311993091 := by
  apply lucas_primality 161591808067143950311993091 (2 : ZMod 161591808067143950311993091)
  · change (2 : ZMod 161591808067143950311993091)^161591808067143950311993090 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 161591808067143950311993091-1 = 2^1 * 5^1 * 173^1 * 227^1 * 411478719836887143979^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 161591808067143950311993091)^80795904033571975155996545 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (2 : ZMod 161591808067143950311993091)^32318361613428790062398618 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_173 hd
      subst q
      change (2 : ZMod 161591808067143950311993091)^934056694029733816832330 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_227 hd
      subst q
      change (2 : ZMod 161591808067143950311993091)^711858185317814759083670 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_411478719836887143979 hd
      subst q
      change (2 : ZMod 161591808067143950311993091)^392710 ≠ 1
      reduce_mod_char; decide

theorem prime_460908065910679295867858327 : Nat.Prime 460908065910679295867858327 := by
  apply lucas_primality 460908065910679295867858327 (5 : ZMod 460908065910679295867858327)
  · change (5 : ZMod 460908065910679295867858327)^460908065910679295867858326 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 460908065910679295867858327-1 = 2^1 * 7^1 * 19^1 * 739^1 * 2344705128402938821349^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 460908065910679295867858327)^230454032955339647933929163 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (5 : ZMod 460908065910679295867858327)^65844009415811327981122618 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_19 hd
      subst q
      change (5 : ZMod 460908065910679295867858327)^24258319258456805045676754 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_739 hd
      subst q
      change (5 : ZMod 460908065910679295867858327)^623691564155181726478834 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2344705128402938821349 hd
      subst q
      change (5 : ZMod 460908065910679295867858327)^196574 ≠ 1
      reduce_mod_char; decide

theorem prime_796429592803425296001888677 : Nat.Prime 796429592803425296001888677 := by
  apply lucas_primality 796429592803425296001888677 (2 : ZMod 796429592803425296001888677)
  · change (2 : ZMod 796429592803425296001888677)^796429592803425296001888676 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 796429592803425296001888677-1 = 2^2 * 547^1 * 1307^1 * 278499540794759093561^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 796429592803425296001888677)^398214796401712648000944338 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_547 hd
      subst q
      change (2 : ZMod 796429592803425296001888677)^1455995599275000541136908 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1307 hd
      subst q
      change (2 : ZMod 796429592803425296001888677)^609356995258932896711468 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_278499540794759093561 hd
      subst q
      change (2 : ZMod 796429592803425296001888677)^2859716 ≠ 1
      reduce_mod_char; decide

theorem prime_847238166783916509656342539 : Nat.Prime 847238166783916509656342539 := by
  apply lucas_primality 847238166783916509656342539 (2 : ZMod 847238166783916509656342539)
  · change (2 : ZMod 847238166783916509656342539)^847238166783916509656342538 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 847238166783916509656342539-1 = 2^1 * 3^3 * 17^1 * 37^1 * 193^1 * 619^1 * 14561^1 * 14339101755689^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 847238166783916509656342539)^423619083391958254828171269 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (2 : ZMod 847238166783916509656342539)^282412722261305503218780846 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_17 hd
      subst q
      change (2 : ZMod 847238166783916509656342539)^49837539222583324097431914 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_37 hd
      subst q
      change (2 : ZMod 847238166783916509656342539)^22898328831997743504225474 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_193 hd
      subst q
      change (2 : ZMod 847238166783916509656342539)^4389835061056562226198666 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_619 hd
      subst q
      change (2 : ZMod 847238166783916509656342539)^1368720786403742341932702 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_14561 hd
      subst q
      change (2 : ZMod 847238166783916509656342539)^58185438279233329418058 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_14339101755689 hd
      subst q
      change (2 : ZMod 847238166783916509656342539)^59085860552442 ≠ 1
      reduce_mod_char; decide

theorem prime_1054678888056109080007428917 : Nat.Prime 1054678888056109080007428917 := by
  apply lucas_primality 1054678888056109080007428917 (2 : ZMod 1054678888056109080007428917)
  · change (2 : ZMod 1054678888056109080007428917)^1054678888056109080007428916 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 1054678888056109080007428917-1 = 2^2 * 199200901^1 * 110856313^1 * 11940115633^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 1054678888056109080007428917)^527339444028054540003714458 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_199200901 hd
      subst q
      change (2 : ZMod 1054678888056109080007428917)^5294548783472164516 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_110856313 hd
      subst q
      change (2 : ZMod 1054678888056109080007428917)^9513927168551141332 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_11940115633 hd
      subst q
      change (2 : ZMod 1054678888056109080007428917)^88330709724552052 ≠ 1
      reduce_mod_char; decide

theorem prime_4481900926652389388606201593 : Nat.Prime 4481900926652389388606201593 := by
  apply lucas_primality 4481900926652389388606201593 (5 : ZMod 4481900926652389388606201593)
  · change (5 : ZMod 4481900926652389388606201593)^4481900926652389388606201592 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 4481900926652389388606201593-1 = 2^3 * 3^2 * 325751^1 * 191092656603611918161^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 4481900926652389388606201593)^2240950463326194694303100796 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (5 : ZMod 4481900926652389388606201593)^1493966975550796462868733864 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_325751 hd
      subst q
      change (5 : ZMod 4481900926652389388606201593)^13758671275460058107592 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_191092656603611918161 hd
      subst q
      change (5 : ZMod 4481900926652389388606201593)^23454072 ≠ 1
      reduce_mod_char; decide

theorem prime_7776783234670327080968696317 : Nat.Prime 7776783234670327080968696317 := by
  apply lucas_primality 7776783234670327080968696317 (2 : ZMod 7776783234670327080968696317)
  · change (2 : ZMod 7776783234670327080968696317)^7776783234670327080968696316 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 7776783234670327080968696317-1 = 2^2 * 3^1 * 7^1 * 11^1 * 191^1 * 359^1 * 37477049^1 * 3275177337689^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 7776783234670327080968696317)^3888391617335163540484348158 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (2 : ZMod 7776783234670327080968696317)^2592261078223442360322898772 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (2 : ZMod 7776783234670327080968696317)^1110969033524332440138385188 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_11 hd
      subst q
      change (2 : ZMod 7776783234670327080968696317)^706980294060938825542608756 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_191 hd
      subst q
      change (2 : ZMod 7776783234670327080968696317)^40716142589897000423919876 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_359 hd
      subst q
      change (2 : ZMod 7776783234670327080968696317)^21662348843092833094620324 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_37477049 hd
      subst q
      change (2 : ZMod 7776783234670327080968696317)^207507886618029265884 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3275177337689 hd
      subst q
      change (2 : ZMod 7776783234670327080968696317)^2374461726142044 ≠ 1
      reduce_mod_char; decide

theorem prime_43807603877122491526870858417 : Nat.Prime 43807603877122491526870858417 := by
  apply lucas_primality 43807603877122491526870858417 (15 : ZMod 43807603877122491526870858417)
  · change (15 : ZMod 43807603877122491526870858417)^43807603877122491526870858416 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 43807603877122491526870858417-1 = 2^4 * 3^1 * 7^1 * 11^1 * 19^1 * 47^1 * 596671^1 * 22244935337339807^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (15 : ZMod 43807603877122491526870858417)^21903801938561245763435429208 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (15 : ZMod 43807603877122491526870858417)^14602534625707497175623619472 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (15 : ZMod 43807603877122491526870858417)^6258229125303213075267265488 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_11 hd
      subst q
      change (15 : ZMod 43807603877122491526870858417)^3982509443374771956988259856 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_19 hd
      subst q
      change (15 : ZMod 43807603877122491526870858417)^2305663361953815343519518864 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_47 hd
      subst q
      change (15 : ZMod 43807603877122491526870858417)^932076678236648755890869328 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_596671 hd
      subst q
      change (15 : ZMod 43807603877122491526870858417)^73420031939079478518096 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_22244935337339807 hd
      subst q
      change (15 : ZMod 43807603877122491526870858417)^1969329342288 ≠ 1
      reduce_mod_char; decide

theorem prime_51260626525072615585319956069 : Nat.Prime 51260626525072615585319956069 := by
  apply lucas_primality 51260626525072615585319956069 (6 : ZMod 51260626525072615585319956069)
  · change (6 : ZMod 51260626525072615585319956069)^51260626525072615585319956068 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 51260626525072615585319956069-1 = 2^2 * 3^3 * 19^1 * 227^1 * 110047630602297566326867^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (6 : ZMod 51260626525072615585319956069)^25630313262536307792659978034 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (6 : ZMod 51260626525072615585319956069)^17086875508357538528439985356 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_19 hd
      subst q
      change (6 : ZMod 51260626525072615585319956069)^2697927711845927136069471372 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_227 hd
      subst q
      change (6 : ZMod 51260626525072615585319956069)^225817737995914606102731084 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_110047630602297566326867 hd
      subst q
      change (6 : ZMod 51260626525072615585319956069)^465804 ≠ 1
      reduce_mod_char; decide

theorem prime_323328981085510335274665301861 : Nat.Prime 323328981085510335274665301861 := by
  apply lucas_primality 323328981085510335274665301861 (14 : ZMod 323328981085510335274665301861)
  · change (14 : ZMod 323328981085510335274665301861)^323328981085510335274665301860 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 323328981085510335274665301861-1 = 2^2 * 3^2 * 5^1 * 37^1 * 31807003^1 * 1526327238623658907^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (14 : ZMod 323328981085510335274665301861)^161664490542755167637332650930 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (14 : ZMod 323328981085510335274665301861)^107776327028503445091555100620 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (14 : ZMod 323328981085510335274665301861)^64665796217102067054933060372 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_37 hd
      subst q
      change (14 : ZMod 323328981085510335274665301861)^8738621110419198250666629780 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_31807003 hd
      subst q
      change (14 : ZMod 323328981085510335274665301861)^10165339409233568320620 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1526327238623658907 hd
      subst q
      change (14 : ZMod 323328981085510335274665301861)^211834639980 ≠ 1
      reduce_mod_char; decide

theorem prime_370666126316668116416834591471 : Nat.Prime 370666126316668116416834591471 := by
  apply lucas_primality 370666126316668116416834591471 (7 : ZMod 370666126316668116416834591471)
  · change (7 : ZMod 370666126316668116416834591471)^370666126316668116416834591470 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 370666126316668116416834591471-1 = 2^1 * 5^1 * 7^1 * 11^1 * 369761009^1 * 1301880317056459879^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (7 : ZMod 370666126316668116416834591471)^185333063158334058208417295735 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (7 : ZMod 370666126316668116416834591471)^74133225263333623283366918294 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (7 : ZMod 370666126316668116416834591471)^52952303759524016630976370210 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_11 hd
      subst q
      change (7 : ZMod 370666126316668116416834591471)^33696920574242556037894053770 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_369761009 hd
      subst q
      change (7 : ZMod 370666126316668116416834591471)^1002447844133474106830 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1301880317056459879 hd
      subst q
      change (7 : ZMod 370666126316668116416834591471)^284715976930 ≠ 1
      reduce_mod_char; decide

theorem prime_2329034182730779143963605711333 : Nat.Prime 2329034182730779143963605711333 := by
  apply lucas_primality 2329034182730779143963605711333 (2 : ZMod 2329034182730779143963605711333)
  · change (2 : ZMod 2329034182730779143963605711333)^2329034182730779143963605711332 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 2329034182730779143963605711333-1 = 2^2 * 13^1 * 37^1 * 53^1 * 3631^1 * 560977^1 * 11213046439705163^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 2329034182730779143963605711333)^1164517091365389571981802855666 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_13 hd
      subst q
      change (2 : ZMod 2329034182730779143963605711333)^179156475594675318766431208564 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_37 hd
      subst q
      change (2 : ZMod 2329034182730779143963605711333)^62946869803534571458475830036 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_53 hd
      subst q
      change (2 : ZMod 2329034182730779143963605711333)^43944041183599606489879353044 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3631 hd
      subst q
      change (2 : ZMod 2329034182730779143963605711333)^641430510253588307343322972 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_560977 hd
      subst q
      change (2 : ZMod 2329034182730779143963605711333)^4151746297496651634494116 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_11213046439705163 hd
      subst q
      change (2 : ZMod 2329034182730779143963605711333)^207707530264364 ≠ 1
      reduce_mod_char; decide

theorem prime_15567977305300060889507052841783 : Nat.Prime 15567977305300060889507052841783 := by
  apply lucas_primality 15567977305300060889507052841783 (6 : ZMod 15567977305300060889507052841783)
  · change (6 : ZMod 15567977305300060889507052841783)^15567977305300060889507052841782 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 15567977305300060889507052841783-1 = 2^1 * 3^1 * 7^1 * 370666126316668116416834591471^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (6 : ZMod 15567977305300060889507052841783)^7783988652650030444753526420891 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (6 : ZMod 15567977305300060889507052841783)^5189325768433353629835684280594 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (6 : ZMod 15567977305300060889507052841783)^2223996757900008698501007548826 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_370666126316668116416834591471 hd
      subst q
      change (6 : ZMod 15567977305300060889507052841783)^42 ≠ 1
      reduce_mod_char; decide

theorem prime_1377832478611254770474321501509901 : Nat.Prime 1377832478611254770474321501509901 := by
  apply lucas_primality 1377832478611254770474321501509901 (2 : ZMod 1377832478611254770474321501509901)
  · change (2 : ZMod 1377832478611254770474321501509901)^1377832478611254770474321501509900 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 1377832478611254770474321501509901-1 = 2^2 * 5^2 * 17^1 * 37993^1 * 21332605830040746987050579^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 1377832478611254770474321501509901)^688916239305627385237160750754950 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (2 : ZMod 1377832478611254770474321501509901)^275566495722250954094864300301980 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_17 hd
      subst q
      change (2 : ZMod 1377832478611254770474321501509901)^81048969330073810027901264794700 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_37993 hd
      subst q
      change (2 : ZMod 1377832478611254770474321501509901)^36265429911069269877985984300 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_21332605830040746987050579 hd
      subst q
      change (2 : ZMod 1377832478611254770474321501509901)^64588100 ≠ 1
      reduce_mod_char; decide

theorem prime_2701320681038085788043886836570737 : Nat.Prime 2701320681038085788043886836570737 := by
  apply lucas_primality 2701320681038085788043886836570737 (3 : ZMod 2701320681038085788043886836570737)
  · change (3 : ZMod 2701320681038085788043886836570737)^2701320681038085788043886836570736 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 2701320681038085788043886836570737-1 = 2^4 * 29^1 * 2610543487^1 * 2230114855995916010477^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 2701320681038085788043886836570737)^1350660340519042894021943418285368 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_29 hd
      subst q
      change (3 : ZMod 2701320681038085788043886836570737)^93148989001313303035996097812784 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2610543487 hd
      subst q
      change (3 : ZMod 2701320681038085788043886836570737)^1034773293182105028861328 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2230114855995916010477 hd
      subst q
      change (3 : ZMod 2701320681038085788043886836570737)^1211292177968 ≠ 1
      reduce_mod_char; decide

theorem prime_3479235928721790420287205807158447 : Nat.Prime 3479235928721790420287205807158447 := by
  apply lucas_primality 3479235928721790420287205807158447 (5 : ZMod 3479235928721790420287205807158447)
  · change (5 : ZMod 3479235928721790420287205807158447)^3479235928721790420287205807158446 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 3479235928721790420287205807158447-1 = 2^1 * 7^1 * 59^1 * 811^1 * 392437^1 * 940477^1 * 16590851^1 * 848195939^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 3479235928721790420287205807158447)^1739617964360895210143602903579223 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (5 : ZMod 3479235928721790420287205807158447)^497033704103112917183886543879778 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_59 hd
      subst q
      change (5 : ZMod 3479235928721790420287205807158447)^58970100486810007123511962833194 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_811 hd
      subst q
      change (5 : ZMod 3479235928721790420287205807158447)^4290056632209359334509501611786 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_392437 hd
      subst q
      change (5 : ZMod 3479235928721790420287205807158447)^8865718392307021051244418358 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_940477 hd
      subst q
      change (5 : ZMod 3479235928721790420287205807158447)^3699437550011101196825872198 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_16590851 hd
      subst q
      change (5 : ZMod 3479235928721790420287205807158447)^209708105311884870781324346 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_848195939 hd
      subst q
      change (5 : ZMod 3479235928721790420287205807158447)^4101924766138016631422714 ≠ 1
      reduce_mod_char; decide

theorem prime_10885011152573797450888060851259291 : Nat.Prime 10885011152573797450888060851259291 := by
  apply lucas_primality 10885011152573797450888060851259291 (2 : ZMod 10885011152573797450888060851259291)
  · change (2 : ZMod 10885011152573797450888060851259291)^10885011152573797450888060851259290 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 10885011152573797450888060851259291-1 = 2^1 * 3^1 * 5^1 * 2039^1 * 1458629^1 * 24097847^1 * 5062526521026199^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 10885011152573797450888060851259291)^5442505576286898725444030425629645 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (2 : ZMod 10885011152573797450888060851259291)^3628337050857932483629353617086430 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (2 : ZMod 10885011152573797450888060851259291)^2177002230514759490177612170251858 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2039 hd
      subst q
      change (2 : ZMod 10885011152573797450888060851259291)^5338406646676703016619941565110 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1458629 hd
      subst q
      change (2 : ZMod 10885011152573797450888060851259291)^7462494679986341592610637010 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_24097847 hd
      subst q
      change (2 : ZMod 10885011152573797450888060851259291)^451700566966575787907030070 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5062526521026199 hd
      subst q
      change (2 : ZMod 10885011152573797450888060851259291)^2150114395917742710 ≠ 1
      reduce_mod_char; decide

theorem prime_16333005709684293867319411943786717 : Nat.Prime 16333005709684293867319411943786717 := by
  apply lucas_primality 16333005709684293867319411943786717 (2 : ZMod 16333005709684293867319411943786717)
  · change (2 : ZMod 16333005709684293867319411943786717)^16333005709684293867319411943786716 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 16333005709684293867319411943786717-1 = 2^2 * 89^1 * 77153^1 * 31413211^1 * 18930015376558443517^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 16333005709684293867319411943786717)^8166502854842146933659705971893358 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_89 hd
      subst q
      change (2 : ZMod 16333005709684293867319411943786717)^183516918086340380531678785885244 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_77153 hd
      subst q
      change (2 : ZMod 16333005709684293867319411943786717)^211696313943518643051072698972 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_31413211 hd
      subst q
      change (2 : ZMod 16333005709684293867319411943786717)^519940661579750438989487956 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_18930015376558443517 hd
      subst q
      change (2 : ZMod 16333005709684293867319411943786717)^862809954708748 ≠ 1
      reduce_mod_char; decide

theorem prime_29407409287851024319974876022769771 : Nat.Prime 29407409287851024319974876022769771 := by
  apply lucas_primality 29407409287851024319974876022769771 (2 : ZMod 29407409287851024319974876022769771)
  · change (2 : ZMod 29407409287851024319974876022769771)^29407409287851024319974876022769770 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 29407409287851024319974876022769771-1 = 2^1 * 5^1 * 137^1 * 409^1 * 30559^1 * 290799979^1 * 5905808786024429^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 29407409287851024319974876022769771)^14703704643925512159987438011384885 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (2 : ZMod 29407409287851024319974876022769771)^5881481857570204863994975204553954 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_137 hd
      subst q
      change (2 : ZMod 29407409287851024319974876022769771)^214652622539058571678648730093210 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_409 hd
      subst q
      change (2 : ZMod 29407409287851024319974876022769771)^71900756205014729388691628417530 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_30559 hd
      subst q
      change (2 : ZMod 29407409287851024319974876022769771)^962315824727609683562121667030 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_290799979 hd
      subst q
      change (2 : ZMod 29407409287851024319974876022769771)^101125898939115894227677630 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5905808786024429 hd
      subst q
      change (2 : ZMod 29407409287851024319974876022769771)^4979404236290386130 ≠ 1
      reduce_mod_char; decide

theorem prime_563666851437082170824898494486664671 : Nat.Prime 563666851437082170824898494486664671 := by
  apply lucas_primality 563666851437082170824898494486664671 (11 : ZMod 563666851437082170824898494486664671)
  · change (11 : ZMod 563666851437082170824898494486664671)^563666851437082170824898494486664670 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 563666851437082170824898494486664671-1 = 2^1 * 5^1 * 2502133^1 * 303662033^1 * 74185940901089605703^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (11 : ZMod 563666851437082170824898494486664671)^281833425718541085412449247243332335 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (11 : ZMod 563666851437082170824898494486664671)^112733370287416434164979698897332934 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2502133 hd
      subst q
      change (11 : ZMod 563666851437082170824898494486664671)^225274536340427215829413741990 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_303662033 hd
      subst q
      change (11 : ZMod 563666851437082170824898494486664671)^1856230908646660383864644990 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_74185940901089605703 hd
      subst q
      change (11 : ZMod 563666851437082170824898494486664671)^7598027936163890 ≠ 1
      reduce_mod_char; decide

theorem prime_654101554869955312040755367859672373 : Nat.Prime 654101554869955312040755367859672373 := by
  apply lucas_primality 654101554869955312040755367859672373 (2 : ZMod 654101554869955312040755367859672373)
  · change (2 : ZMod 654101554869955312040755367859672373)^654101554869955312040755367859672372 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 654101554869955312040755367859672373-1 = 2^2 * 3^1 * 13^1 * 17^1 * 4019^1 * 4090259^1 * 10774229^1 * 1392568748488279^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 654101554869955312040755367859672373)^327050777434977656020377683929836186 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (2 : ZMod 654101554869955312040755367859672373)^218033851623318437346918455953224124 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_13 hd
      subst q
      change (2 : ZMod 654101554869955312040755367859672373)^50315504220765793233904259066128644 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_17 hd
      subst q
      change (2 : ZMod 654101554869955312040755367859672373)^38476562051173841884750315756451316 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_4019 hd
      subst q
      change (2 : ZMod 654101554869955312040755367859672373)^162752315220192911679710218427388 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_4090259 hd
      subst q
      change (2 : ZMod 654101554869955312040755367859672373)^159916903763295994713477891708 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_10774229 hd
      subst q
      change (2 : ZMod 654101554869955312040755367859672373)^60709824793027446515268551268 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1392568748488279 hd
      subst q
      change (2 : ZMod 654101554869955312040755367859672373)^469708627010353138668 ≠ 1
      reduce_mod_char; decide

theorem prime_770835174635977285381733301497851187 : Nat.Prime 770835174635977285381733301497851187 := by
  apply lucas_primality 770835174635977285381733301497851187 (2 : ZMod 770835174635977285381733301497851187)
  · change (2 : ZMod 770835174635977285381733301497851187)^770835174635977285381733301497851186 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 770835174635977285381733301497851187-1 = 2^1 * 19^1 * 29^1 * 137^1 * 937^1 * 84533^1 * 767993419^1 * 83933627089561^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 770835174635977285381733301497851187)^385417587317988642690866650748925593 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_19 hd
      subst q
      change (2 : ZMod 770835174635977285381733301497851187)^40570272349261962388512279026202694 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_29 hd
      subst q
      change (2 : ZMod 770835174635977285381733301497851187)^26580523263309561564887355224063834 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_137 hd
      subst q
      change (2 : ZMod 770835174635977285381733301497851187)^5626534121430491134173235777356578 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_937 hd
      subst q
      change (2 : ZMod 770835174635977285381733301497851187)^822662939846293794430878656881378 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_84533 hd
      subst q
      change (2 : ZMod 770835174635977285381733301497851187)^9118748590916887906281964457642 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_767993419 hd
      subst q
      change (2 : ZMod 770835174635977285381733301497851187)^1003700234358358851225694294 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_83933627089561 hd
      subst q
      change (2 : ZMod 770835174635977285381733301497851187)^9183865887428659226626 ≠ 1
      reduce_mod_char; decide

theorem prime_22379340755627078137142693909746957631 : Nat.Prime 22379340755627078137142693909746957631 := by
  apply lucas_primality 22379340755627078137142693909746957631 (7 : ZMod 22379340755627078137142693909746957631)
  · change (7 : ZMod 22379340755627078137142693909746957631)^22379340755627078137142693909746957630 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 22379340755627078137142693909746957631-1 = 2^1 * 5^1 * 83^1 * 2089^1 * 1324717^1 * 9743335272634825232208797^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (7 : ZMod 22379340755627078137142693909746957631)^11189670377813539068571346954873478815 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (7 : ZMod 22379340755627078137142693909746957631)^4475868151125415627428538781949391526 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_83 hd
      subst q
      change (7 : ZMod 22379340755627078137142693909746957631)^269630611513579254664369806141529610 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2089 hd
      subst q
      change (7 : ZMod 22379340755627078137142693909746957631)^10712944354057959855022830976422670 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1324717 hd
      subst q
      change (7 : ZMod 22379340755627078137142693909746957631)^16893676729163344425369866854390 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_9743335272634825232208797 hd
      subst q
      change (7 : ZMod 22379340755627078137142693909746957631)^2296887064790 ≠ 1
      reduce_mod_char; decide

theorem prime_53286225629586056067794475353258825053 : Nat.Prime 53286225629586056067794475353258825053 := by
  apply lucas_primality 53286225629586056067794475353258825053 (2 : ZMod 53286225629586056067794475353258825053)
  · change (2 : ZMod 53286225629586056067794475353258825053)^53286225629586056067794475353258825052 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 53286225629586056067794475353258825053-1 = 2^2 * 3^1 * 151^1 * 29407409287851024319974876022769771^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 53286225629586056067794475353258825053)^26643112814793028033897237676629412526 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (2 : ZMod 53286225629586056067794475353258825053)^17762075209862018689264825117752941684 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_151 hd
      subst q
      change (2 : ZMod 53286225629586056067794475353258825053)^352888911454212291839698512273237252 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_29407409287851024319974876022769771 hd
      subst q
      change (2 : ZMod 53286225629586056067794475353258825053)^1812 ≠ 1
      reduce_mod_char; decide

theorem prime_94696031041429804698582947073759664729 : Nat.Prime 94696031041429804698582947073759664729 := by
  apply lucas_primality 94696031041429804698582947073759664729 (11 : ZMod 94696031041429804698582947073759664729)
  · change (11 : ZMod 94696031041429804698582947073759664729)^94696031041429804698582947073759664728 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 94696031041429804698582947073759664729-1 = 2^3 * 3^1 * 7^1 * 563666851437082170824898494486664671^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (11 : ZMod 94696031041429804698582947073759664729)^47348015520714902349291473536879832364 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (11 : ZMod 94696031041429804698582947073759664729)^31565343680476601566194315691253221576 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (11 : ZMod 94696031041429804698582947073759664729)^13528004434489972099797563867679952104 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_563666851437082170824898494486664671 hd
      subst q
      change (11 : ZMod 94696031041429804698582947073759664729)^168 ≠ 1
      reduce_mod_char; decide

theorem prime_402828133601287406468568490375445237359 : Nat.Prime 402828133601287406468568490375445237359 := by
  apply lucas_primality 402828133601287406468568490375445237359 (11 : ZMod 402828133601287406468568490375445237359)
  · change (11 : ZMod 402828133601287406468568490375445237359)^402828133601287406468568490375445237358 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 402828133601287406468568490375445237359-1 = 2^1 * 3^2 * 22379340755627078137142693909746957631^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (11 : ZMod 402828133601287406468568490375445237359)^201414066800643703234284245187722618679 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (11 : ZMod 402828133601287406468568490375445237359)^134276044533762468822856163458481745786 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_22379340755627078137142693909746957631 hd
      subst q
      change (11 : ZMod 402828133601287406468568490375445237359)^18 ≠ 1
      reduce_mod_char; decide

theorem prime_455701202755505822687190523691253255403 : Nat.Prime 455701202755505822687190523691253255403 := by
  apply lucas_primality 455701202755505822687190523691253255403 (3 : ZMod 455701202755505822687190523691253255403)
  · change (3 : ZMod 455701202755505822687190523691253255403)^455701202755505822687190523691253255402 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 455701202755505822687190523691253255403-1 = 2^1 * 3^1 * 8167^1 * 53666729^1 * 118940167^1 * 1456909915945039007^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 455701202755505822687190523691253255403)^227850601377752911343595261845626627701 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (3 : ZMod 455701202755505822687190523691253255403)^151900400918501940895730174563751085134 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_8167 hd
      subst q
      change (3 : ZMod 455701202755505822687190523691253255403)^55797869812110422760767787889219206 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_53666729 hd
      subst q
      change (3 : ZMod 455701202755505822687190523691253255403)^8491316896833899131195242469338 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_118940167 hd
      subst q
      change (3 : ZMod 455701202755505822687190523691253255403)^3831348267364597047246373243206 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1456909915945039007 hd
      subst q
      change (3 : ZMod 455701202755505822687190523691253255403)^312786122030002614486 ≠ 1
      reduce_mod_char; decide

theorem prime_6567564522648612015406480320778311562561 : Nat.Prime 6567564522648612015406480320778311562561 := by
  apply lucas_primality 6567564522648612015406480320778311562561 (17 : ZMod 6567564522648612015406480320778311562561)
  · change (17 : ZMod 6567564522648612015406480320778311562561)^6567564522648612015406480320778311562560 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 6567564522648612015406480320778311562561-1 = 2^6 * 3^1 * 5^1 * 7^1 * 19^1 * 433^1 * 2621^1 * 2185649^1 * 6994047323^1 * 2964951350897^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd | hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (17 : ZMod 6567564522648612015406480320778311562561)^3283782261324306007703240160389155781280 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (17 : ZMod 6567564522648612015406480320778311562561)^2189188174216204005135493440259437187520 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (17 : ZMod 6567564522648612015406480320778311562561)^1313512904529722403081296064155662312512 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (17 : ZMod 6567564522648612015406480320778311562561)^938223503235516002200925760111187366080 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_19 hd
      subst q
      change (17 : ZMod 6567564522648612015406480320778311562561)^345661290665716421863498964251490082240 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_433 hd
      subst q
      change (17 : ZMod 6567564522648612015406480320778311562561)^15167585502652683638352148546832128320 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2621 hd
      subst q
      change (17 : ZMod 6567564522648612015406480320778311562561)^2505747624055174366809034841960439360 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2185649 hd
      subst q
      change (17 : ZMod 6567564522648612015406480320778311562561)^3004857835200717048074270077573440 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_6994047323 hd
      subst q
      change (17 : ZMod 6567564522648612015406480320778311562561)^939022031070780047595408630720 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2964951350897 hd
      subst q
      change (17 : ZMod 6567564522648612015406480320778311562561)^2215066537486929534705756480 ≠ 1
      reduce_mod_char; decide

theorem prime_18571090603823532979048171951229745929807 : Nat.Prime 18571090603823532979048171951229745929807 := by
  apply lucas_primality 18571090603823532979048171951229745929807 (5 : ZMod 18571090603823532979048171951229745929807)
  · change (5 : ZMod 18571090603823532979048171951229745929807)^18571090603823532979048171951229745929806 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 18571090603823532979048171951229745929807-1 = 2^1 * 9369105853^1 * 10903247952587^1 * 90897801423270073^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 18571090603823532979048171951229745929807)^9285545301911766489524085975614872964903 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_9369105853 hd
      subst q
      change (5 : ZMod 18571090603823532979048171951229745929807)^1982162534525858236031200057702 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_10903247952587 hd
      subst q
      change (5 : ZMod 18571090603823532979048171951229745929807)^1703262246679182742688074538 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_90897801423270073 hd
      subst q
      change (5 : ZMod 18571090603823532979048171951229745929807)^204307368418586256383422 ≠ 1
      reduce_mod_char; decide

theorem prime_82663467839999474911260720096011129716177 : Nat.Prime 82663467839999474911260720096011129716177 := by
  apply lucas_primality 82663467839999474911260720096011129716177 (7 : ZMod 82663467839999474911260720096011129716177)
  · change (7 : ZMod 82663467839999474911260720096011129716177)^82663467839999474911260720096011129716176 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 82663467839999474911260720096011129716177-1 = 2^4 * 3^2 * 83^1 * 5465048426491153^1 * 1265549164460028861671^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (7 : ZMod 82663467839999474911260720096011129716177)^41331733919999737455630360048005564858088 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (7 : ZMod 82663467839999474911260720096011129716177)^27554489279999824970420240032003709905392 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_83 hd
      subst q
      change (7 : ZMod 82663467839999474911260720096011129716177)^995945395662644276039285784289290719472 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5465048426491153 hd
      subst q
      change (7 : ZMod 82663467839999474911260720096011129716177)^15125843613626264954691792 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1265549164460028861671 hd
      subst q
      change (7 : ZMod 82663467839999474911260720096011129716177)^65318258793422260656 ≠ 1
      reduce_mod_char; decide

theorem prime_105467552620865330449769455890194066366293 : Nat.Prime 105467552620865330449769455890194066366293 := by
  apply lucas_primality 105467552620865330449769455890194066366293 (5 : ZMod 105467552620865330449769455890194066366293)
  · change (5 : ZMod 105467552620865330449769455890194066366293)^105467552620865330449769455890194066366292 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 105467552620865330449769455890194066366293-1 = 2^2 * 3^1 * 7^1 * 48281^1 * 507317^1 * 51260626525072615585319956069^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 105467552620865330449769455890194066366293)^52733776310432665224884727945097033183146 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (5 : ZMod 105467552620865330449769455890194066366293)^35155850873621776816589818630064688788764 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (5 : ZMod 105467552620865330449769455890194066366293)^15066793231552190064252779412884866623756 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_48281 hd
      subst q
      change (5 : ZMod 105467552620865330449769455890194066366293)^2184452530412902186155412188856777332 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_507317 hd
      subst q
      change (5 : ZMod 105467552620865330449769455890194066366293)^207892801977590600058285955113260676 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_51260626525072615585319956069 hd
      subst q
      change (5 : ZMod 105467552620865330449769455890194066366293)^2057476854468 ≠ 1
      reduce_mod_char; decide

theorem prime_122666280990982199488251017156195798798183 : Nat.Prime 122666280990982199488251017156195798798183 := by
  apply lucas_primality 122666280990982199488251017156195798798183 (5 : ZMod 122666280990982199488251017156195798798183)
  · change (5 : ZMod 122666280990982199488251017156195798798183)^122666280990982199488251017156195798798182 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 122666280990982199488251017156195798798183-1 = 2^1 * 41^1 * 2287^1 * 654101554869955312040755367859672373^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 122666280990982199488251017156195798798183)^61333140495491099744125508578097899399091 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_41 hd
      subst q
      change (5 : ZMod 122666280990982199488251017156195798798183)^2991860511975175597274415052590141434102 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2287 hd
      subst q
      change (5 : ZMod 122666280990982199488251017156195798798183)^53636327499336335587341940164493134586 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_654101554869955312040755367859672373 hd
      subst q
      change (5 : ZMod 122666280990982199488251017156195798798183)^187534 ≠ 1
      reduce_mod_char; decide

theorem prime_232308200171187901712852016933943727482823 : Nat.Prime 232308200171187901712852016933943727482823 := by
  apply lucas_primality 232308200171187901712852016933943727482823 (5 : ZMod 232308200171187901712852016933943727482823)
  · change (5 : ZMod 232308200171187901712852016933943727482823)^232308200171187901712852016933943727482822 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 232308200171187901712852016933943727482823-1 = 2^1 * 821^1 * 1313533017521^1 * 107708603096254630211152871^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 232308200171187901712852016933943727482823)^116154100085593950856426008466971863741411 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_821 hd
      subst q
      change (5 : ZMod 232308200171187901712852016933943727482823)^282957612875990136069247280065704905582 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1313533017521 hd
      subst q
      change (5 : ZMod 232308200171187901712852016933943727482823)^176857526284050102806713014182 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_107708603096254630211152871 hd
      subst q
      change (5 : ZMod 232308200171187901712852016933943727482823)^2156821214769482 ≠ 1
      reduce_mod_char; decide

theorem prime_644930929852667758436971252392732245120807 : Nat.Prime 644930929852667758436971252392732245120807 := by
  apply lucas_primality 644930929852667758436971252392732245120807 (5 : ZMod 644930929852667758436971252392732245120807)
  · change (5 : ZMod 644930929852667758436971252392732245120807)^644930929852667758436971252392732245120806 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 644930929852667758436971252392732245120807-1 = 2^1 * 19^1 * 1741^1 * 352327811053^1 * 4501287571309^1 * 6146772686141^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 644930929852667758436971252392732245120807)^322465464926333879218485626196366122560403 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_19 hd
      subst q
      change (5 : ZMod 644930929852667758436971252392732245120807)^33943733150140408338787960652249065532674 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1741 hd
      subst q
      change (5 : ZMod 644930929852667758436971252392732245120807)^370437064820601814151046095573079979966 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_352327811053 hd
      subst q
      change (5 : ZMod 644930929852667758436971252392732245120807)^1830485444578350443855023067902 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_4501287571309 hd
      subst q
      change (5 : ZMod 644930929852667758436971252392732245120807)^143276989002752867849402420734 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_6146772686141 hd
      subst q
      change (5 : ZMod 644930929852667758436971252392732245120807)^104921877346591985837281665566 ≠ 1
      reduce_mod_char; decide

theorem prime_705663261658903485291295830713863879685917 : Nat.Prime 705663261658903485291295830713863879685917 := by
  apply lucas_primality 705663261658903485291295830713863879685917 (2 : ZMod 705663261658903485291295830713863879685917)
  · change (2 : ZMod 705663261658903485291295830713863879685917)^705663261658903485291295830713863879685916 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 705663261658903485291295830713863879685917-1 = 2^2 * 3^1 * 1935341^1 * 454322717367587^1 * 66879699212229027979^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 705663261658903485291295830713863879685917)^352831630829451742645647915356931939842958 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (2 : ZMod 705663261658903485291295830713863879685917)^235221087219634495097098610237954626561972 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1935341 hd
      subst q
      change (2 : ZMod 705663261658903485291295830713863879685917)^364619600193921115344167167808600076 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_454322717367587 hd
      subst q
      change (2 : ZMod 705663261658903485291295830713863879685917)^1553220287437134470854870068 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_66879699212229027979 hd
      subst q
      change (2 : ZMod 705663261658903485291295830713863879685917)^10551232585834838306004 ≠ 1
      reduce_mod_char; decide

theorem prime_3199022443343650875264077476312597852929061 : Nat.Prime 3199022443343650875264077476312597852929061 := by
  apply lucas_primality 3199022443343650875264077476312597852929061 (10 : ZMod 3199022443343650875264077476312597852929061)
  · change (10 : ZMod 3199022443343650875264077476312597852929061)^3199022443343650875264077476312597852929060 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 3199022443343650875264077476312597852929061-1 = 2^2 * 3^3 * 5^1 * 13^1 * 455701202755505822687190523691253255403^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (10 : ZMod 3199022443343650875264077476312597852929061)^1599511221671825437632038738156298926464530 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (10 : ZMod 3199022443343650875264077476312597852929061)^1066340814447883625088025825437532617643020 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (10 : ZMod 3199022443343650875264077476312597852929061)^639804488668730175052815495262519570585812 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_13 hd
      subst q
      change (10 : ZMod 3199022443343650875264077476312597852929061)^246078649487973144251082882793276757917620 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_455701202755505822687190523691253255403 hd
      subst q
      change (10 : ZMod 3199022443343650875264077476312597852929061)^7020 ≠ 1
      reduce_mod_char; decide

theorem prime_3696359721708503574572412343594834230982093 : Nat.Prime 3696359721708503574572412343594834230982093 := by
  apply lucas_primality 3696359721708503574572412343594834230982093 (2 : ZMod 3696359721708503574572412343594834230982093)
  · change (2 : ZMod 3696359721708503574572412343594834230982093)^3696359721708503574572412343594834230982092 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 3696359721708503574572412343594834230982093-1 = 2^2 * 3^2 * 19^1 * 23^1 * 617^1 * 12612440537414863^1 * 30192981138665905561^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 3696359721708503574572412343594834230982093)^1848179860854251787286206171797417115491046 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (2 : ZMod 3696359721708503574572412343594834230982093)^1232119907236167858190804114531611410327364 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_19 hd
      subst q
      change (2 : ZMod 3696359721708503574572412343594834230982093)^194545248510973872345916439136570222683268 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_23 hd
      subst q
      change (2 : ZMod 3696359721708503574572412343594834230982093)^160711292248195807590104884504123227434004 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_617 hd
      subst q
      change (2 : ZMod 3696359721708503574572412343594834230982093)^5990858544098060898820765548776068445676 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_12612440537414863 hd
      subst q
      change (2 : ZMod 3696359721708503574572412343594834230982093)^293072519211744580218247284 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_30192981138665905561 hd
      subst q
      change (2 : ZMod 3696359721708503574572412343594834230982093)^122424470267854755449772 ≠ 1
      reduce_mod_char; decide

theorem prime_1045852834912371400702972730789205027273455563 : Nat.Prime 1045852834912371400702972730789205027273455563 := by
  apply lucas_primality 1045852834912371400702972730789205027273455563 (2 : ZMod 1045852834912371400702972730789205027273455563)
  · change (2 : ZMod 1045852834912371400702972730789205027273455563)^1045852834912371400702972730789205027273455562 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 1045852834912371400702972730789205027273455563-1 = 2^1 * 3^1 * 7^1 * 23^1 * 29^2 * 877^1 * 1237^1 * 3019^1 * 30119^1 * 13050420375483546536891243^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd | hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 1045852834912371400702972730789205027273455563)^522926417456185700351486365394602513636727781 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (2 : ZMod 1045852834912371400702972730789205027273455563)^348617611637457133567657576929735009091151854 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (2 : ZMod 1045852834912371400702972730789205027273455563)^149407547844624485814710390112743575324779366 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_23 hd
      subst q
      change (2 : ZMod 1045852834912371400702972730789205027273455563)^45471862387494408726216205686487175098845894 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_29 hd
      subst q
      change (2 : ZMod 1045852834912371400702972730789205027273455563)^36063890859047289679412852785834656112877778 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_877 hd
      subst q
      change (2 : ZMod 1045852834912371400702972730789205027273455563)^1192534589409773546981724892576060464393906 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1237 hd
      subst q
      change (2 : ZMod 1045852834912371400702972730789205027273455563)^845475210115094099193995740330804387448226 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3019 hd
      subst q
      change (2 : ZMod 1045852834912371400702972730789205027273455563)^346423595532418483174220844911959267066398 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_30119 hd
      subst q
      change (2 : ZMod 1045852834912371400702972730789205027273455563)^34724022540999747690925088176539892668198 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_13050420375483546536891243 hd
      subst q
      change (2 : ZMod 1045852834912371400702972730789205027273455563)^80139398181924103134 ≠ 1
      reduce_mod_char; decide

theorem prime_1498475479479655915288863389284309680470225321 : Nat.Prime 1498475479479655915288863389284309680470225321 := by
  apply lucas_primality 1498475479479655915288863389284309680470225321 (3 : ZMod 1498475479479655915288863389284309680470225321)
  · change (3 : ZMod 1498475479479655915288863389284309680470225321)^1498475479479655915288863389284309680470225320 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 1498475479479655915288863389284309680470225321-1 = 2^3 * 5^1 * 3701^1 * 1888013879107^1 * 193566923461781^1 * 27697095869299^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 1498475479479655915288863389284309680470225321)^749237739739827957644431694642154840235112660 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (3 : ZMod 1498475479479655915288863389284309680470225321)^299695095895931183057772677856861936094045064 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3701 hd
      subst q
      change (3 : ZMod 1498475479479655915288863389284309680470225321)^404883944739166688810825017369443307341320 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1888013879107 hd
      subst q
      change (3 : ZMod 1498475479479655915288863389284309680470225321)^793678211829888961649452615272760 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_193566923461781 hd
      subst q
      change (3 : ZMod 1498475479479655915288863389284309680470225321)^7741381909061151093158080403720 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_27697095869299 hd
      subst q
      change (3 : ZMod 1498475479479655915288863389284309680470225321)^54102259910240242797193372298680 ≠ 1
      reduce_mod_char; decide

theorem prime_58291474280708869199564842133318089422418687031 : Nat.Prime 58291474280708869199564842133318089422418687031 := by
  apply lucas_primality 58291474280708869199564842133318089422418687031 (11 : ZMod 58291474280708869199564842133318089422418687031)
  · change (11 : ZMod 58291474280708869199564842133318089422418687031)^58291474280708869199564842133318089422418687030 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 58291474280708869199564842133318089422418687031-1 = 2^1 * 5^1 * 11^1 * 5596037^1 * 94696031041429804698582947073759664729^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (11 : ZMod 58291474280708869199564842133318089422418687031)^29145737140354434599782421066659044711209343515 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (11 : ZMod 58291474280708869199564842133318089422418687031)^11658294856141773839912968426663617884483737406 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_11 hd
      subst q
      change (11 : ZMod 58291474280708869199564842133318089422418687031)^5299224934609897199960440193938008129310789730 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5596037 hd
      subst q
      change (11 : ZMod 58291474280708869199564842133318089422418687031)^10416563414557278516844124178113563120190 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_94696031041429804698582947073759664729 hd
      subst q
      change (11 : ZMod 58291474280708869199564842133318089422418687031)^615564070 ≠ 1
      reduce_mod_char; decide

theorem prime_214970674952752226785595335943175896549333891119 : Nat.Prime 214970674952752226785595335943175896549333891119 := by
  apply lucas_primality 214970674952752226785595335943175896549333891119 (3 : ZMod 214970674952752226785595335943175896549333891119)
  · change (3 : ZMod 214970674952752226785595335943175896549333891119)^214970674952752226785595335943175896549333891118 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 214970674952752226785595335943175896549333891119-1 = 2^1 * 3^1 * 7^1 * 19^1 * 61173061^1 * 1054740513809^1 * 660766909391^1 * 6318619484699^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 214970674952752226785595335943175896549333891119)^107485337476376113392797667971587948274666945559 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (3 : ZMod 214970674952752226785595335943175896549333891119)^71656891650917408928531778647725298849777963706 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (3 : ZMod 214970674952752226785595335943175896549333891119)^30710096421821746683656476563310842364190555874 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_19 hd
      subst q
      change (3 : ZMod 214970674952752226785595335943175896549333891119)^11314246050144854041347122944377678765754415322 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_61173061 hd
      subst q
      change (3 : ZMod 214970674952752226785595335943175896549333891119)^3514139581028195185223694069243582506838 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1054740513809 hd
      subst q
      change (3 : ZMod 214970674952752226785595335943175896549333891119)^203813802673062640216501914161351502 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_660766909391 hd
      subst q
      change (3 : ZMod 214970674952752226785595335943175896549333891119)^325335109699850600256003060896438898 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_6318619484699 hd
      subst q
      change (3 : ZMod 214970674952752226785595335943175896549333891119)^34021778882763784948716093672594282 ≠ 1
      reduce_mod_char; decide

theorem prime_2540663283838566263953751045071160549991693766807 : Nat.Prime 2540663283838566263953751045071160549991693766807 := by
  apply lucas_primality 2540663283838566263953751045071160549991693766807 (3 : ZMod 2540663283838566263953751045071160549991693766807)
  · change (3 : ZMod 2540663283838566263953751045071160549991693766807)^2540663283838566263953751045071160549991693766806 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 2540663283838566263953751045071160549991693766807-1 = 2^1 * 3^1 * 97^1 * 1181^1 * 3696359721708503574572412343594834230982093^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 2540663283838566263953751045071160549991693766807)^1270331641919283131976875522535580274995846883403 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (3 : ZMod 2540663283838566263953751045071160549991693766807)^846887761279522087984583681690386849997231255602 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_97 hd
      subst q
      change (3 : ZMod 2540663283838566263953751045071160549991693766807)^26192404988026456329420113866712995360739110998 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1181 hd
      subst q
      change (3 : ZMod 2540663283838566263953751045071160549991693766807)^2151281358034349080401143983972193522431578126 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3696359721708503574572412343594834230982093 hd
      subst q
      change (3 : ZMod 2540663283838566263953751045071160549991693766807)^687342 ≠ 1
      reduce_mod_char; decide

theorem prime_3768206977535861163567846815261732008174634266441 : Nat.Prime 3768206977535861163567846815261732008174634266441 := by
  apply lucas_primality 3768206977535861163567846815261732008174634266441 (19 : ZMod 3768206977535861163567846815261732008174634266441)
  · change (19 : ZMod 3768206977535861163567846815261732008174634266441)^3768206977535861163567846815261732008174634266440 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 3768206977535861163567846815261732008174634266441-1 = 2^3 * 3^1 * 5^1 * 13482723888569339^1 * 2329034182730779143963605711333^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (19 : ZMod 3768206977535861163567846815261732008174634266441)^1884103488767930581783923407630866004087317133220 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (19 : ZMod 3768206977535861163567846815261732008174634266441)^1256068992511953721189282271753910669391544755480 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (19 : ZMod 3768206977535861163567846815261732008174634266441)^753641395507172232713569363052346401634926853288 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_13482723888569339 hd
      subst q
      change (19 : ZMod 3768206977535861163567846815261732008174634266441)^279484101927693497275632685359960 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2329034182730779143963605711333 hd
      subst q
      change (19 : ZMod 3768206977535861163567846815261732008174634266441)^1617926866628320680 ≠ 1
      reduce_mod_char; decide

theorem prime_345202110690357923399822995113509725559563464597583 : Nat.Prime 345202110690357923399822995113509725559563464597583 := by
  apply lucas_primality 345202110690357923399822995113509725559563464597583 (3 : ZMod 345202110690357923399822995113509725559563464597583)
  · change (3 : ZMod 345202110690357923399822995113509725559563464597583)^345202110690357923399822995113509725559563464597582 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 345202110690357923399822995113509725559563464597583-1 = 2^1 * 3^2 * 7^1 * 47^1 * 58291474280708869199564842133318089422418687031^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 345202110690357923399822995113509725559563464597583)^172601055345178961699911497556754862779781732298791 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (3 : ZMod 345202110690357923399822995113509725559563464597583)^115067370230119307799940998371169908519854488199194 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (3 : ZMod 345202110690357923399822995113509725559563464597583)^49314587241479703342831856444787103651366209228226 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_47 hd
      subst q
      change (3 : ZMod 345202110690357923399822995113509725559563464597583)^7344725759369317519145170108798079267224754565906 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_58291474280708869199564842133318089422418687031 hd
      subst q
      change (3 : ZMod 345202110690357923399822995113509725559563464597583)^5922 ≠ 1
      reduce_mod_char; decide

theorem prime_429352185233387890784056871478076115506411780324847 : Nat.Prime 429352185233387890784056871478076115506411780324847 := by
  apply lucas_primality 429352185233387890784056871478076115506411780324847 (5 : ZMod 429352185233387890784056871478076115506411780324847)
  · change (5 : ZMod 429352185233387890784056871478076115506411780324847)^429352185233387890784056871478076115506411780324846 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 429352185233387890784056871478076115506411780324847-1 = 2^1 * 143263^1 * 1498475479479655915288863389284309680470225321^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (5 : ZMod 429352185233387890784056871478076115506411780324847)^214676092616693945392028435739038057753205890162423 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_143263 hd
      subst q
      change (5 : ZMod 429352185233387890784056871478076115506411780324847)^2996950958959311830577726778568619360940450642 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1498475479479655915288863389284309680470225321 hd
      subst q
      change (5 : ZMod 429352185233387890784056871478076115506411780324847)^286526 ≠ 1
      reduce_mod_char; decide

theorem prime_111981400818339361655633484507384852751949122536811423 : Nat.Prime 111981400818339361655633484507384852751949122536811423 := by
  apply lucas_primality 111981400818339361655633484507384852751949122536811423 (3 : ZMod 111981400818339361655633484507384852751949122536811423)
  · change (3 : ZMod 111981400818339361655633484507384852751949122536811423)^111981400818339361655633484507384852751949122536811422 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 111981400818339361655633484507384852751949122536811423-1 = 2^1 * 3^2 * 7^1 * 11^1 * 13^1 * 4021^1 * 1215463^1 * 2032812989886181^1 * 625555821487051961031233^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 111981400818339361655633484507384852751949122536811423)^55990700409169680827816742253692426375974561268405711 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3 hd
      subst q
      change (3 : ZMod 111981400818339361655633484507384852751949122536811423)^37327133606113120551877828169128284250649707512270474 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7 hd
      subst q
      change (3 : ZMod 111981400818339361655633484507384852751949122536811423)^15997342974048480236519069215340693250278446076687346 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_11 hd
      subst q
      change (3 : ZMod 111981400818339361655633484507384852751949122536811423)^10180127347121760150512134955216804795631738412437402 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_13 hd
      subst q
      change (3 : ZMod 111981400818339361655633484507384852751949122536811423)^8613953909103027819664114192875757903996086348985494 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_4021 hd
      subst q
      change (3 : ZMod 111981400818339361655633484507384852751949122536811423)^27849142207992877805429864339066116078574763127782 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1215463 hd
      subst q
      change (3 : ZMod 111981400818339361655633484507384852751949122536811423)^92130653765963555991119009387685888218686313394 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2032812989886181 hd
      subst q
      change (3 : ZMod 111981400818339361655633484507384852751949122536811423)^55086917181009011302244162245733672262 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_625555821487051961031233 hd
      subst q
      change (3 : ZMod 111981400818339361655633484507384852751949122536811423)^179011044213673269495665301534 ≠ 1
      reduce_mod_char; decide

theorem prime_341008250247580764988438545543766296370628440450290448601 : Nat.Prime 341008250247580764988438545543766296370628440450290448601 := by
  apply lucas_primality 341008250247580764988438545543766296370628440450290448601 (3 : ZMod 341008250247580764988438545543766296370628440450290448601)
  · change (3 : ZMod 341008250247580764988438545543766296370628440450290448601)^341008250247580764988438545543766296370628440450290448600 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 341008250247580764988438545543766296370628440450290448601-1 = 2^3 * 5^2 * 1019^1 * 13921^1 * 1454041^1 * 82663467839999474911260720096011129716177^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 341008250247580764988438545543766296370628440450290448601)^170504125123790382494219272771883148185314220225145224300 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_5 hd
      subst q
      change (3 : ZMod 341008250247580764988438545543766296370628440450290448601)^68201650049516152997687709108753259274125688090058089720 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1019 hd
      subst q
      change (3 : ZMod 341008250247580764988438545543766296370628440450290448601)^334649902107537551509753234095943372296985711923739400 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_13921 hd
      subst q
      change (3 : ZMod 341008250247580764988438545543766296370628440450290448601)^24495959359785989870586778646919495465169775192176600 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1454041 hd
      subst q
      change (3 : ZMod 341008250247580764988438545543766296370628440450290448601)^234524508076168942270842806732249156915539823464600 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_82663467839999474911260720096011129716177 hd
      subst q
      change (3 : ZMod 341008250247580764988438545543766296370628440450290448601)^4125259430291800 ≠ 1
      reduce_mod_char; decide

theorem prime_1023024750742742294965315636631298889111885321349633014013 : Nat.Prime 1023024750742742294965315636631298889111885321349633014013 := by
  apply lucas_primality 1023024750742742294965315636631298889111885321349633014013 (2 : ZMod 1023024750742742294965315636631298889111885321349633014013)
  · change (2 : ZMod 1023024750742742294965315636631298889111885321349633014013)^1023024750742742294965315636631298889111885321349633014012 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 1023024750742742294965315636631298889111885321349633014013-1 = 2^2 * 269^1 * 4422773^1 * 214970674952752226785595335943175896549333891119^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (2 : ZMod 1023024750742742294965315636631298889111885321349633014013)^511512375371371147482657818315649444555942660674816507006 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_269 hd
      subst q
      change (2 : ZMod 1023024750742742294965315636631298889111885321349633014013)^3803065987891235297268831362941631558036748406504211948 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_4422773 hd
      subst q
      change (2 : ZMod 1023024750742742294965315636631298889111885321349633014013)^231308446249161396021300581474857264687083266844044 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_214970674952752226785595335943175896549333891119 hd
      subst q
      change (2 : ZMod 1023024750742742294965315636631298889111885321349633014013)^4758903748 ≠ 1
      reduce_mod_char; decide

theorem prime_3069074252228226884895946909893896659372669601366386230569 : Nat.Prime 3069074252228226884895946909893896659372669601366386230569 := by
  apply lucas_primality 3069074252228226884895946909893896659372669601366386230569 (3 : ZMod 3069074252228226884895946909893896659372669601366386230569)
  · change (3 : ZMod 3069074252228226884895946909893896659372669601366386230569)^3069074252228226884895946909893896659372669601366386230568 = 1
    reduce_mod_char
  · intro q hq hd
    have he : 3069074252228226884895946909893896659372669601366386230569-1 = 2^3 * 19^1 * 460908065910679295867858327^1 * 43807603877122491526870858417^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2 hd
      subst q
      change (3 : ZMod 3069074252228226884895946909893896659372669601366386230569)^1534537126114113442447973454946948329686334800683193115284 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_19 hd
      subst q
      change (3 : ZMod 3069074252228226884895946909893896659372669601366386230569)^161530223801485625520839311047047192598561557966651906872 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_460908065910679295867858327 hd
      subst q
      change (3 : ZMod 3069074252228226884895946909893896659372669601366386230569)^6658755789322618712084370479384 ≠ 1
      reduce_mod_char; decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_43807603877122491526870858417 hd
      subst q
      change (3 : ZMod 3069074252228226884895946909893896659372669601366386230569)^70058026018423252971914465704 ≠ 1
      reduce_mod_char; decide

theorem state_0 : a 56834708374596794164739757590979325764169099622168075336 = 0 ∧ Prefix 56834708374596794164739757590979325764169099622168075336 := CertifiedContinuation.state_692

theorem state_1 : a 56834708374596794164739757590979325764169099622168075337 = 113669416749193588329479515181958651528338199244336150673 ∧ Prefix 56834708374596794164739757590979325764169099622168075337 := by
  exact advance_once 56834708374596794164739757590979325764169099622168075336 0 113669416749193588329479515181958651528338199244336150673 (by decide) state_0.1 state_0.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_2 : a 56834708374596794164739757590979325764169099622168075437 = 113669416749193588329479515181958651528338199244336150573 ∧ Prefix 56834708374596794164739757590979325764169099622168075437 := by
  apply advance_unit_stretch 56834708374596794164739757590979325764169099622168075337 113669416749193588329479515181958651528338199244336150673 100 (by decide) state_1.1 state_1.2 (by decide)
  · have hu : ∀ z : Fin 100, Nat.gcd (113669416749193588329479515181958651528338199244336150673-(z:ℕ)) 341008250247580764988438545545875954585014597733008452021 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_3 : a 56834708374596794164739757590979325764169099622168075438 = 113669416749193588329479515181958651528338199244336150422 ∧ Prefix 56834708374596794164739757590979325764169099622168075438 := by
  exact advance_once 56834708374596794164739757590979325764169099622168075437 113669416749193588329479515181958651528338199244336150573 113669416749193588329479515181958651528338199244336150422 (by decide) state_2.1 state_2.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_4 : a 56834708374596794164739757590979325764169099622168075441 = 113669416749193588329479515181958651528338199244336150419 ∧ Prefix 56834708374596794164739757590979325764169099622168075441 := by
  apply advance_unit_stretch 56834708374596794164739757590979325764169099622168075438 113669416749193588329479515181958651528338199244336150422 3 (by decide) state_3.1 state_3.2 (by decide)
  · have hu : ∀ z : Fin 3, Nat.gcd (113669416749193588329479515181958651528338199244336150422-(z:ℕ)) 341008250247580764988438545545875954585014597733008451721 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_5 : a 56834708374596794164739757590979325764169099622168075442 = 113669416749193588329479515181958651528338199244336150390 ∧ Prefix 56834708374596794164739757590979325764169099622168075442 := by
  exact advance_once 56834708374596794164739757590979325764169099622168075441 113669416749193588329479515181958651528338199244336150419 113669416749193588329479515181958651528338199244336150390 (by decide) state_4.1 state_4.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_6 : a 56834708374596794164739757590979325764169099622168075443 = 113669416749193588329479515181958651528338199244336150385 ∧ Prefix 56834708374596794164739757590979325764169099622168075443 := by
  exact advance_once 56834708374596794164739757590979325764169099622168075442 113669416749193588329479515181958651528338199244336150390 113669416749193588329479515181958651528338199244336150385 (by decide) state_5.1 state_5.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_7 : a 56834708374596794164739757590979325764169138633313870658 = 113669416749193588329479515181958651528338160233190355170 ∧ Prefix 56834708374596794164739757590979325764169138633313870658 := by
  apply advance_stretch 56834708374596794164739757590979325764169099622168075443 113669416749193588329479515181958651528338199244336150385 39011145795215 (by decide) state_6.1 state_6.2 (by decide)
  · intro q hq hd
    change q ∣ 341008250247580764988438545545875954585014597733008451657 at hd
    have he : 341008250247580764988438545545875954585014597733008451657 = 374675185994143^1 * 117033437386147^1 * 7776783234670327080968696317^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_374675185994143 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_117033437386147 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7776783234670327080968696317 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_8 : a 56834708374596794164739757590979325764169138633313870659 = 113669416749193588329479515181958651528338043199752969023 ∧ Prefix 56834708374596794164739757590979325764169138633313870659 := by
  exact advance_once 56834708374596794164739757590979325764169138633313870658 113669416749193588329479515181958651528338160233190355170 113669416749193588329479515181958651528338043199752969023 (by decide) state_7.1 state_7.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_9 : a 56834708374596794164739757590979325764169138633313870662 = 113669416749193588329479515181958651528338043199752969020 ∧ Prefix 56834708374596794164739757590979325764169138633313870662 := by
  apply advance_unit_stretch 56834708374596794164739757590979325764169138633313870659 113669416749193588329479515181958651528338043199752969023 3 (by decide) state_8.1 state_8.2 (by decide)
  · have hu : ∀ z : Fin 3, Nat.gcd (113669416749193588329479515181958651528338043199752969023-(z:ℕ)) 341008250247580764988438545545875954585014363666133679365 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_10 : a 56834708374596794164739757590979325764169138633313870663 = 113669416749193588329479515181958651528338043199752969015 ∧ Prefix 56834708374596794164739757590979325764169138633313870663 := by
  exact advance_once 56834708374596794164739757590979325764169138633313870662 113669416749193588329479515181958651528338043199752969020 113669416749193588329479515181958651528338043199752969015 (by decide) state_9.1 state_9.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_11 : a 56834708374596794164739757590979325764169138633313870664 = 113669416749193588329479515181958651528338043199752969014 ∧ Prefix 56834708374596794164739757590979325764169138633313870664 := by
  apply advance_unit_stretch 56834708374596794164739757590979325764169138633313870663 113669416749193588329479515181958651528338043199752969015 1 (by decide) state_10.1 state_10.2 (by decide)
  · have hu : ∀ z : Fin 1, Nat.gcd (113669416749193588329479515181958651528338043199752969015-(z:ℕ)) 341008250247580764988438545545875954585014363666133679357 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_12 : a 56834708374596794164739757590979325764169138633313870665 = 113669416749193588329479515181958651528338043199752969001 ∧ Prefix 56834708374596794164739757590979325764169138633313870665 := by
  exact advance_once 56834708374596794164739757590979325764169138633313870664 113669416749193588329479515181958651528338043199752969014 113669416749193588329479515181958651528338043199752969001 (by decide) state_11.1 state_11.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_13 : a 56834708374596794164739757590979336206915986259883274576 = 113669416749193588329479515181958641085591195573183565090 ∧ Prefix 56834708374596794164739757590979336206915986259883274576 := by
  apply advance_stretch 56834708374596794164739757590979325764169138633313870665 113669416749193588329479515181958651528338043199752969001 10442746847626569403911 (by decide) state_12.1 state_12.2 (by decide)
  · intro q hq hd
    change q ∣ 341008250247580764988438545545875954585014363666133679333 at hd
    have he : 341008250247580764988438545545875954585014363666133679333 = 31328240776946582984063^1 * 10885011152573797450888060851259291^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_31328240776946582984063 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_10885011152573797450888060851259291 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_14 : a 56834708374596794164739757590979336206915986259883274577 = 113669416749193588329479515181958609757350418626600581027 ∧ Prefix 56834708374596794164739757590979336206915986259883274577 := by
  exact advance_once 56834708374596794164739757590979336206915986259883274576 113669416749193588329479515181958641085591195573183565090 113669416749193588329479515181958609757350418626600581027 (by decide) state_13.1 state_13.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_15 : a 56834708374596794164739757590979336206915986259883274578 = 113669416749193588329479515181958609757350418626600581016 ∧ Prefix 56834708374596794164739757590979336206915986259883274578 := by
  exact advance_once 56834708374596794164739757590979336206915986259883274577 113669416749193588329479515181958609757350418626600581027 113669416749193588329479515181958609757350418626600581016 (by decide) state_14.1 state_14.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_16 : a 56834708374596794164739757590979336206915986259883274635 = 113669416749193588329479515181958609757350418626600580959 ∧ Prefix 56834708374596794164739757590979336206915986259883274635 := by
  apply advance_unit_stretch 56834708374596794164739757590979336206915986259883274578 113669416749193588329479515181958609757350418626600581016 57 (by decide) state_15.1 state_15.2 (by decide)
  · have hu : ∀ z : Fin 57, Nat.gcd (113669416749193588329479515181958609757350418626600581016-(z:ℕ)) 341008250247580764988438545545875891928532809772967711189 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_17 : a 56834708374596794164739757590979336206915986259883274636 = 113669416749193588329479515181958609757350418626600580900 ∧ Prefix 56834708374596794164739757590979336206915986259883274636 := by
  exact advance_once 56834708374596794164739757590979336206915986259883274635 113669416749193588329479515181958609757350418626600580959 113669416749193588329479515181958609757350418626600580900 (by decide) state_16.1 state_16.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_18 : a 56834708374596794164739757590979336206915986259883274640 = 113669416749193588329479515181958609757350418626600580896 ∧ Prefix 56834708374596794164739757590979336206915986259883274640 := by
  apply advance_unit_stretch 56834708374596794164739757590979336206915986259883274636 113669416749193588329479515181958609757350418626600580900 4 (by decide) state_17.1 state_17.2 (by decide)
  · have hu : ∀ z : Fin 4, Nat.gcd (113669416749193588329479515181958609757350418626600580900-(z:ℕ)) 341008250247580764988438545545875891928532809772967711073 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_19 : a 56834708374596794164739757590979336206915986259883274641 = 113669416749193588329479515181958609757350418626600580879 ∧ Prefix 56834708374596794164739757590979336206915986259883274641 := by
  exact advance_once 56834708374596794164739757590979336206915986259883274640 113669416749193588329479515181958609757350418626600580896 113669416749193588329479515181958609757350418626600580879 (by decide) state_18.1 state_18.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_20 : a 56834708374596794164739757590979336206915986259883274642 = 113669416749193588329479515181958609757350418626600580878 ∧ Prefix 56834708374596794164739757590979336206915986259883274642 := by
  apply advance_unit_stretch 56834708374596794164739757590979336206915986259883274641 113669416749193588329479515181958609757350418626600580879 1 (by decide) state_19.1 state_19.2 (by decide)
  · have hu : ∀ z : Fin 1, Nat.gcd (113669416749193588329479515181958609757350418626600580879-(z:ℕ)) 341008250247580764988438545545875891928532809772967711041 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_21 : a 56834708374596794164739757590979336206915986259883274643 = 113669416749193588329479515181958609757350418626600580869 ∧ Prefix 56834708374596794164739757590979336206915986259883274643 := by
  exact advance_once 56834708374596794164739757590979336206915986259883274642 113669416749193588329479515181958609757350418626600580878 113669416749193588329479515181958609757350418626600580869 (by decide) state_20.1 state_20.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_22 : a 56834708374596794164739757590979336206915986259883274644 = 113669416749193588329479515181958609757350418626600580868 ∧ Prefix 56834708374596794164739757590979336206915986259883274644 := by
  apply advance_unit_stretch 56834708374596794164739757590979336206915986259883274643 113669416749193588329479515181958609757350418626600580869 1 (by decide) state_21.1 state_21.2 (by decide)
  · have hu : ∀ z : Fin 1, Nat.gcd (113669416749193588329479515181958609757350418626600580869-(z:ℕ)) 341008250247580764988438545545875891928532809772967711025 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_23 : a 56834708374596794164739757590979336206915986259883274645 = 113669416749193588329479515181958609757350418626600580861 ∧ Prefix 56834708374596794164739757590979336206915986259883274645 := by
  exact advance_once 56834708374596794164739757590979336206915986259883274644 113669416749193588329479515181958609757350418626600580868 113669416749193588329479515181958609757350418626600580861 (by decide) state_22.1 state_22.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_24 : a 56834708374596794164739757590979336206915996916392384801 = 113669416749193588329479515181958609757350407970091470705 ∧ Prefix 56834708374596794164739757590979336206915996916392384801 := by
  apply advance_stretch 56834708374596794164739757590979336206915986259883274645 113669416749193588329479515181958609757350418626600580861 10656509110156 (by decide) state_23.1 state_23.2 (by decide)
  · intro q hq hd
    change q ∣ 341008250247580764988438545545875891928532809772967711013 at hd
    have he : 341008250247580764988438545545875891928532809772967711013 = 61425239322203^1 * 796429592803425296001888677^1 * 6970607679383123^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_61425239322203 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_796429592803425296001888677 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_6970607679383123 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_25 : a 56834708374596794164739757590979336206915996916392384802 = 113669416749193588329479515181958609757350346544852148502 ∧ Prefix 56834708374596794164739757590979336206915996916392384802 := by
  exact advance_once 56834708374596794164739757590979336206915996916392384801 113669416749193588329479515181958609757350407970091470705 113669416749193588329479515181958609757350346544852148502 (by decide) state_24.1 state_24.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_26 : a 56834708374596794164739757590979336206915996916392384803 = 113669416749193588329479515181958609757350346544852148501 ∧ Prefix 56834708374596794164739757590979336206915996916392384803 := by
  apply advance_unit_stretch 56834708374596794164739757590979336206915996916392384802 113669416749193588329479515181958609757350346544852148502 1 (by decide) state_25.1 state_25.2 (by decide)
  · have hu : ∀ z : Fin 1, Nat.gcd (113669416749193588329479515181958609757350346544852148502-(z:ℕ)) 341008250247580764988438545545875891928532686922489066609 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_27 : a 56834708374596794164739757590979336206915996916392384804 = 113669416749193588329479515181958609757350346544852148498 ∧ Prefix 56834708374596794164739757590979336206915996916392384804 := by
  exact advance_once 56834708374596794164739757590979336206915996916392384803 113669416749193588329479515181958609757350346544852148501 113669416749193588329479515181958609757350346544852148498 (by decide) state_26.1 state_26.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_28 : a 56834708374596794164739757590979336206915996916392384807 = 113669416749193588329479515181958609757350346544852148495 ∧ Prefix 56834708374596794164739757590979336206915996916392384807 := by
  apply advance_unit_stretch 56834708374596794164739757590979336206915996916392384804 113669416749193588329479515181958609757350346544852148498 3 (by decide) state_27.1 state_27.2 (by decide)
  · have hu : ∀ z : Fin 3, Nat.gcd (113669416749193588329479515181958609757350346544852148498-(z:ℕ)) 341008250247580764988438545545875891928532686922489066605 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_29 : a 56834708374596794164739757590979336206915996916392384808 = 113669416749193588329479515181958609757350346544852148490 ∧ Prefix 56834708374596794164739757590979336206915996916392384808 := by
  exact advance_once 56834708374596794164739757590979336206915996916392384807 113669416749193588329479515181958609757350346544852148495 113669416749193588329479515181958609757350346544852148490 (by decide) state_28.1 state_28.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_30 : a 56834708374596794164739757590979336206915996916392384809 = 113669416749193588329479515181958609757350346544852148489 ∧ Prefix 56834708374596794164739757590979336206915996916392384809 := by
  apply advance_unit_stretch 56834708374596794164739757590979336206915996916392384808 113669416749193588329479515181958609757350346544852148490 1 (by decide) state_29.1 state_29.2 (by decide)
  · have hu : ∀ z : Fin 1, Nat.gcd (113669416749193588329479515181958609757350346544852148490-(z:ℕ)) 341008250247580764988438545545875891928532686922489066597 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_31 : a 56834708374596794164739757590979336206915996916392384810 = 113669416749193588329479515181958609757350346544852148486 ∧ Prefix 56834708374596794164739757590979336206915996916392384810 := by
  exact advance_once 56834708374596794164739757590979336206915996916392384809 113669416749193588329479515181958609757350346544852148489 113669416749193588329479515181958609757350346544852148486 (by decide) state_30.1 state_30.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_32 : a 56834708374596794164739757590979336206915996916392384814 = 113669416749193588329479515181958609757350346544852148482 ∧ Prefix 56834708374596794164739757590979336206915996916392384814 := by
  apply advance_unit_stretch 56834708374596794164739757590979336206915996916392384810 113669416749193588329479515181958609757350346544852148486 4 (by decide) state_31.1 state_31.2 (by decide)
  · have hu : ∀ z : Fin 4, Nat.gcd (113669416749193588329479515181958609757350346544852148486-(z:ℕ)) 341008250247580764988438545545875891928532686922489066593 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_33 : a 56834708374596794164739757590979336206915996916392384815 = 113669416749193588329479515181958609757350346544852148475 ∧ Prefix 56834708374596794164739757590979336206915996916392384815 := by
  exact advance_once 56834708374596794164739757590979336206915996916392384814 113669416749193588329479515181958609757350346544852148482 113669416749193588329479515181958609757350346544852148475 (by decide) state_32.1 state_32.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_34 : a 56834708374596794164739757590979336206915996916392384831 = 113669416749193588329479515181958609757350346544852148459 ∧ Prefix 56834708374596794164739757590979336206915996916392384831 := by
  apply advance_unit_stretch 56834708374596794164739757590979336206915996916392384815 113669416749193588329479515181958609757350346544852148475 16 (by decide) state_33.1 state_33.2 (by decide)
  · have hu : ∀ z : Fin 16, Nat.gcd (113669416749193588329479515181958609757350346544852148475-(z:ℕ)) 341008250247580764988438545545875891928532686922489066581 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_35 : a 56834708374596794164739757590979336206915996916392384832 = 113669416749193588329479515181958609757350346544852148440 ∧ Prefix 56834708374596794164739757590979336206915996916392384832 := by
  exact advance_once 56834708374596794164739757590979336206915996916392384831 113669416749193588329479515181958609757350346544852148459 113669416749193588329479515181958609757350346544852148440 (by decide) state_34.1 state_34.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_36 : a 56834708374596794164739757590979336206915996916392384833 = 113669416749193588329479515181958609757350346544852148435 ∧ Prefix 56834708374596794164739757590979336206915996916392384833 := by
  exact advance_once 56834708374596794164739757590979336206915996916392384832 113669416749193588329479515181958609757350346544852148440 113669416749193588329479515181958609757350346544852148435 (by decide) state_35.1 state_35.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_37 : a 56834708374596794164739757590979336206915996916392384834 = 113669416749193588329479515181958609757350346544852148432 ∧ Prefix 56834708374596794164739757590979336206915996916392384834 := by
  exact advance_once 56834708374596794164739757590979336206915996916392384833 113669416749193588329479515181958609757350346544852148435 113669416749193588329479515181958609757350346544852148432 (by decide) state_36.1 state_36.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_38 : a 56834708374596794164739757590979336206915996916392387548 = 113669416749193588329479515181958609757350346544852145718 ∧ Prefix 56834708374596794164739757590979336206915996916392387548 := by
  apply advance_unit_stretch 56834708374596794164739757590979336206915996916392384834 113669416749193588329479515181958609757350346544852148432 2714 (by decide) state_37.1 state_37.2 (by decide)
  · have hu : ∀ z : Fin 2714, Nat.gcd (113669416749193588329479515181958609757350346544852148432-(z:ℕ)) 341008250247580764988438545545875891928532686922489066533 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_39 : a 56834708374596794164739757590979336206915996916392387549 = 113669416749193588329479515181958609757350346544852142219 ∧ Prefix 56834708374596794164739757590979336206915996916392387549 := by
  exact advance_once 56834708374596794164739757590979336206915996916392387548 113669416749193588329479515181958609757350346544852145718 113669416749193588329479515181958609757350346544852142219 (by decide) state_38.1 state_38.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_40 : a 56834708374596794164739757590979336206915996916392387550 = 113669416749193588329479515181958609757350346544852142218 ∧ Prefix 56834708374596794164739757590979336206915996916392387550 := by
  apply advance_unit_stretch 56834708374596794164739757590979336206915996916392387549 113669416749193588329479515181958609757350346544852142219 1 (by decide) state_39.1 state_39.2 (by decide)
  · have hu : ∀ z : Fin 1, Nat.gcd (113669416749193588329479515181958609757350346544852142219-(z:ℕ)) 341008250247580764988438545545875891928532686922489059537 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_41 : a 56834708374596794164739757590979336206915996916392387551 = 113669416749193588329479515181958609757350346544852142201 ∧ Prefix 56834708374596794164739757590979336206915996916392387551 := by
  exact advance_once 56834708374596794164739757590979336206915996916392387550 113669416749193588329479515181958609757350346544852142218 113669416749193588329479515181958609757350346544852142201 (by decide) state_40.1 state_40.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_42 : a 56834708374596794164739757590979336206915996916392387552 = 113669416749193588329479515181958609757350346544852142192 ∧ Prefix 56834708374596794164739757590979336206915996916392387552 := by
  exact advance_once 56834708374596794164739757590979336206915996916392387551 113669416749193588329479515181958609757350346544852142201 113669416749193588329479515181958609757350346544852142192 (by decide) state_41.1 state_41.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_43 : a 56834708374596794164739757590979336206915996916392579867 = 113669416749193588329479515181958609757350346544851949877 ∧ Prefix 56834708374596794164739757590979336206915996916392579867 := by
  apply advance_stretch 56834708374596794164739757590979336206915996916392387552 113669416749193588329479515181958609757350346544852142192 192315 (by decide) state_42.1 state_42.2 (by decide)
  · intro q hq hd
    change q ∣ 341008250247580764988438545545875891928532686922489059489 at hd
    have he : 341008250247580764988438545545875891928532686922489059489 = 362347^1 * 899849^1 * 1045852834912371400702972730789205027273455563^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_362347 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_899849 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1045852834912371400702972730789205027273455563 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_44 : a 56834708374596794164739757590979336206915996916392579868 = 113669416749193588329479515181958609757350346544851587530 ∧ Prefix 56834708374596794164739757590979336206915996916392579868 := by
  exact advance_once 56834708374596794164739757590979336206915996916392579867 113669416749193588329479515181958609757350346544851949877 113669416749193588329479515181958609757350346544851587530 (by decide) state_43.1 state_43.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_45 : a 56834708374596794164739757590979336206915996916392579873 = 113669416749193588329479515181958609757350346544851587525 ∧ Prefix 56834708374596794164739757590979336206915996916392579873 := by
  apply advance_unit_stretch 56834708374596794164739757590979336206915996916392579868 113669416749193588329479515181958609757350346544851587530 5 (by decide) state_44.1 state_44.2 (by decide)
  · have hu : ∀ z : Fin 5, Nat.gcd (113669416749193588329479515181958609757350346544851587530-(z:ℕ)) 341008250247580764988438545545875891928532686922488334797 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_46 : a 56834708374596794164739757590979336206915996916392579874 = 113669416749193588329479515181958609757350346544851587502 ∧ Prefix 56834708374596794164739757590979336206915996916392579874 := by
  exact advance_once 56834708374596794164739757590979336206915996916392579873 113669416749193588329479515181958609757350346544851587525 113669416749193588329479515181958609757350346544851587502 (by decide) state_45.1 state_45.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_47 : a 56834708374596794164739757590979336206915996916392579875 = 113669416749193588329479515181958609757350346544851587501 ∧ Prefix 56834708374596794164739757590979336206915996916392579875 := by
  apply advance_unit_stretch 56834708374596794164739757590979336206915996916392579874 113669416749193588329479515181958609757350346544851587502 1 (by decide) state_46.1 state_46.2 (by decide)
  · have hu : ∀ z : Fin 1, Nat.gcd (113669416749193588329479515181958609757350346544851587502-(z:ℕ)) 341008250247580764988438545545875891928532686922488334753 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_48 : a 56834708374596794164739757590979336206915996916392579876 = 113669416749193588329479515181958609757350346544851587498 ∧ Prefix 56834708374596794164739757590979336206915996916392579876 := by
  exact advance_once 56834708374596794164739757590979336206915996916392579875 113669416749193588329479515181958609757350346544851587501 113669416749193588329479515181958609757350346544851587498 (by decide) state_47.1 state_47.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_49 : a 56834708374596794164739757590979336206915996916392579877 = 113669416749193588329479515181958609757350346544851587487 ∧ Prefix 56834708374596794164739757590979336206915996916392579877 := by
  exact advance_once 56834708374596794164739757590979336206915996916392579876 113669416749193588329479515181958609757350346544851587498 113669416749193588329479515181958609757350346544851587487 (by decide) state_48.1 state_48.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_50 : a 56834708374596794164739757590979336206915996916392579878 = 113669416749193588329479515181958609757350346544851587486 ∧ Prefix 56834708374596794164739757590979336206915996916392579878 := by
  apply advance_unit_stretch 56834708374596794164739757590979336206915996916392579877 113669416749193588329479515181958609757350346544851587487 1 (by decide) state_49.1 state_49.2 (by decide)
  · have hu : ∀ z : Fin 1, Nat.gcd (113669416749193588329479515181958609757350346544851587487-(z:ℕ)) 341008250247580764988438545545875891928532686922488334729 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_51 : a 56834708374596794164739757590979336206915996916392579879 = 113669416749193588329479515181958609757350346544851587447 ∧ Prefix 56834708374596794164739757590979336206915996916392579879 := by
  exact advance_once 56834708374596794164739757590979336206915996916392579878 113669416749193588329479515181958609757350346544851587486 113669416749193588329479515181958609757350346544851587447 (by decide) state_50.1 state_50.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_52 : a 56834708374596794164739757590979336206915996916392579921 = 113669416749193588329479515181958609757350346544851587405 ∧ Prefix 56834708374596794164739757590979336206915996916392579921 := by
  apply advance_unit_stretch 56834708374596794164739757590979336206915996916392579879 113669416749193588329479515181958609757350346544851587447 42 (by decide) state_51.1 state_51.2 (by decide)
  · have hu : ∀ z : Fin 42, Nat.gcd (113669416749193588329479515181958609757350346544851587447-(z:ℕ)) 341008250247580764988438545545875891928532686922488334653 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_53 : a 56834708374596794164739757590979336206915996916392579922 = 113669416749193588329479515181958609757350346544851587362 ∧ Prefix 56834708374596794164739757590979336206915996916392579922 := by
  exact advance_once 56834708374596794164739757590979336206915996916392579921 113669416749193588329479515181958609757350346544851587405 113669416749193588329479515181958609757350346544851587362 (by decide) state_52.1 state_52.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_54 : a 56834708374596794164739757590979336206915996916392579924 = 113669416749193588329479515181958609757350346544851587360 ∧ Prefix 56834708374596794164739757590979336206915996916392579924 := by
  apply advance_unit_stretch 56834708374596794164739757590979336206915996916392579922 113669416749193588329479515181958609757350346544851587362 2 (by decide) state_53.1 state_53.2 (by decide)
  · have hu : ∀ z : Fin 2, Nat.gcd (113669416749193588329479515181958609757350346544851587362-(z:ℕ)) 341008250247580764988438545545875891928532686922488334569 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_55 : a 56834708374596794164739757590979336206915996916392579925 = 113669416749193588329479515181958609757350346544851587329 ∧ Prefix 56834708374596794164739757590979336206915996916392579925 := by
  exact advance_once 56834708374596794164739757590979336206915996916392579924 113669416749193588329479515181958609757350346544851587360 113669416749193588329479515181958609757350346544851587329 (by decide) state_54.1 state_54.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_56 : a 56834708374596794164739757590979336206915996916392579975 = 113669416749193588329479515181958609757350346544851587279 ∧ Prefix 56834708374596794164739757590979336206915996916392579975 := by
  apply advance_unit_stretch 56834708374596794164739757590979336206915996916392579925 113669416749193588329479515181958609757350346544851587329 50 (by decide) state_55.1 state_55.2 (by decide)
  · have hu : ∀ z : Fin 50, Nat.gcd (113669416749193588329479515181958609757350346544851587329-(z:ℕ)) 341008250247580764988438545545875891928532686922488334509 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_57 : a 56834708374596794164739757590979336206915996916392579976 = 113669416749193588329479515181958609757350346544851587208 ∧ Prefix 56834708374596794164739757590979336206915996916392579976 := by
  exact advance_once 56834708374596794164739757590979336206915996916392579975 113669416749193588329479515181958609757350346544851587279 113669416749193588329479515181958609757350346544851587208 (by decide) state_56.1 state_56.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_58 : a 56834708374596794164739757590979336206915996916392579977 = 113669416749193588329479515181958609757350346544851587207 ∧ Prefix 56834708374596794164739757590979336206915996916392579977 := by
  apply advance_unit_stretch 56834708374596794164739757590979336206915996916392579976 113669416749193588329479515181958609757350346544851587208 1 (by decide) state_57.1 state_57.2 (by decide)
  · have hu : ∀ z : Fin 1, Nat.gcd (113669416749193588329479515181958609757350346544851587208-(z:ℕ)) 341008250247580764988438545545875891928532686922488334369 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_59 : a 56834708374596794164739757590979336206915996916392579978 = 113669416749193588329479515181958609757350346544851587204 ∧ Prefix 56834708374596794164739757590979336206915996916392579978 := by
  exact advance_once 56834708374596794164739757590979336206915996916392579977 113669416749193588329479515181958609757350346544851587207 113669416749193588329479515181958609757350346544851587204 (by decide) state_58.1 state_58.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_60 : a 56834708374596794164739757590979336206915996916392579981 = 113669416749193588329479515181958609757350346544851587201 ∧ Prefix 56834708374596794164739757590979336206915996916392579981 := by
  apply advance_unit_stretch 56834708374596794164739757590979336206915996916392579978 113669416749193588329479515181958609757350346544851587204 3 (by decide) state_59.1 state_59.2 (by decide)
  · have hu : ∀ z : Fin 3, Nat.gcd (113669416749193588329479515181958609757350346544851587204-(z:ℕ)) 341008250247580764988438545545875891928532686922488334365 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_61 : a 56834708374596794164739757590979336206915996916392579982 = 113669416749193588329479515181958609757350346544851587194 ∧ Prefix 56834708374596794164739757590979336206915996916392579982 := by
  exact advance_once 56834708374596794164739757590979336206915996916392579981 113669416749193588329479515181958609757350346544851587201 113669416749193588329479515181958609757350346544851587194 (by decide) state_60.1 state_60.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_62 : a 56834708374596794164739757590979336206915996916392579986 = 113669416749193588329479515181958609757350346544851587190 ∧ Prefix 56834708374596794164739757590979336206915996916392579986 := by
  apply advance_unit_stretch 56834708374596794164739757590979336206915996916392579982 113669416749193588329479515181958609757350346544851587194 4 (by decide) state_61.1 state_61.2 (by decide)
  · have hu : ∀ z : Fin 4, Nat.gcd (113669416749193588329479515181958609757350346544851587194-(z:ℕ)) 341008250247580764988438545545875891928532686922488334353 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_63 : a 56834708374596794164739757590979336206915996916392579987 = 113669416749193588329479515181958609757350346544851587179 ∧ Prefix 56834708374596794164739757590979336206915996916392579987 := by
  exact advance_once 56834708374596794164739757590979336206915996916392579986 113669416749193588329479515181958609757350346544851587190 113669416749193588329479515181958609757350346544851587179 (by decide) state_62.1 state_62.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_64 : a 56834708374596794164739757590979336206915996916392579989 = 113669416749193588329479515181958609757350346544851587177 ∧ Prefix 56834708374596794164739757590979336206915996916392579989 := by
  apply advance_unit_stretch 56834708374596794164739757590979336206915996916392579987 113669416749193588329479515181958609757350346544851587179 2 (by decide) state_63.1 state_63.2 (by decide)
  · have hu : ∀ z : Fin 2, Nat.gcd (113669416749193588329479515181958609757350346544851587179-(z:ℕ)) 341008250247580764988438545545875891928532686922488334333 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_65 : a 56834708374596794164739757590979336206915996916392579990 = 113669416749193588329479515181958609757350346544851587174 ∧ Prefix 56834708374596794164739757590979336206915996916392579990 := by
  exact advance_once 56834708374596794164739757590979336206915996916392579989 113669416749193588329479515181958609757350346544851587177 113669416749193588329479515181958609757350346544851587174 (by decide) state_64.1 state_64.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_66 : a 56834708374596794164739757590979336206915996916392580058 = 113669416749193588329479515181958609757350346544851587106 ∧ Prefix 56834708374596794164739757590979336206915996916392580058 := by
  apply advance_unit_stretch 56834708374596794164739757590979336206915996916392579990 113669416749193588329479515181958609757350346544851587174 68 (by decide) state_65.1 state_65.2 (by decide)
  · have hu : ∀ z : Fin 68, Nat.gcd (113669416749193588329479515181958609757350346544851587174-(z:ℕ)) 341008250247580764988438545545875891928532686922488334329 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_67 : a 56834708374596794164739757590979336206915996916392580059 = 113669416749193588329479515181958609757350346544851587003 ∧ Prefix 56834708374596794164739757590979336206915996916392580059 := by
  exact advance_once 56834708374596794164739757590979336206915996916392580058 113669416749193588329479515181958609757350346544851587106 113669416749193588329479515181958609757350346544851587003 (by decide) state_66.1 state_66.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_68 : a 56834708374596794164739757590979336206915996916392580062 = 113669416749193588329479515181958609757350346544851587000 ∧ Prefix 56834708374596794164739757590979336206915996916392580062 := by
  apply advance_unit_stretch 56834708374596794164739757590979336206915996916392580059 113669416749193588329479515181958609757350346544851587003 3 (by decide) state_67.1 state_67.2 (by decide)
  · have hu : ∀ z : Fin 3, Nat.gcd (113669416749193588329479515181958609757350346544851587003-(z:ℕ)) 341008250247580764988438545545875891928532686922488334125 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_69 : a 56834708374596794164739757590979336206915996916392580063 = 113669416749193588329479515181958609757350346544851586875 ∧ Prefix 56834708374596794164739757590979336206915996916392580063 := by
  exact advance_once 56834708374596794164739757590979336206915996916392580062 113669416749193588329479515181958609757350346544851587000 113669416749193588329479515181958609757350346544851586875 (by decide) state_68.1 state_68.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_70 : a 56834708374596794164739757590979336206915996916392580064 = 113669416749193588329479515181958609757350346544851586874 ∧ Prefix 56834708374596794164739757590979336206915996916392580064 := by
  apply advance_unit_stretch 56834708374596794164739757590979336206915996916392580063 113669416749193588329479515181958609757350346544851586875 1 (by decide) state_69.1 state_69.2 (by decide)
  · have hu : ∀ z : Fin 1, Nat.gcd (113669416749193588329479515181958609757350346544851586875-(z:ℕ)) 341008250247580764988438545545875891928532686922488333877 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_71 : a 56834708374596794164739757590979336206915996916392580065 = 113669416749193588329479515181958609757350346544851586871 ∧ Prefix 56834708374596794164739757590979336206915996916392580065 := by
  exact advance_once 56834708374596794164739757590979336206915996916392580064 113669416749193588329479515181958609757350346544851586874 113669416749193588329479515181958609757350346544851586871 (by decide) state_70.1 state_70.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_72 : a 56834708374596794164739757590979336206915996916392580113 = 113669416749193588329479515181958609757350346544851586823 ∧ Prefix 56834708374596794164739757590979336206915996916392580113 := by
  apply advance_unit_stretch 56834708374596794164739757590979336206915996916392580065 113669416749193588329479515181958609757350346544851586871 48 (by decide) state_71.1 state_71.2 (by decide)
  · have hu : ∀ z : Fin 48, Nat.gcd (113669416749193588329479515181958609757350346544851586871-(z:ℕ)) 341008250247580764988438545545875891928532686922488333873 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_73 : a 56834708374596794164739757590979336206915996916392580114 = 113669416749193588329479515181958609757350346544851586756 ∧ Prefix 56834708374596794164739757590979336206915996916392580114 := by
  exact advance_once 56834708374596794164739757590979336206915996916392580113 113669416749193588329479515181958609757350346544851586823 113669416749193588329479515181958609757350346544851586756 (by decide) state_72.1 state_72.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_74 : a 56834708374596794164739757590979336206915996916392580124 = 113669416749193588329479515181958609757350346544851586746 ∧ Prefix 56834708374596794164739757590979336206915996916392580124 := by
  apply advance_unit_stretch 56834708374596794164739757590979336206915996916392580114 113669416749193588329479515181958609757350346544851586756 10 (by decide) state_73.1 state_73.2 (by decide)
  · have hu : ∀ z : Fin 10, Nat.gcd (113669416749193588329479515181958609757350346544851586756-(z:ℕ)) 341008250247580764988438545545875891928532686922488333741 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_75 : a 56834708374596794164739757590979336206915996916392580125 = 113669416749193588329479515181958609757350346544851586717 ∧ Prefix 56834708374596794164739757590979336206915996916392580125 := by
  exact advance_once 56834708374596794164739757590979336206915996916392580124 113669416749193588329479515181958609757350346544851586746 113669416749193588329479515181958609757350346544851586717 (by decide) state_74.1 state_74.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_76 : a 56834708374596794164739757590979336206915996916392580127 = 113669416749193588329479515181958609757350346544851586715 ∧ Prefix 56834708374596794164739757590979336206915996916392580127 := by
  apply advance_unit_stretch 56834708374596794164739757590979336206915996916392580125 113669416749193588329479515181958609757350346544851586717 2 (by decide) state_75.1 state_75.2 (by decide)
  · have hu : ∀ z : Fin 2, Nat.gcd (113669416749193588329479515181958609757350346544851586717-(z:ℕ)) 341008250247580764988438545545875891928532686922488333685 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_77 : a 56834708374596794164739757590979336206915996916392580128 = 113669416749193588329479515181958609757350346544851586700 ∧ Prefix 56834708374596794164739757590979336206915996916392580128 := by
  exact advance_once 56834708374596794164739757590979336206915996916392580127 113669416749193588329479515181958609757350346544851586715 113669416749193588329479515181958609757350346544851586700 (by decide) state_76.1 state_76.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_78 : a 56834708374596794164739757590979336206915996916392580188 = 113669416749193588329479515181958609757350346544851586640 ∧ Prefix 56834708374596794164739757590979336206915996916392580188 := by
  apply advance_unit_stretch 56834708374596794164739757590979336206915996916392580128 113669416749193588329479515181958609757350346544851586700 60 (by decide) state_77.1 state_77.2 (by decide)
  · have hu : ∀ z : Fin 60, Nat.gcd (113669416749193588329479515181958609757350346544851586700-(z:ℕ)) 341008250247580764988438545545875891928532686922488333657 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_79 : a 56834708374596794164739757590979336206915996916392580189 = 113669416749193588329479515181958609757350346544851586569 ∧ Prefix 56834708374596794164739757590979336206915996916392580189 := by
  exact advance_once 56834708374596794164739757590979336206915996916392580188 113669416749193588329479515181958609757350346544851586640 113669416749193588329479515181958609757350346544851586569 (by decide) state_78.1 state_78.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_80 : a 56834708374596794164739757590979336206915996916392580190 = 113669416749193588329479515181958609757350346544851586568 ∧ Prefix 56834708374596794164739757590979336206915996916392580190 := by
  apply advance_unit_stretch 56834708374596794164739757590979336206915996916392580189 113669416749193588329479515181958609757350346544851586569 1 (by decide) state_79.1 state_79.2 (by decide)
  · have hu : ∀ z : Fin 1, Nat.gcd (113669416749193588329479515181958609757350346544851586569-(z:ℕ)) 341008250247580764988438545545875891928532686922488333517 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_81 : a 56834708374596794164739757590979336206915996916392580191 = 113669416749193588329479515181958609757350346544851586565 ∧ Prefix 56834708374596794164739757590979336206915996916392580191 := by
  exact advance_once 56834708374596794164739757590979336206915996916392580190 113669416749193588329479515181958609757350346544851586568 113669416749193588329479515181958609757350346544851586565 (by decide) state_80.1 state_80.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_82 : a 56834708374596794164739757590979380663019567439181845371 = 113669416749193588329479515181958565301246776022062321385 ∧ Prefix 56834708374596794164739757590979380663019567439181845371 := by
  apply advance_stretch 56834708374596794164739757590979336206915996916392580191 113669416749193588329479515181958609757350346544851586565 44456103570522789265180 (by decide) state_81.1 state_81.2 (by decide)
  · intro q hq hd
    change q ∣ 341008250247580764988438545545875891928532686922488333513 at hd
    have he : 341008250247580764988438545545875891928532686922488333513 = 98012396179428150684679^1 * 3479235928721790420287205807158447^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_98012396179428150684679 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3479235928721790420287205807158447 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_83 : a 56834708374596794164739757590979380663019567439181845372 = 113669416749193588329479515181958467288850596593911636706 ∧ Prefix 56834708374596794164739757590979380663019567439181845372 := by
  exact advance_once 56834708374596794164739757590979380663019567439181845371 113669416749193588329479515181958565301246776022062321385 113669416749193588329479515181958467288850596593911636706 (by decide) state_82.1 state_82.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_84 : a 56834708374596794164739757590979380663019567439181845374 = 113669416749193588329479515181958467288850596593911636704 ∧ Prefix 56834708374596794164739757590979380663019567439181845374 := by
  apply advance_unit_stretch 56834708374596794164739757590979380663019567439181845372 113669416749193588329479515181958467288850596593911636706 2 (by decide) state_83.1 state_83.2 (by decide)
  · have hu : ∀ z : Fin 2, Nat.gcd (113669416749193588329479515181958467288850596593911636706-(z:ℕ)) 341008250247580764988438545545875695903740328066186964157 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_85 : a 56834708374596794164739757590979380663019567439181845375 = 113669416749193588329479515181958467288850596593911636697 ∧ Prefix 56834708374596794164739757590979380663019567439181845375 := by
  exact advance_once 56834708374596794164739757590979380663019567439181845374 113669416749193588329479515181958467288850596593911636704 113669416749193588329479515181958467288850596593911636697 (by decide) state_84.1 state_84.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_86 : a 56834708374596794164739757590979380663019567439181845377 = 113669416749193588329479515181958467288850596593911636695 ∧ Prefix 56834708374596794164739757590979380663019567439181845377 := by
  apply advance_unit_stretch 56834708374596794164739757590979380663019567439181845375 113669416749193588329479515181958467288850596593911636697 2 (by decide) state_85.1 state_85.2 (by decide)
  · have hu : ∀ z : Fin 2, Nat.gcd (113669416749193588329479515181958467288850596593911636697-(z:ℕ)) 341008250247580764988438545545875695903740328066186964145 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_87 : a 56834708374596794164739757590979380663019567439181845378 = 113669416749193588329479515181958467288850596593911636690 ∧ Prefix 56834708374596794164739757590979380663019567439181845378 := by
  exact advance_once 56834708374596794164739757590979380663019567439181845377 113669416749193588329479515181958467288850596593911636695 113669416749193588329479515181958467288850596593911636690 (by decide) state_86.1 state_86.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_88 : a 56834708374596794164739757590979380663019567439181845379 = 113669416749193588329479515181958467288850596593911636687 ∧ Prefix 56834708374596794164739757590979380663019567439181845379 := by
  exact advance_once 56834708374596794164739757590979380663019567439181845378 113669416749193588329479515181958467288850596593911636690 113669416749193588329479515181958467288850596593911636687 (by decide) state_87.1 state_87.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_89 : a 56834708374596794164739757590979380663019567439182698488 = 113669416749193588329479515181958467288850596593910783578 ∧ Prefix 56834708374596794164739757590979380663019567439182698488 := by
  apply advance_stretch 56834708374596794164739757590979380663019567439181845379 113669416749193588329479515181958467288850596593911636687 853109 (by decide) state_88.1 state_88.2 (by decide)
  · intro q hq hd
    change q ∣ 341008250247580764988438545545875695903740328066186964133 at hd
    have he : 341008250247580764988438545545875695903740328066186964133 = 987851^1 * 345202110690357923399822995113509725559563464597583^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_987851 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_345202110690357923399822995113509725559563464597583 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_90 : a 56834708374596794164739757590979380663019567439182698489 = 113669416749193588329479515181958467288850596593909795727 ∧ Prefix 56834708374596794164739757590979380663019567439182698489 := by
  exact advance_once 56834708374596794164739757590979380663019567439182698488 113669416749193588329479515181958467288850596593910783578 113669416749193588329479515181958467288850596593909795727 (by decide) state_89.1 state_89.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_91 : a 56834708374596794164739757590979380663019567439182698491 = 113669416749193588329479515181958467288850596593909795725 ∧ Prefix 56834708374596794164739757590979380663019567439182698491 := by
  apply advance_unit_stretch 56834708374596794164739757590979380663019567439182698489 113669416749193588329479515181958467288850596593909795727 2 (by decide) state_90.1 state_90.2 (by decide)
  · have hu : ∀ z : Fin 2, Nat.gcd (113669416749193588329479515181958467288850596593909795727-(z:ℕ)) 341008250247580764988438545545875695903740328066184988433 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_92 : a 56834708374596794164739757590979380663019567439182698492 = 113669416749193588329479515181958467288850596593909795716 ∧ Prefix 56834708374596794164739757590979380663019567439182698492 := by
  exact advance_once 56834708374596794164739757590979380663019567439182698491 113669416749193588329479515181958467288850596593909795725 113669416749193588329479515181958467288850596593909795716 (by decide) state_91.1 state_91.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_93 : a 56834708374596794164739757590979380663019567439307897679 = 113669416749193588329479515181958467288850596593784596529 ∧ Prefix 56834708374596794164739757590979380663019567439307897679 := by
  apply advance_stretch 56834708374596794164739757590979380663019567439182698492 113669416749193588329479515181958467288850596593909795716 125199187 (by decide) state_92.1 state_92.2 (by decide)
  · intro q hq hd
    change q ∣ 341008250247580764988438545545875695903740328066184988417 at hd
    have he : 341008250247580764988438545545875695903740328066184988417 = 295762969^1 * 155732400850495921075103^1 * 7403585737612807830706231^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_295762969 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_155732400850495921075103 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7403585737612807830706231 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_94 : a 56834708374596794164739757590979380663019567439307897680 = 113669416749193588329479515181958467288850596593488833560 ∧ Prefix 56834708374596794164739757590979380663019567439307897680 := by
  exact advance_once 56834708374596794164739757590979380663019567439307897679 113669416749193588329479515181958467288850596593784596529 113669416749193588329479515181958467288850596593488833560 (by decide) state_93.1 state_93.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_95 : a 56834708374596794164739757590979380663019567439307897687 = 113669416749193588329479515181958467288850596593488833553 ∧ Prefix 56834708374596794164739757590979380663019567439307897687 := by
  apply advance_unit_stretch 56834708374596794164739757590979380663019567439307897680 113669416749193588329479515181958467288850596593488833560 7 (by decide) state_94.1 state_94.2 (by decide)
  · have hu : ∀ z : Fin 7, Nat.gcd (113669416749193588329479515181958467288850596593488833560-(z:ℕ)) 341008250247580764988438545545875695903740328065593462481 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_96 : a 56834708374596794164739757590979380663019567439307897688 = 113669416749193588329479515181958467288850596593488833524 ∧ Prefix 56834708374596794164739757590979380663019567439307897688 := by
  exact advance_once 56834708374596794164739757590979380663019567439307897687 113669416749193588329479515181958467288850596593488833553 113669416749193588329479515181958467288850596593488833524 (by decide) state_95.1 state_95.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_97 : a 56834708374596794164739757590979380663019567439307897689 = 113669416749193588329479515181958467288850596593488833523 ∧ Prefix 56834708374596794164739757590979380663019567439307897689 := by
  apply advance_unit_stretch 56834708374596794164739757590979380663019567439307897688 113669416749193588329479515181958467288850596593488833524 1 (by decide) state_96.1 state_96.2 (by decide)
  · have hu : ∀ z : Fin 1, Nat.gcd (113669416749193588329479515181958467288850596593488833524-(z:ℕ)) 341008250247580764988438545545875695903740328065593462425 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_98 : a 56834708374596794164739757590979380663019567439307897690 = 113669416749193588329479515181958467288850596593488833514 ∧ Prefix 56834708374596794164739757590979380663019567439307897690 := by
  exact advance_once 56834708374596794164739757590979380663019567439307897689 113669416749193588329479515181958467288850596593488833523 113669416749193588329479515181958467288850596593488833514 (by decide) state_97.1 state_97.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_99 : a 56834708374596794164739757590979380663019567439307897692 = 113669416749193588329479515181958467288850596593488833512 ∧ Prefix 56834708374596794164739757590979380663019567439307897692 := by
  apply advance_unit_stretch 56834708374596794164739757590979380663019567439307897690 113669416749193588329479515181958467288850596593488833514 2 (by decide) state_98.1 state_98.2 (by decide)
  · have hu : ∀ z : Fin 2, Nat.gcd (113669416749193588329479515181958467288850596593488833514-(z:ℕ)) 341008250247580764988438545545875695903740328065593462409 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_100 : a 56834708374596794164739757590979380663019567439307897693 = 113669416749193588329479515181958467288850596593488833435 ∧ Prefix 56834708374596794164739757590979380663019567439307897693 := by
  exact advance_once 56834708374596794164739757590979380663019567439307897692 113669416749193588329479515181958467288850596593488833512 113669416749193588329479515181958467288850596593488833435 (by decide) state_99.1 state_99.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_101 : a 56834708374596794164739757590979380663019567439307897695 = 113669416749193588329479515181958467288850596593488833433 ∧ Prefix 56834708374596794164739757590979380663019567439307897695 := by
  apply advance_unit_stretch 56834708374596794164739757590979380663019567439307897693 113669416749193588329479515181958467288850596593488833435 2 (by decide) state_100.1 state_100.2 (by decide)
  · have hu : ∀ z : Fin 2, Nat.gcd (113669416749193588329479515181958467288850596593488833435-(z:ℕ)) 341008250247580764988438545545875695903740328065593462257 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_102 : a 56834708374596794164739757590979380663019567439307897696 = 113669416749193588329479515181958467288850596593488833430 ∧ Prefix 56834708374596794164739757590979380663019567439307897696 := by
  exact advance_once 56834708374596794164739757590979380663019567439307897695 113669416749193588329479515181958467288850596593488833433 113669416749193588329479515181958467288850596593488833430 (by decide) state_101.1 state_101.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_103 : a 56834708374596794164739757590979380663019567439307897700 = 113669416749193588329479515181958467288850596593488833426 ∧ Prefix 56834708374596794164739757590979380663019567439307897700 := by
  apply advance_unit_stretch 56834708374596794164739757590979380663019567439307897696 113669416749193588329479515181958467288850596593488833430 4 (by decide) state_102.1 state_102.2 (by decide)
  · have hu : ∀ z : Fin 4, Nat.gcd (113669416749193588329479515181958467288850596593488833430-(z:ℕ)) 341008250247580764988438545545875695903740328065593462253 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_104 : a 56834708374596794164739757590979380663019567439307897701 = 113669416749193588329479515181958467288850596593488833389 ∧ Prefix 56834708374596794164739757590979380663019567439307897701 := by
  exact advance_once 56834708374596794164739757590979380663019567439307897700 113669416749193588329479515181958467288850596593488833426 113669416749193588329479515181958467288850596593488833389 (by decide) state_103.1 state_103.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_105 : a 56834708374596794164739757590979380663019567439307897712 = 113669416749193588329479515181958467288850596593488833378 ∧ Prefix 56834708374596794164739757590979380663019567439307897712 := by
  apply advance_unit_stretch 56834708374596794164739757590979380663019567439307897701 113669416749193588329479515181958467288850596593488833389 11 (by decide) state_104.1 state_104.2 (by decide)
  · have hu : ∀ z : Fin 11, Nat.gcd (113669416749193588329479515181958467288850596593488833389-(z:ℕ)) 341008250247580764988438545545875695903740328065593462181 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_106 : a 56834708374596794164739757590979380663019567439307897713 = 113669416749193588329479515181958467288850596593488833331 ∧ Prefix 56834708374596794164739757590979380663019567439307897713 := by
  exact advance_once 56834708374596794164739757590979380663019567439307897712 113669416749193588329479515181958467288850596593488833378 113669416749193588329479515181958467288850596593488833331 (by decide) state_105.1 state_105.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_107 : a 56834708374596794164739757590979380663019567439307897714 = 113669416749193588329479515181958467288850596593488833328 ∧ Prefix 56834708374596794164739757590979380663019567439307897714 := by
  exact advance_once 56834708374596794164739757590979380663019567439307897713 113669416749193588329479515181958467288850596593488833331 113669416749193588329479515181958467288850596593488833328 (by decide) state_106.1 state_106.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_108 : a 56834708374596794164739757590979380663019567439307897717 = 113669416749193588329479515181958467288850596593488833325 ∧ Prefix 56834708374596794164739757590979380663019567439307897717 := by
  apply advance_unit_stretch 56834708374596794164739757590979380663019567439307897714 113669416749193588329479515181958467288850596593488833328 3 (by decide) state_107.1 state_107.2 (by decide)
  · have hu : ∀ z : Fin 3, Nat.gcd (113669416749193588329479515181958467288850596593488833328-(z:ℕ)) 341008250247580764988438545545875695903740328065593462085 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_109 : a 56834708374596794164739757590979380663019567439307897718 = 113669416749193588329479515181958467288850596593488833320 ∧ Prefix 56834708374596794164739757590979380663019567439307897718 := by
  exact advance_once 56834708374596794164739757590979380663019567439307897717 113669416749193588329479515181958467288850596593488833325 113669416749193588329479515181958467288850596593488833320 (by decide) state_108.1 state_108.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_110 : a 56834708374596794164739757590979380663019567439307897719 = 113669416749193588329479515181958467288850596593488833319 ∧ Prefix 56834708374596794164739757590979380663019567439307897719 := by
  apply advance_unit_stretch 56834708374596794164739757590979380663019567439307897718 113669416749193588329479515181958467288850596593488833320 1 (by decide) state_109.1 state_109.2 (by decide)
  · have hu : ∀ z : Fin 1, Nat.gcd (113669416749193588329479515181958467288850596593488833320-(z:ℕ)) 341008250247580764988438545545875695903740328065593462077 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_111 : a 56834708374596794164739757590979380663019567439307897720 = 113669416749193588329479515181958467288850596593488833316 ∧ Prefix 56834708374596794164739757590979380663019567439307897720 := by
  exact advance_once 56834708374596794164739757590979380663019567439307897719 113669416749193588329479515181958467288850596593488833319 113669416749193588329479515181958467288850596593488833316 (by decide) state_110.1 state_110.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_112 : a 56834708374596794164739757590979380663019567439307897721 = 113669416749193588329479515181958467288850596593488833309 ∧ Prefix 56834708374596794164739757590979380663019567439307897721 := by
  exact advance_once 56834708374596794164739757590979380663019567439307897720 113669416749193588329479515181958467288850596593488833316 113669416749193588329479515181958467288850596593488833309 (by decide) state_111.1 state_111.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_113 : a 56834708374596794164739757590979380663019567439307898811 = 113669416749193588329479515181958467288850596593488832219 ∧ Prefix 56834708374596794164739757590979380663019567439307898811 := by
  apply advance_unit_stretch 56834708374596794164739757590979380663019567439307897721 113669416749193588329479515181958467288850596593488833309 1090 (by decide) state_112.1 state_112.2 (by decide)
  · have hu : ∀ z : Fin 1090, Nat.gcd (113669416749193588329479515181958467288850596593488833309-(z:ℕ)) 341008250247580764988438545545875695903740328065593462061 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_114 : a 56834708374596794164739757590979380663019567439307898812 = 113669416749193588329479515181958467288850596593488827882 ∧ Prefix 56834708374596794164739757590979380663019567439307898812 := by
  exact advance_once 56834708374596794164739757590979380663019567439307898811 113669416749193588329479515181958467288850596593488832219 113669416749193588329479515181958467288850596593488827882 (by decide) state_113.1 state_113.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_115 : a 56834708374596794164739757590979380663019567439307898814 = 113669416749193588329479515181958467288850596593488827880 ∧ Prefix 56834708374596794164739757590979380663019567439307898814 := by
  apply advance_unit_stretch 56834708374596794164739757590979380663019567439307898812 113669416749193588329479515181958467288850596593488827882 2 (by decide) state_114.1 state_114.2 (by decide)
  · have hu : ∀ z : Fin 2, Nat.gcd (113669416749193588329479515181958467288850596593488827882-(z:ℕ)) 341008250247580764988438545545875695903740328065593453389 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_116 : a 56834708374596794164739757590979380663019567439307898815 = 113669416749193588329479515181958467288850596593488827583 ∧ Prefix 56834708374596794164739757590979380663019567439307898815 := by
  exact advance_once 56834708374596794164739757590979380663019567439307898814 113669416749193588329479515181958467288850596593488827880 113669416749193588329479515181958467288850596593488827583 (by decide) state_115.1 state_115.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_117 : a 56834708374596794164739757590979380663019567439402997830 = 113669416749193588329479515181958467288850596593393728568 ∧ Prefix 56834708374596794164739757590979380663019567439402997830 := by
  apply advance_stretch 56834708374596794164739757590979380663019567439307898815 113669416749193588329479515181958467288850596593488827583 95099015 (by decide) state_116.1 state_116.2 (by decide)
  · intro q hq hd
    change q ∣ 341008250247580764988438545545875695903740328065593452797 at hd
    have he : 341008250247580764988438545545875695903740328065593452797 = 195950093^1 * 2054063666178754380211^1 * 847238166783916509656342539^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_195950093 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2054063666178754380211 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_847238166783916509656342539 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_118 : a 56834708374596794164739757590979380663019567439402997831 = 113669416749193588329479515181958467288850596593197778475 ∧ Prefix 56834708374596794164739757590979380663019567439402997831 := by
  exact advance_once 56834708374596794164739757590979380663019567439402997830 113669416749193588329479515181958467288850596593393728568 113669416749193588329479515181958467288850596593197778475 (by decide) state_117.1 state_117.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_119 : a 56834708374596794164739757590979380663019567439402997833 = 113669416749193588329479515181958467288850596593197778473 ∧ Prefix 56834708374596794164739757590979380663019567439402997833 := by
  apply advance_unit_stretch 56834708374596794164739757590979380663019567439402997831 113669416749193588329479515181958467288850596593197778475 2 (by decide) state_118.1 state_118.2 (by decide)
  · have hu : ∀ z : Fin 2, Nat.gcd (113669416749193588329479515181958467288850596593197778475-(z:ℕ)) 341008250247580764988438545545875695903740328065201552613 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_120 : a 56834708374596794164739757590979380663019567439402997834 = 113669416749193588329479515181958467288850596593197778470 ∧ Prefix 56834708374596794164739757590979380663019567439402997834 := by
  exact advance_once 56834708374596794164739757590979380663019567439402997833 113669416749193588329479515181958467288850596593197778473 113669416749193588329479515181958467288850596593197778470 (by decide) state_119.1 state_119.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_121 : a 56834708374596794164739757590979380663019567439402997883 = 113669416749193588329479515181958467288850596593197778421 ∧ Prefix 56834708374596794164739757590979380663019567439402997883 := by
  apply advance_unit_stretch 56834708374596794164739757590979380663019567439402997834 113669416749193588329479515181958467288850596593197778470 49 (by decide) state_120.1 state_120.2 (by decide)
  · have hu : ∀ z : Fin 49, Nat.gcd (113669416749193588329479515181958467288850596593197778470-(z:ℕ)) 341008250247580764988438545545875695903740328065201552609 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_122 : a 56834708374596794164739757590979380663019567439402997884 = 113669416749193588329479515181958467288850596593197778290 ∧ Prefix 56834708374596794164739757590979380663019567439402997884 := by
  exact advance_once 56834708374596794164739757590979380663019567439402997883 113669416749193588329479515181958467288850596593197778421 113669416749193588329479515181958467288850596593197778290 (by decide) state_121.1 state_121.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_123 : a 56834708374596794164739757590979380663019567439402997885 = 113669416749193588329479515181958467288850596593197778287 ∧ Prefix 56834708374596794164739757590979380663019567439402997885 := by
  exact advance_once 56834708374596794164739757590979380663019567439402997884 113669416749193588329479515181958467288850596593197778290 113669416749193588329479515181958467288850596593197778287 (by decide) state_122.1 state_122.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_124 : a 56834708374596794164739757590979380663019567439402997886 = 113669416749193588329479515181958467288850596593197778286 ∧ Prefix 56834708374596794164739757590979380663019567439402997886 := by
  apply advance_unit_stretch 56834708374596794164739757590979380663019567439402997885 113669416749193588329479515181958467288850596593197778287 1 (by decide) state_123.1 state_123.2 (by decide)
  · have hu : ∀ z : Fin 1, Nat.gcd (113669416749193588329479515181958467288850596593197778287-(z:ℕ)) 341008250247580764988438545545875695903740328065201552345 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_125 : a 56834708374596794164739757590979380663019567439402997887 = 113669416749193588329479515181958467288850596593197778279 ∧ Prefix 56834708374596794164739757590979380663019567439402997887 := by
  exact advance_once 56834708374596794164739757590979380663019567439402997886 113669416749193588329479515181958467288850596593197778286 113669416749193588329479515181958467288850596593197778279 (by decide) state_124.1 state_124.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_126 : a 56834708374596794164739757590979380663019567439402997912 = 113669416749193588329479515181958467288850596593197778254 ∧ Prefix 56834708374596794164739757590979380663019567439402997912 := by
  apply advance_unit_stretch 56834708374596794164739757590979380663019567439402997887 113669416749193588329479515181958467288850596593197778279 25 (by decide) state_125.1 state_125.2 (by decide)
  · have hu : ∀ z : Fin 25, Nat.gcd (113669416749193588329479515181958467288850596593197778279-(z:ℕ)) 341008250247580764988438545545875695903740328065201552333 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_127 : a 56834708374596794164739757590979380663019567439402997913 = 113669416749193588329479515181958467288850596593197778217 ∧ Prefix 56834708374596794164739757590979380663019567439402997913 := by
  exact advance_once 56834708374596794164739757590979380663019567439402997912 113669416749193588329479515181958467288850596593197778254 113669416749193588329479515181958467288850596593197778217 (by decide) state_126.1 state_126.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_128 : a 56834708374596794164739757590979380663019567439402997914 = 113669416749193588329479515181958467288850596593197778216 ∧ Prefix 56834708374596794164739757590979380663019567439402997914 := by
  apply advance_unit_stretch 56834708374596794164739757590979380663019567439402997913 113669416749193588329479515181958467288850596593197778217 1 (by decide) state_127.1 state_127.2 (by decide)
  · have hu : ∀ z : Fin 1, Nat.gcd (113669416749193588329479515181958467288850596593197778217-(z:ℕ)) 341008250247580764988438545545875695903740328065201552261 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_129 : a 56834708374596794164739757590979380663019567439402997915 = 113669416749193588329479515181958467288850596593197778209 ∧ Prefix 56834708374596794164739757590979380663019567439402997915 := by
  exact advance_once 56834708374596794164739757590979380663019567439402997914 113669416749193588329479515181958467288850596593197778216 113669416749193588329479515181958467288850596593197778209 (by decide) state_128.1 state_128.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_130 : a 56834708374596794164739757590979380663019567439402997974 = 113669416749193588329479515181958467288850596593197778150 ∧ Prefix 56834708374596794164739757590979380663019567439402997974 := by
  apply advance_unit_stretch 56834708374596794164739757590979380663019567439402997915 113669416749193588329479515181958467288850596593197778209 59 (by decide) state_129.1 state_129.2 (by decide)
  · have hu : ∀ z : Fin 59, Nat.gcd (113669416749193588329479515181958467288850596593197778209-(z:ℕ)) 341008250247580764988438545545875695903740328065201552249 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_131 : a 56834708374596794164739757590979380663019567439402997975 = 113669416749193588329479515181958467288850596593197778061 ∧ Prefix 56834708374596794164739757590979380663019567439402997975 := by
  exact advance_once 56834708374596794164739757590979380663019567439402997974 113669416749193588329479515181958467288850596593197778150 113669416749193588329479515181958467288850596593197778061 (by decide) state_130.1 state_130.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_132 : a 56834708374596794164739757590979380663019567439402997977 = 113669416749193588329479515181958467288850596593197778059 ∧ Prefix 56834708374596794164739757590979380663019567439402997977 := by
  apply advance_unit_stretch 56834708374596794164739757590979380663019567439402997975 113669416749193588329479515181958467288850596593197778061 2 (by decide) state_131.1 state_131.2 (by decide)
  · have hu : ∀ z : Fin 2, Nat.gcd (113669416749193588329479515181958467288850596593197778061-(z:ℕ)) 341008250247580764988438545545875695903740328065201552073 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_133 : a 56834708374596794164739757590979380663019567439402997978 = 113669416749193588329479515181958467288850596593197778056 ∧ Prefix 56834708374596794164739757590979380663019567439402997978 := by
  exact advance_once 56834708374596794164739757590979380663019567439402997977 113669416749193588329479515181958467288850596593197778059 113669416749193588329479515181958467288850596593197778056 (by decide) state_132.1 state_132.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_134 : a 56834708374596794164739757590979380663019567439402998009 = 113669416749193588329479515181958467288850596593197778025 ∧ Prefix 56834708374596794164739757590979380663019567439402998009 := by
  apply advance_unit_stretch 56834708374596794164739757590979380663019567439402997978 113669416749193588329479515181958467288850596593197778056 31 (by decide) state_133.1 state_133.2 (by decide)
  · have hu : ∀ z : Fin 31, Nat.gcd (113669416749193588329479515181958467288850596593197778056-(z:ℕ)) 341008250247580764988438545545875695903740328065201552069 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_135 : a 56834708374596794164739757590979380663019567439402998010 = 113669416749193588329479515181958467288850596593197777886 ∧ Prefix 56834708374596794164739757590979380663019567439402998010 := by
  exact advance_once 56834708374596794164739757590979380663019567439402998009 113669416749193588329479515181958467288850596593197778025 113669416749193588329479515181958467288850596593197777886 (by decide) state_134.1 state_134.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_136 : a 56834708374596794164739757590979380663019567439402998050 = 113669416749193588329479515181958467288850596593197777846 ∧ Prefix 56834708374596794164739757590979380663019567439402998050 := by
  apply advance_unit_stretch 56834708374596794164739757590979380663019567439402998010 113669416749193588329479515181958467288850596593197777886 40 (by decide) state_135.1 state_135.2 (by decide)
  · have hu : ∀ z : Fin 40, Nat.gcd (113669416749193588329479515181958467288850596593197777886-(z:ℕ)) 341008250247580764988438545545875695903740328065201551793 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_137 : a 56834708374596794164739757590979380663019567439402998051 = 113669416749193588329479515181958467288850596593197777775 ∧ Prefix 56834708374596794164739757590979380663019567439402998051 := by
  exact advance_once 56834708374596794164739757590979380663019567439402998050 113669416749193588329479515181958467288850596593197777846 113669416749193588329479515181958467288850596593197777775 (by decide) state_136.1 state_136.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_138 : a 56834708374596794164739757590979380663019567439402998052 = 113669416749193588329479515181958467288850596593197777774 ∧ Prefix 56834708374596794164739757590979380663019567439402998052 := by
  apply advance_unit_stretch 56834708374596794164739757590979380663019567439402998051 113669416749193588329479515181958467288850596593197777775 1 (by decide) state_137.1 state_137.2 (by decide)
  · have hu : ∀ z : Fin 1, Nat.gcd (113669416749193588329479515181958467288850596593197777775-(z:ℕ)) 341008250247580764988438545545875695903740328065201551653 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_139 : a 56834708374596794164739757590979380663019567439402998053 = 113669416749193588329479515181958467288850596593197777771 ∧ Prefix 56834708374596794164739757590979380663019567439402998053 := by
  exact advance_once 56834708374596794164739757590979380663019567439402998052 113669416749193588329479515181958467288850596593197777774 113669416749193588329479515181958467288850596593197777771 (by decide) state_138.1 state_138.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_140 : a 56834708374596794164739757590979380663019567439402998107 = 113669416749193588329479515181958467288850596593197777717 ∧ Prefix 56834708374596794164739757590979380663019567439402998107 := by
  apply advance_unit_stretch 56834708374596794164739757590979380663019567439402998053 113669416749193588329479515181958467288850596593197777771 54 (by decide) state_139.1 state_139.2 (by decide)
  · have hu : ∀ z : Fin 54, Nat.gcd (113669416749193588329479515181958467288850596593197777771-(z:ℕ)) 341008250247580764988438545545875695903740328065201551649 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_141 : a 56834708374596794164739757590979380663019567439402998108 = 113669416749193588329479515181958467288850596593197777616 ∧ Prefix 56834708374596794164739757590979380663019567439402998108 := by
  exact advance_once 56834708374596794164739757590979380663019567439402998107 113669416749193588329479515181958467288850596593197777717 113669416749193588329479515181958467288850596593197777616 (by decide) state_140.1 state_140.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_142 : a 56834708374596794164739757590979380663019567439402998109 = 113669416749193588329479515181958467288850596593197777615 ∧ Prefix 56834708374596794164739757590979380663019567439402998109 := by
  apply advance_unit_stretch 56834708374596794164739757590979380663019567439402998108 113669416749193588329479515181958467288850596593197777616 1 (by decide) state_141.1 state_141.2 (by decide)
  · have hu : ∀ z : Fin 1, Nat.gcd (113669416749193588329479515181958467288850596593197777616-(z:ℕ)) 341008250247580764988438545545875695903740328065201551449 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_143 : a 56834708374596794164739757590979380663019567439402998110 = 113669416749193588329479515181958467288850596593197777612 ∧ Prefix 56834708374596794164739757590979380663019567439402998110 := by
  exact advance_once 56834708374596794164739757590979380663019567439402998109 113669416749193588329479515181958467288850596593197777615 113669416749193588329479515181958467288850596593197777612 (by decide) state_142.1 state_142.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_144 : a 56834708374596794164739757590979380663019567439402998112 = 113669416749193588329479515181958467288850596593197777610 ∧ Prefix 56834708374596794164739757590979380663019567439402998112 := by
  apply advance_unit_stretch 56834708374596794164739757590979380663019567439402998110 113669416749193588329479515181958467288850596593197777612 2 (by decide) state_143.1 state_143.2 (by decide)
  · have hu : ∀ z : Fin 2, Nat.gcd (113669416749193588329479515181958467288850596593197777612-(z:ℕ)) 341008250247580764988438545545875695903740328065201551445 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_145 : a 56834708374596794164739757590979380663019567439402998113 = 113669416749193588329479515181958467288850596593197777605 ∧ Prefix 56834708374596794164739757590979380663019567439402998113 := by
  exact advance_once 56834708374596794164739757590979380663019567439402998112 113669416749193588329479515181958467288850596593197777610 113669416749193588329479515181958467288850596593197777605 (by decide) state_144.1 state_144.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_146 : a 56834708374596794164739757590979380663019567439402998115 = 113669416749193588329479515181958467288850596593197777603 ∧ Prefix 56834708374596794164739757590979380663019567439402998115 := by
  apply advance_unit_stretch 56834708374596794164739757590979380663019567439402998113 113669416749193588329479515181958467288850596593197777605 2 (by decide) state_145.1 state_145.2 (by decide)
  · have hu : ∀ z : Fin 2, Nat.gcd (113669416749193588329479515181958467288850596593197777605-(z:ℕ)) 341008250247580764988438545545875695903740328065201551437 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_147 : a 56834708374596794164739757590979380663019567439402998116 = 113669416749193588329479515181958467288850596593197777600 ∧ Prefix 56834708374596794164739757590979380663019567439402998116 := by
  exact advance_once 56834708374596794164739757590979380663019567439402998115 113669416749193588329479515181958467288850596593197777603 113669416749193588329479515181958467288850596593197777600 (by decide) state_146.1 state_146.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_148 : a 56834708374596794164739757590979380663019567439402998125 = 113669416749193588329479515181958467288850596593197777591 ∧ Prefix 56834708374596794164739757590979380663019567439402998125 := by
  apply advance_unit_stretch 56834708374596794164739757590979380663019567439402998116 113669416749193588329479515181958467288850596593197777600 9 (by decide) state_147.1 state_147.2 (by decide)
  · have hu : ∀ z : Fin 9, Nat.gcd (113669416749193588329479515181958467288850596593197777600-(z:ℕ)) 341008250247580764988438545545875695903740328065201551433 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_149 : a 56834708374596794164739757590979380663019567439402998126 = 113669416749193588329479515181958467288850596593197777578 ∧ Prefix 56834708374596794164739757590979380663019567439402998126 := by
  exact advance_once 56834708374596794164739757590979380663019567439402998125 113669416749193588329479515181958467288850596593197777591 113669416749193588329479515181958467288850596593197777578 (by decide) state_148.1 state_148.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_150 : a 56834708374596794164739757590979380663019992285911076832 = 113669416749193588329479515181958467288850171746689698872 ∧ Prefix 56834708374596794164739757590979380663019992285911076832 := by
  apply advance_stretch 56834708374596794164739757590979380663019567439402998126 113669416749193588329479515181958467288850596593197777578 424846508078706 (by decide) state_149.1 state_149.2 (by decide)
  · intro q hq hd
    change q ∣ 341008250247580764988438545545875695903740328065201551409 at hd
    have he : 341008250247580764988438545545875695903740328065201551409 = 528751583251687^1 * 644930929852667758436971252392732245120807^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_528751583251687 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_644930929852667758436971252392732245120807 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_151 : a 56834708374596794164739757590979380663019992285911076833 = 113669416749193588329479515181958467288849642995106447185 ∧ Prefix 56834708374596794164739757590979380663019992285911076833 := by
  exact advance_once 56834708374596794164739757590979380663019992285911076832 113669416749193588329479515181958467288850171746689698872 113669416749193588329479515181958467288849642995106447185 (by decide) state_150.1 state_150.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_152 : a 56834708374596794164739757590979380663019992285911144751 = 113669416749193588329479515181958467288849642995106379267 ∧ Prefix 56834708374596794164739757590979380663019992285911144751 := by
  apply advance_stretch 56834708374596794164739757590979380663019992285911076833 113669416749193588329479515181958467288849642995106447185 67918 (by decide) state_151.1 state_151.2 (by decide)
  · intro q hq hd
    change q ∣ 341008250247580764988438545545875695903739270562035048037 at hd
    have he : 341008250247580764988438545545875695903739270562035048037 = 90281^1 * 16003441^1 * 1460615187017562767^1 * 161591808067143950311993091^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_90281 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_16003441 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1460615187017562767 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_161591808067143950311993091 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_153 : a 56834708374596794164739757590979380663019992285911144752 = 113669416749193588329479515181958467288849642995106288986 ∧ Prefix 56834708374596794164739757590979380663019992285911144752 := by
  exact advance_once 56834708374596794164739757590979380663019992285911144751 113669416749193588329479515181958467288849642995106379267 113669416749193588329479515181958467288849642995106288986 (by decide) state_152.1 state_152.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_154 : a 56834708374596794164739757590979380663019992285911144753 = 113669416749193588329479515181958467288849642995106288985 ∧ Prefix 56834708374596794164739757590979380663019992285911144753 := by
  apply advance_unit_stretch 56834708374596794164739757590979380663019992285911144752 113669416749193588329479515181958467288849642995106288986 1 (by decide) state_153.1 state_153.2 (by decide)
  · have hu : ∀ z : Fin 1, Nat.gcd (113669416749193588329479515181958467288849642995106288986-(z:ℕ)) 341008250247580764988438545545875695903739270562034867477 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_155 : a 56834708374596794164739757590979380663019992285911144754 = 113669416749193588329479515181958467288849642995106288982 ∧ Prefix 56834708374596794164739757590979380663019992285911144754 := by
  exact advance_once 56834708374596794164739757590979380663019992285911144753 113669416749193588329479515181958467288849642995106288985 113669416749193588329479515181958467288849642995106288982 (by decide) state_154.1 state_154.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_156 : a 56834708374596794164739757590979380663019992285911144768 = 113669416749193588329479515181958467288849642995106288968 ∧ Prefix 56834708374596794164739757590979380663019992285911144768 := by
  apply advance_unit_stretch 56834708374596794164739757590979380663019992285911144754 113669416749193588329479515181958467288849642995106288982 14 (by decide) state_155.1 state_155.2 (by decide)
  · have hu : ∀ z : Fin 14, Nat.gcd (113669416749193588329479515181958467288849642995106288982-(z:ℕ)) 341008250247580764988438545545875695903739270562034867473 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_157 : a 56834708374596794164739757590979380663019992285911144769 = 113669416749193588329479515181958467288849642995106288939 ∧ Prefix 56834708374596794164739757590979380663019992285911144769 := by
  exact advance_once 56834708374596794164739757590979380663019992285911144768 113669416749193588329479515181958467288849642995106288968 113669416749193588329479515181958467288849642995106288939 (by decide) state_156.1 state_156.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_158 : a 56834708374596794164739757590979380663019992285911144770 = 113669416749193588329479515181958467288849642995106288938 ∧ Prefix 56834708374596794164739757590979380663019992285911144770 := by
  apply advance_unit_stretch 56834708374596794164739757590979380663019992285911144769 113669416749193588329479515181958467288849642995106288939 1 (by decide) state_157.1 state_157.2 (by decide)
  · have hu : ∀ z : Fin 1, Nat.gcd (113669416749193588329479515181958467288849642995106288939-(z:ℕ)) 341008250247580764988438545545875695903739270562034867417 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_159 : a 56834708374596794164739757590979380663019992285911144771 = 113669416749193588329479515181958467288849642995106288717 ∧ Prefix 56834708374596794164739757590979380663019992285911144771 := by
  exact advance_once 56834708374596794164739757590979380663019992285911144770 113669416749193588329479515181958467288849642995106288938 113669416749193588329479515181958467288849642995106288717 (by decide) state_158.1 state_158.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_160 : a 56834708374596794164739757590979380663019992285911177518 = 113669416749193588329479515181958467288849642995106255970 ∧ Prefix 56834708374596794164739757590979380663019992285911177518 := by
  apply advance_stretch 56834708374596794164739757590979380663019992285911144771 113669416749193588329479515181958467288849642995106288717 32747 (by decide) state_159.1 state_159.2 (by decide)
  · intro q hq hd
    change q ∣ 341008250247580764988438545545875695903739270562034866977 at hd
    have he : 341008250247580764988438545545875695903739270562034866977 = 76303^1 * 1478263^1 * 194195595762271^1 * 15567977305300060889507052841783^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_76303 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1478263 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_194195595762271 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_15567977305300060889507052841783 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_161 : a 56834708374596794164739757590979380663019992285911177519 = 113669416749193588329479515181958467288849642995106179667 ∧ Prefix 56834708374596794164739757590979380663019992285911177519 := by
  exact advance_once 56834708374596794164739757590979380663019992285911177518 113669416749193588329479515181958467288849642995106255970 113669416749193588329479515181958467288849642995106179667 (by decide) state_160.1 state_160.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_162 : a 56834708374596794164739757590979380663020412386023439981 = 113669416749193588329479515181958467288849222894993917205 ∧ Prefix 56834708374596794164739757590979380663020412386023439981 := by
  apply advance_stretch 56834708374596794164739757590979380663019992285911177519 113669416749193588329479515181958467288849642995106179667 420100112262462 (by decide) state_161.1 state_161.2 (by decide)
  · intro q hq hd
    change q ∣ 341008250247580764988438545545875695903739270562034714373 at hd
    have he : 341008250247580764988438545545875695903739270562034714373 = 2779967302282931^1 * 122666280990982199488251017156195798798183^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2779967302282931 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_122666280990982199488251017156195798798183 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_163 : a 56834708374596794164739757590979380663020412386023439982 = 113669416749193588329479515181958467288846442927691634274 ∧ Prefix 56834708374596794164739757590979380663020412386023439982 := by
  exact advance_once 56834708374596794164739757590979380663020412386023439981 113669416749193588329479515181958467288849222894993917205 113669416749193588329479515181958467288846442927691634274 (by decide) state_162.1 state_162.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_164 : a 56834708374596794164739757590979380663026373240876816819 = 113669416749193588329479515181958467288840482072838257437 ∧ Prefix 56834708374596794164739757590979380663026373240876816819 := by
  apply advance_stretch 56834708374596794164739757590979380663020412386023439982 113669416749193588329479515181958467288846442927691634274 5960854853376837 (by decide) state_163.1 state_163.2 (by decide)
  · intro q hq hd
    change q ∣ 341008250247580764988438545545875695903733710627430148513 at hd
    have he : 341008250247580764988438545545875695903733710627430148513 = 18362316867775759^1 * 18571090603823532979048171951229745929807^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_18362316867775759 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_18571090603823532979048171951229745929807 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_165 : a 56834708374596794164739757590979380663026373240876816820 = 113669416749193588329479515181958467288822119755970481678 ∧ Prefix 56834708374596794164739757590979380663026373240876816820 := by
  exact advance_once 56834708374596794164739757590979380663026373240876816819 113669416749193588329479515181958467288840482072838257437 113669416749193588329479515181958467288822119755970481678 (by decide) state_164.1 state_164.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_166 : a 56834708374596794164739757590979380663026373240876816884 = 113669416749193588329479515181958467288822119755970481614 ∧ Prefix 56834708374596794164739757590979380663026373240876816884 := by
  apply advance_unit_stretch 56834708374596794164739757590979380663026373240876816820 113669416749193588329479515181958467288822119755970481678 64 (by decide) state_165.1 state_165.2 (by decide)
  · have hu : ∀ z : Fin 64, Nat.gcd (113669416749193588329479515181958467288822119755970481678-(z:ℕ)) 341008250247580764988438545545875695903696985993694596997 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_167 : a 56834708374596794164739757590979380663026373240876816885 = 113669416749193588329479515181958467288822119755970481535 ∧ Prefix 56834708374596794164739757590979380663026373240876816885 := by
  exact advance_once 56834708374596794164739757590979380663026373240876816884 113669416749193588329479515181958467288822119755970481614 113669416749193588329479515181958467288822119755970481535 (by decide) state_166.1 state_166.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_168 : a 56834708374596794164739757590979380663026373240876816895 = 113669416749193588329479515181958467288822119755970481525 ∧ Prefix 56834708374596794164739757590979380663026373240876816895 := by
  apply advance_unit_stretch 56834708374596794164739757590979380663026373240876816885 113669416749193588329479515181958467288822119755970481535 10 (by decide) state_167.1 state_167.2 (by decide)
  · have hu : ∀ z : Fin 10, Nat.gcd (113669416749193588329479515181958467288822119755970481535-(z:ℕ)) 341008250247580764988438545545875695903696985993694596841 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_169 : a 56834708374596794164739757590979380663026373240876816896 = 113669416749193588329479515181958467288822119755970481496 ∧ Prefix 56834708374596794164739757590979380663026373240876816896 := by
  exact advance_once 56834708374596794164739757590979380663026373240876816895 113669416749193588329479515181958467288822119755970481525 113669416749193588329479515181958467288822119755970481496 (by decide) state_168.1 state_168.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_170 : a 56834708374596794164739757590979380663026373240876816897 = 113669416749193588329479515181958467288822119755970481493 ∧ Prefix 56834708374596794164739757590979380663026373240876816897 := by
  exact advance_once 56834708374596794164739757590979380663026373240876816896 113669416749193588329479515181958467288822119755970481496 113669416749193588329479515181958467288822119755970481493 (by decide) state_169.1 state_169.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_171 : a 56834708374596794164739757590979380663026373240876816898 = 113669416749193588329479515181958467288822119755970481492 ∧ Prefix 56834708374596794164739757590979380663026373240876816898 := by
  apply advance_unit_stretch 56834708374596794164739757590979380663026373240876816897 113669416749193588329479515181958467288822119755970481493 1 (by decide) state_170.1 state_170.2 (by decide)
  · have hu : ∀ z : Fin 1, Nat.gcd (113669416749193588329479515181958467288822119755970481493-(z:ℕ)) 341008250247580764988438545545875695903696985993694596781 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_172 : a 56834708374596794164739757590979380663026373240876816899 = 113669416749193588329479515181958467288822119755970481485 ∧ Prefix 56834708374596794164739757590979380663026373240876816899 := by
  exact advance_once 56834708374596794164739757590979380663026373240876816898 113669416749193588329479515181958467288822119755970481492 113669416749193588329479515181958467288822119755970481485 (by decide) state_171.1 state_171.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_173 : a 56834708374596794164739757590979380663026373240885734931 = 113669416749193588329479515181958467288822119755961563453 ∧ Prefix 56834708374596794164739757590979380663026373240885734931 := by
  apply advance_stretch 56834708374596794164739757590979380663026373240876816899 113669416749193588329479515181958467288822119755970481485 8918032 (by decide) state_172.1 state_172.2 (by decide)
  · intro q hq hd
    change q ∣ 341008250247580764988438545545875695903696985993694596769 at hd
    have he : 341008250247580764988438545545875695903696985993694596769 = 134220167^1 * 2540663283838566263953751045071160549991693766807^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_134220167 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2540663283838566263953751045071160549991693766807 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_174 : a 56834708374596794164739757590979380663026373240885734932 = 113669416749193588329479515181958467288822119755827343286 ∧ Prefix 56834708374596794164739757590979380663026373240885734932 := by
  exact advance_once 56834708374596794164739757590979380663026373240885734931 113669416749193588329479515181958467288822119755961563453 113669416749193588329479515181958467288822119755827343286 (by decide) state_173.1 state_173.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_175 : a 56834708374596794164739757590979380663026373240885734933 = 113669416749193588329479515181958467288822119755827343285 ∧ Prefix 56834708374596794164739757590979380663026373240885734933 := by
  apply advance_unit_stretch 56834708374596794164739757590979380663026373240885734932 113669416749193588329479515181958467288822119755827343286 1 (by decide) state_174.1 state_174.2 (by decide)
  · have hu : ∀ z : Fin 1, Nat.gcd (113669416749193588329479515181958467288822119755827343286-(z:ℕ)) 341008250247580764988438545545875695903696985993426156437 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_176 : a 56834708374596794164739757590979380663026373240885734934 = 113669416749193588329479515181958467288822119755827343282 ∧ Prefix 56834708374596794164739757590979380663026373240885734934 := by
  exact advance_once 56834708374596794164739757590979380663026373240885734933 113669416749193588329479515181958467288822119755827343285 113669416749193588329479515181958467288822119755827343282 (by decide) state_175.1 state_175.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_177 : a 56834708374596794164739757590979380663026373240886304466 = 113669416749193588329479515181958467288822119755826773750 ∧ Prefix 56834708374596794164739757590979380663026373240886304466 := by
  apply advance_stretch 56834708374596794164739757590979380663026373240885734934 113669416749193588329479515181958467288822119755827343282 569532 (by decide) state_176.1 state_176.2 (by decide)
  · intro q hq hd
    change q ∣ 341008250247580764988438545545875695903696985993426156433 at hd
    have he : 341008250247580764988438545545875695903696985993426156433 = 794239^1 * 429352185233387890784056871478076115506411780324847^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_794239 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_429352185233387890784056871478076115506411780324847 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_178 : a 56834708374596794164739757590979380663026373240886304467 = 113669416749193588329479515181958467288822119755825979511 ∧ Prefix 56834708374596794164739757590979380663026373240886304467 := by
  exact advance_once 56834708374596794164739757590979380663026373240886304466 113669416749193588329479515181958467288822119755826773750 113669416749193588329479515181958467288822119755825979511 (by decide) state_177.1 state_177.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_179 : a 56834708374596794164739757590979380663026373240886304508 = 113669416749193588329479515181958467288822119755825979470 ∧ Prefix 56834708374596794164739757590979380663026373240886304508 := by
  apply advance_unit_stretch 56834708374596794164739757590979380663026373240886304467 113669416749193588329479515181958467288822119755825979511 41 (by decide) state_178.1 state_178.2 (by decide)
  · have hu : ∀ z : Fin 41, Nat.gcd (113669416749193588329479515181958467288822119755825979511-(z:ℕ)) 341008250247580764988438545545875695903696985993424567957 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_180 : a 56834708374596794164739757590979380663026373240886304509 = 113669416749193588329479515181958467288822119755825979367 ∧ Prefix 56834708374596794164739757590979380663026373240886304509 := by
  exact advance_once 56834708374596794164739757590979380663026373240886304508 113669416749193588329479515181958467288822119755825979470 113669416749193588329479515181958467288822119755825979367 (by decide) state_179.1 state_179.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_181 : a 56834708374596794164739757590979380663026373240886304570 = 113669416749193588329479515181958467288822119755825979306 ∧ Prefix 56834708374596794164739757590979380663026373240886304570 := by
  apply advance_unit_stretch 56834708374596794164739757590979380663026373240886304509 113669416749193588329479515181958467288822119755825979367 61 (by decide) state_180.1 state_180.2 (by decide)
  · have hu : ∀ z : Fin 61, Nat.gcd (113669416749193588329479515181958467288822119755825979367-(z:ℕ)) 341008250247580764988438545545875695903696985993424567753 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_182 : a 56834708374596794164739757590979380663026373240886304571 = 113669416749193588329479515181958467288822119755825979175 ∧ Prefix 56834708374596794164739757590979380663026373240886304571 := by
  exact advance_once 56834708374596794164739757590979380663026373240886304570 113669416749193588329479515181958467288822119755825979306 113669416749193588329479515181958467288822119755825979175 (by decide) state_181.1 state_181.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_183 : a 56834708374596794164739757590979380663026373240886304573 = 113669416749193588329479515181958467288822119755825979173 ∧ Prefix 56834708374596794164739757590979380663026373240886304573 := by
  apply advance_unit_stretch 56834708374596794164739757590979380663026373240886304571 113669416749193588329479515181958467288822119755825979175 2 (by decide) state_182.1 state_182.2 (by decide)
  · have hu : ∀ z : Fin 2, Nat.gcd (113669416749193588329479515181958467288822119755825979175-(z:ℕ)) 341008250247580764988438545545875695903696985993424567493 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_184 : a 56834708374596794164739757590979380663026373240886304574 = 113669416749193588329479515181958467288822119755825979170 ∧ Prefix 56834708374596794164739757590979380663026373240886304574 := by
  exact advance_once 56834708374596794164739757590979380663026373240886304573 113669416749193588329479515181958467288822119755825979173 113669416749193588329479515181958467288822119755825979170 (by decide) state_183.1 state_183.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_185 : a 56834708374596794164739757590979380663026373240886304604 = 113669416749193588329479515181958467288822119755825979140 ∧ Prefix 56834708374596794164739757590979380663026373240886304604 := by
  apply advance_unit_stretch 56834708374596794164739757590979380663026373240886304574 113669416749193588329479515181958467288822119755825979170 30 (by decide) state_184.1 state_184.2 (by decide)
  · have hu : ∀ z : Fin 30, Nat.gcd (113669416749193588329479515181958467288822119755825979170-(z:ℕ)) 341008250247580764988438545545875695903696985993424567489 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_186 : a 56834708374596794164739757590979380663026373240886304605 = 113669416749193588329479515181958467288822119755825979031 ∧ Prefix 56834708374596794164739757590979380663026373240886304605 := by
  exact advance_once 56834708374596794164739757590979380663026373240886304604 113669416749193588329479515181958467288822119755825979140 113669416749193588329479515181958467288822119755825979031 (by decide) state_185.1 state_185.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_187 : a 56834708374596794164739757590979380663026373240886304607 = 113669416749193588329479515181958467288822119755825979029 ∧ Prefix 56834708374596794164739757590979380663026373240886304607 := by
  apply advance_unit_stretch 56834708374596794164739757590979380663026373240886304605 113669416749193588329479515181958467288822119755825979031 2 (by decide) state_186.1 state_186.2 (by decide)
  · have hu : ∀ z : Fin 2, Nat.gcd (113669416749193588329479515181958467288822119755825979031-(z:ℕ)) 341008250247580764988438545545875695903696985993424567273 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_188 : a 56834708374596794164739757590979380663026373240886304608 = 113669416749193588329479515181958467288822119755825979022 ∧ Prefix 56834708374596794164739757590979380663026373240886304608 := by
  exact advance_once 56834708374596794164739757590979380663026373240886304607 113669416749193588329479515181958467288822119755825979029 113669416749193588329479515181958467288822119755825979022 (by decide) state_187.1 state_187.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_189 : a 56834708374596794164739757590979380663026373240886304611 = 113669416749193588329479515181958467288822119755825979019 ∧ Prefix 56834708374596794164739757590979380663026373240886304611 := by
  apply advance_unit_stretch 56834708374596794164739757590979380663026373240886304608 113669416749193588329479515181958467288822119755825979022 3 (by decide) state_188.1 state_188.2 (by decide)
  · have hu : ∀ z : Fin 3, Nat.gcd (113669416749193588329479515181958467288822119755825979022-(z:ℕ)) 341008250247580764988438545545875695903696985993424567261 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_190 : a 56834708374596794164739757590979380663026373240886304612 = 113669416749193588329479515181958467288822119755825979008 ∧ Prefix 56834708374596794164739757590979380663026373240886304612 := by
  exact advance_once 56834708374596794164739757590979380663026373240886304611 113669416749193588329479515181958467288822119755825979019 113669416749193588329479515181958467288822119755825979008 (by decide) state_189.1 state_189.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_191 : a 56834708374596794164739757590979380663026373240886304613 = 113669416749193588329479515181958467288822119755825979005 ∧ Prefix 56834708374596794164739757590979380663026373240886304613 := by
  exact advance_once 56834708374596794164739757590979380663026373240886304612 113669416749193588329479515181958467288822119755825979008 113669416749193588329479515181958467288822119755825979005 (by decide) state_190.1 state_190.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_192 : a 56834708374596794164739757590979380663026373240933476817 = 113669416749193588329479515181958467288822119755778806801 ∧ Prefix 56834708374596794164739757590979380663026373240933476817 := by
  apply advance_stretch 56834708374596794164739757590979380663026373240886304613 113669416749193588329479515181958467288822119755825979005 47172204 (by decide) state_191.1 state_191.2 (by decide)
  · intro q hq hd
    change q ∣ 341008250247580764988438545545875695903696985993424567237 at hd
    have he : 341008250247580764988438545545875695903696985993424567237 = 90496157^1 * 3768206977535861163567846815261732008174634266441^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_90496157 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3768206977535861163567846815261732008174634266441 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_193 : a 56834708374596794164739757590979380663026373240933476818 = 113669416749193588329479515181958467288822119755688310644 ∧ Prefix 56834708374596794164739757590979380663026373240933476818 := by
  exact advance_once 56834708374596794164739757590979380663026373240933476817 113669416749193588329479515181958467288822119755778806801 113669416749193588329479515181958467288822119755688310644 (by decide) state_192.1 state_192.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_194 : a 56834708374596794164739757590979380663026373240933476819 = 113669416749193588329479515181958467288822119755688310643 ∧ Prefix 56834708374596794164739757590979380663026373240933476819 := by
  apply advance_unit_stretch 56834708374596794164739757590979380663026373240933476818 113669416749193588329479515181958467288822119755688310644 1 (by decide) state_193.1 state_193.2 (by decide)
  · have hu : ∀ z : Fin 1, Nat.gcd (113669416749193588329479515181958467288822119755688310644-(z:ℕ)) 341008250247580764988438545545875695903696985993243574925 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_195 : a 56834708374596794164739757590979380663026373240933476820 = 113669416749193588329479515181958467288822119755688310640 ∧ Prefix 56834708374596794164739757590979380663026373240933476820 := by
  exact advance_once 56834708374596794164739757590979380663026373240933476819 113669416749193588329479515181958467288822119755688310643 113669416749193588329479515181958467288822119755688310640 (by decide) state_194.1 state_194.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_196 : a 56834708374596794164739757590979380663026373240933476834 = 113669416749193588329479515181958467288822119755688310626 ∧ Prefix 56834708374596794164739757590979380663026373240933476834 := by
  apply advance_unit_stretch 56834708374596794164739757590979380663026373240933476820 113669416749193588329479515181958467288822119755688310640 14 (by decide) state_195.1 state_195.2 (by decide)
  · have hu : ∀ z : Fin 14, Nat.gcd (113669416749193588329479515181958467288822119755688310640-(z:ℕ)) 341008250247580764988438545545875695903696985993243574921 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_197 : a 56834708374596794164739757590979380663026373240933476835 = 113669416749193588329479515181958467288822119755688310597 ∧ Prefix 56834708374596794164739757590979380663026373240933476835 := by
  exact advance_once 56834708374596794164739757590979380663026373240933476834 113669416749193588329479515181958467288822119755688310626 113669416749193588329479515181958467288822119755688310597 (by decide) state_196.1 state_196.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_198 : a 56834708374596794164739757590979380663026373240933476837 = 113669416749193588329479515181958467288822119755688310595 ∧ Prefix 56834708374596794164739757590979380663026373240933476837 := by
  apply advance_unit_stretch 56834708374596794164739757590979380663026373240933476835 113669416749193588329479515181958467288822119755688310597 2 (by decide) state_197.1 state_197.2 (by decide)
  · have hu : ∀ z : Fin 2, Nat.gcd (113669416749193588329479515181958467288822119755688310597-(z:ℕ)) 341008250247580764988438545545875695903696985993243574865 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_199 : a 56834708374596794164739757590979380663026373240933476838 = 113669416749193588329479515181958467288822119755688310580 ∧ Prefix 56834708374596794164739757590979380663026373240933476838 := by
  exact advance_once 56834708374596794164739757590979380663026373240933476837 113669416749193588329479515181958467288822119755688310595 113669416749193588329479515181958467288822119755688310580 (by decide) state_198.1 state_198.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_200 : a 56834708374596794164739757590979380663026373240933476844 = 113669416749193588329479515181958467288822119755688310574 ∧ Prefix 56834708374596794164739757590979380663026373240933476844 := by
  apply advance_unit_stretch 56834708374596794164739757590979380663026373240933476838 113669416749193588329479515181958467288822119755688310580 6 (by decide) state_199.1 state_199.2 (by decide)
  · have hu : ∀ z : Fin 6, Nat.gcd (113669416749193588329479515181958467288822119755688310580-(z:ℕ)) 341008250247580764988438545545875695903696985993243574837 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_201 : a 56834708374596794164739757590979380663026373240933476845 = 113669416749193588329479515181958467288822119755688310537 ∧ Prefix 56834708374596794164739757590979380663026373240933476845 := by
  exact advance_once 56834708374596794164739757590979380663026373240933476844 113669416749193588329479515181958467288822119755688310574 113669416749193588329479515181958467288822119755688310537 (by decide) state_200.1 state_200.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_202 : a 56834708374596794164739757590979380663026373240933476847 = 113669416749193588329479515181958467288822119755688310535 ∧ Prefix 56834708374596794164739757590979380663026373240933476847 := by
  apply advance_unit_stretch 56834708374596794164739757590979380663026373240933476845 113669416749193588329479515181958467288822119755688310537 2 (by decide) state_201.1 state_201.2 (by decide)
  · have hu : ∀ z : Fin 2, Nat.gcd (113669416749193588329479515181958467288822119755688310537-(z:ℕ)) 341008250247580764988438545545875695903696985993243574765 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_203 : a 56834708374596794164739757590979380663026373240933476848 = 113669416749193588329479515181958467288822119755688310530 ∧ Prefix 56834708374596794164739757590979380663026373240933476848 := by
  exact advance_once 56834708374596794164739757590979380663026373240933476847 113669416749193588329479515181958467288822119755688310535 113669416749193588329479515181958467288822119755688310530 (by decide) state_202.1 state_202.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_204 : a 56834708374596794164739757590979380663026373240933476849 = 113669416749193588329479515181958467288822119755688310529 ∧ Prefix 56834708374596794164739757590979380663026373240933476849 := by
  apply advance_unit_stretch 56834708374596794164739757590979380663026373240933476848 113669416749193588329479515181958467288822119755688310530 1 (by decide) state_203.1 state_203.2 (by decide)
  · have hu : ∀ z : Fin 1, Nat.gcd (113669416749193588329479515181958467288822119755688310530-(z:ℕ)) 341008250247580764988438545545875695903696985993243574757 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_205 : a 56834708374596794164739757590979380663026373240933476850 = 113669416749193588329479515181958467288822119755688310526 ∧ Prefix 56834708374596794164739757590979380663026373240933476850 := by
  exact advance_once 56834708374596794164739757590979380663026373240933476849 113669416749193588329479515181958467288822119755688310529 113669416749193588329479515181958467288822119755688310526 (by decide) state_204.1 state_204.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_206 : a 56834708374596794164739757590979380663026373240933476853 = 113669416749193588329479515181958467288822119755688310523 ∧ Prefix 56834708374596794164739757590979380663026373240933476853 := by
  apply advance_unit_stretch 56834708374596794164739757590979380663026373240933476850 113669416749193588329479515181958467288822119755688310526 3 (by decide) state_205.1 state_205.2 (by decide)
  · have hu : ∀ z : Fin 3, Nat.gcd (113669416749193588329479515181958467288822119755688310526-(z:ℕ)) 341008250247580764988438545545875695903696985993243574753 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_207 : a 56834708374596794164739757590979380663026373240933476854 = 113669416749193588329479515181958467288822119755688310506 ∧ Prefix 56834708374596794164739757590979380663026373240933476854 := by
  exact advance_once 56834708374596794164739757590979380663026373240933476853 113669416749193588329479515181958467288822119755688310523 113669416749193588329479515181958467288822119755688310506 (by decide) state_206.1 state_206.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_208 : a 56834708374596794164739757590979380663026373240933476855 = 113669416749193588329479515181958467288822119755688310505 ∧ Prefix 56834708374596794164739757590979380663026373240933476855 := by
  apply advance_unit_stretch 56834708374596794164739757590979380663026373240933476854 113669416749193588329479515181958467288822119755688310506 1 (by decide) state_207.1 state_207.2 (by decide)
  · have hu : ∀ z : Fin 1, Nat.gcd (113669416749193588329479515181958467288822119755688310506-(z:ℕ)) 341008250247580764988438545545875695903696985993243574721 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_209 : a 56834708374596794164739757590979380663026373240933476856 = 113669416749193588329479515181958467288822119755688310502 ∧ Prefix 56834708374596794164739757590979380663026373240933476856 := by
  exact advance_once 56834708374596794164739757590979380663026373240933476855 113669416749193588329479515181958467288822119755688310505 113669416749193588329479515181958467288822119755688310502 (by decide) state_208.1 state_208.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_210 : a 56834708374596794164739757590979380663027546583027513174 = 113669416749193588329479515181958467288820946413594274184 ∧ Prefix 56834708374596794164739757590979380663027546583027513174 := by
  apply advance_stretch 56834708374596794164739757590979380663026373240933476856 113669416749193588329479515181958467288822119755688310502 1173342094036318 (by decide) state_209.1 state_209.2 (by decide)
  · intro q hq hd
    change q ∣ 341008250247580764988438545545875695903696985993243574717 at hd
    have he : 341008250247580764988438545545875695903696985993243574717 = 3233300117178569^1 * 105467552620865330449769455890194066366293^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3233300117178569 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_105467552620865330449769455890194066366293 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_211 : a 56834708374596794164739757590979380663027546583027513175 = 113669416749193588329479515181958467288817713113477095615 ∧ Prefix 56834708374596794164739757590979380663027546583027513175 := by
  exact advance_once 56834708374596794164739757590979380663027546583027513174 113669416749193588329479515181958467288820946413594274184 113669416749193588329479515181958467288817713113477095615 (by decide) state_210.1 state_210.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_212 : a 56834708374596794164739757590979380663027546583027513176 = 113669416749193588329479515181958467288817713113477095612 ∧ Prefix 56834708374596794164739757590979380663027546583027513176 := by
  exact advance_once 56834708374596794164739757590979380663027546583027513175 113669416749193588329479515181958467288817713113477095615 113669416749193588329479515181958467288817713113477095612 (by decide) state_211.1 state_211.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_213 : a 56834708374596794164739757590979380663027546583027513188 = 113669416749193588329479515181958467288817713113477095600 ∧ Prefix 56834708374596794164739757590979380663027546583027513188 := by
  apply advance_unit_stretch 56834708374596794164739757590979380663027546583027513176 113669416749193588329479515181958467288817713113477095612 12 (by decide) state_212.1 state_212.2 (by decide)
  · have hu : ∀ z : Fin 12, Nat.gcd (113669416749193588329479515181958467288817713113477095612-(z:ℕ)) 341008250247580764988438545545875695903690519393009217577 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_214 : a 56834708374596794164739757590979380663027546583027513189 = 113669416749193588329479515181958467288817713113477095581 ∧ Prefix 56834708374596794164739757590979380663027546583027513189 := by
  exact advance_once 56834708374596794164739757590979380663027546583027513188 113669416749193588329479515181958467288817713113477095600 113669416749193588329479515181958467288817713113477095581 (by decide) state_213.1 state_213.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_215 : a 56834708374596794164739757590979380663027546583027513190 = 113669416749193588329479515181958467288817713113477095564 ∧ Prefix 56834708374596794164739757590979380663027546583027513190 := by
  exact advance_once 56834708374596794164739757590979380663027546583027513189 113669416749193588329479515181958467288817713113477095581 113669416749193588329479515181958467288817713113477095564 (by decide) state_214.1 state_214.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_216 : a 56834708374596794164739757590979380663027546583027513191 = 113669416749193588329479515181958467288817713113477095561 ∧ Prefix 56834708374596794164739757590979380663027546583027513191 := by
  exact advance_once 56834708374596794164739757590979380663027546583027513190 113669416749193588329479515181958467288817713113477095564 113669416749193588329479515181958467288817713113477095561 (by decide) state_215.1 state_215.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_217 : a 56834708374596794164739757590979380663027546583027513192 = 113669416749193588329479515181958467288817713113477095560 ∧ Prefix 56834708374596794164739757590979380663027546583027513192 := by
  apply advance_unit_stretch 56834708374596794164739757590979380663027546583027513191 113669416749193588329479515181958467288817713113477095561 1 (by decide) state_216.1 state_216.2 (by decide)
  · have hu : ∀ z : Fin 1, Nat.gcd (113669416749193588329479515181958467288817713113477095561-(z:ℕ)) 341008250247580764988438545545875695903690519393009217505 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_218 : a 56834708374596794164739757590979380663027546583027513193 = 113669416749193588329479515181958467288817713113477095555 ∧ Prefix 56834708374596794164739757590979380663027546583027513193 := by
  exact advance_once 56834708374596794164739757590979380663027546583027513192 113669416749193588329479515181958467288817713113477095560 113669416749193588329479515181958467288817713113477095555 (by decide) state_217.1 state_217.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_219 : a 56834708374596794164739757590979380663027546583027513194 = 113669416749193588329479515181958467288817713113477095552 ∧ Prefix 56834708374596794164739757590979380663027546583027513194 := by
  exact advance_once 56834708374596794164739757590979380663027546583027513193 113669416749193588329479515181958467288817713113477095555 113669416749193588329479515181958467288817713113477095552 (by decide) state_218.1 state_218.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_220 : a 56834708374596794164739757590979380663027546583027513243 = 113669416749193588329479515181958467288817713113477095503 ∧ Prefix 56834708374596794164739757590979380663027546583027513243 := by
  apply advance_unit_stretch 56834708374596794164739757590979380663027546583027513194 113669416749193588329479515181958467288817713113477095552 49 (by decide) state_219.1 state_219.2 (by decide)
  · have hu : ∀ z : Fin 49, Nat.gcd (113669416749193588329479515181958467288817713113477095552-(z:ℕ)) 341008250247580764988438545545875695903690519393009217493 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_221 : a 56834708374596794164739757590979380663027546583027513244 = 113669416749193588329479515181958467288817713113477095450 ∧ Prefix 56834708374596794164739757590979380663027546583027513244 := by
  exact advance_once 56834708374596794164739757590979380663027546583027513243 113669416749193588329479515181958467288817713113477095503 113669416749193588329479515181958467288817713113477095450 (by decide) state_220.1 state_220.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_222 : a 56834708374596794164739757590979380663027546583027513245 = 113669416749193588329479515181958467288817713113477095447 ∧ Prefix 56834708374596794164739757590979380663027546583027513245 := by
  exact advance_once 56834708374596794164739757590979380663027546583027513244 113669416749193588329479515181958467288817713113477095450 113669416749193588329479515181958467288817713113477095447 (by decide) state_221.1 state_221.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_223 : a 56834708374596794164739757590979380663027546583027513247 = 113669416749193588329479515181958467288817713113477095445 ∧ Prefix 56834708374596794164739757590979380663027546583027513247 := by
  apply advance_unit_stretch 56834708374596794164739757590979380663027546583027513245 113669416749193588329479515181958467288817713113477095447 2 (by decide) state_222.1 state_222.2 (by decide)
  · have hu : ∀ z : Fin 2, Nat.gcd (113669416749193588329479515181958467288817713113477095447-(z:ℕ)) 341008250247580764988438545545875695903690519393009217385 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_224 : a 56834708374596794164739757590979380663027546583027513248 = 113669416749193588329479515181958467288817713113477095440 ∧ Prefix 56834708374596794164739757590979380663027546583027513248 := by
  exact advance_once 56834708374596794164739757590979380663027546583027513247 113669416749193588329479515181958467288817713113477095445 113669416749193588329479515181958467288817713113477095440 (by decide) state_223.1 state_223.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_225 : a 56834708374596794164739757590979380663027546583027513250 = 113669416749193588329479515181958467288817713113477095438 ∧ Prefix 56834708374596794164739757590979380663027546583027513250 := by
  apply advance_unit_stretch 56834708374596794164739757590979380663027546583027513248 113669416749193588329479515181958467288817713113477095440 2 (by decide) state_224.1 state_224.2 (by decide)
  · have hu : ∀ z : Fin 2, Nat.gcd (113669416749193588329479515181958467288817713113477095440-(z:ℕ)) 341008250247580764988438545545875695903690519393009217377 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_226 : a 56834708374596794164739757590979380663027546583027513251 = 113669416749193588329479515181958467288817713113477095435 ∧ Prefix 56834708374596794164739757590979380663027546583027513251 := by
  exact advance_once 56834708374596794164739757590979380663027546583027513250 113669416749193588329479515181958467288817713113477095438 113669416749193588329479515181958467288817713113477095435 (by decide) state_225.1 state_225.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_227 : a 56834708374596794164739757590979380663027546583027513254 = 113669416749193588329479515181958467288817713113477095432 ∧ Prefix 56834708374596794164739757590979380663027546583027513254 := by
  apply advance_unit_stretch 56834708374596794164739757590979380663027546583027513251 113669416749193588329479515181958467288817713113477095435 3 (by decide) state_226.1 state_226.2 (by decide)
  · have hu : ∀ z : Fin 3, Nat.gcd (113669416749193588329479515181958467288817713113477095435-(z:ℕ)) 341008250247580764988438545545875695903690519393009217373 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_228 : a 56834708374596794164739757590979380663027546583027513255 = 113669416749193588329479515181958467288817713113477095401 ∧ Prefix 56834708374596794164739757590979380663027546583027513255 := by
  exact advance_once 56834708374596794164739757590979380663027546583027513254 113669416749193588329479515181958467288817713113477095432 113669416749193588329479515181958467288817713113477095401 (by decide) state_227.1 state_227.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_229 : a 56834708374596794164739757590979380663027546583027513266 = 113669416749193588329479515181958467288817713113477095390 ∧ Prefix 56834708374596794164739757590979380663027546583027513266 := by
  apply advance_unit_stretch 56834708374596794164739757590979380663027546583027513255 113669416749193588329479515181958467288817713113477095401 11 (by decide) state_228.1 state_228.2 (by decide)
  · have hu : ∀ z : Fin 11, Nat.gcd (113669416749193588329479515181958467288817713113477095401-(z:ℕ)) 341008250247580764988438545545875695903690519393009217313 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_230 : a 56834708374596794164739757590979380663027546583027513267 = 113669416749193588329479515181958467288817713113477095377 ∧ Prefix 56834708374596794164739757590979380663027546583027513267 := by
  exact advance_once 56834708374596794164739757590979380663027546583027513266 113669416749193588329479515181958467288817713113477095390 113669416749193588329479515181958467288817713113477095377 (by decide) state_229.1 state_229.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_231 : a 56834708374596794164739757590979380663027546583027513271 = 113669416749193588329479515181958467288817713113477095373 ∧ Prefix 56834708374596794164739757590979380663027546583027513271 := by
  apply advance_unit_stretch 56834708374596794164739757590979380663027546583027513267 113669416749193588329479515181958467288817713113477095377 4 (by decide) state_230.1 state_230.2 (by decide)
  · have hu : ∀ z : Fin 4, Nat.gcd (113669416749193588329479515181958467288817713113477095377-(z:ℕ)) 341008250247580764988438545545875695903690519393009217289 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_232 : a 56834708374596794164739757590979380663027546583027513272 = 113669416749193588329479515181958467288817713113477095366 ∧ Prefix 56834708374596794164739757590979380663027546583027513272 := by
  exact advance_once 56834708374596794164739757590979380663027546583027513271 113669416749193588329479515181958467288817713113477095373 113669416749193588329479515181958467288817713113477095366 (by decide) state_231.1 state_231.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_233 : a 56834708374596794164739757590979380663027546583027513287 = 113669416749193588329479515181958467288817713113477095351 ∧ Prefix 56834708374596794164739757590979380663027546583027513287 := by
  apply advance_unit_stretch 56834708374596794164739757590979380663027546583027513272 113669416749193588329479515181958467288817713113477095366 15 (by decide) state_232.1 state_232.2 (by decide)
  · have hu : ∀ z : Fin 15, Nat.gcd (113669416749193588329479515181958467288817713113477095366-(z:ℕ)) 341008250247580764988438545545875695903690519393009217277 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_234 : a 56834708374596794164739757590979380663027546583027513288 = 113669416749193588329479515181958467288817713113477095328 ∧ Prefix 56834708374596794164739757590979380663027546583027513288 := by
  exact advance_once 56834708374596794164739757590979380663027546583027513287 113669416749193588329479515181958467288817713113477095351 113669416749193588329479515181958467288817713113477095328 (by decide) state_233.1 state_233.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_235 : a 56834708374596794164739757590979380663027546583027513289 = 113669416749193588329479515181958467288817713113477095327 ∧ Prefix 56834708374596794164739757590979380663027546583027513289 := by
  apply advance_unit_stretch 56834708374596794164739757590979380663027546583027513288 113669416749193588329479515181958467288817713113477095328 1 (by decide) state_234.1 state_234.2 (by decide)
  · have hu : ∀ z : Fin 1, Nat.gcd (113669416749193588329479515181958467288817713113477095328-(z:ℕ)) 341008250247580764988438545545875695903690519393009217233 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_236 : a 56834708374596794164739757590979380663027546583027513290 = 113669416749193588329479515181958467288817713113477095324 ∧ Prefix 56834708374596794164739757590979380663027546583027513290 := by
  exact advance_once 56834708374596794164739757590979380663027546583027513289 113669416749193588329479515181958467288817713113477095327 113669416749193588329479515181958467288817713113477095324 (by decide) state_235.1 state_235.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_237 : a 56834708374596794164739757590979380663027546583027513324 = 113669416749193588329479515181958467288817713113477095290 ∧ Prefix 56834708374596794164739757590979380663027546583027513324 := by
  apply advance_unit_stretch 56834708374596794164739757590979380663027546583027513290 113669416749193588329479515181958467288817713113477095324 34 (by decide) state_236.1 state_236.2 (by decide)
  · have hu : ∀ z : Fin 34, Nat.gcd (113669416749193588329479515181958467288817713113477095324-(z:ℕ)) 341008250247580764988438545545875695903690519393009217229 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_238 : a 56834708374596794164739757590979380663027546583027513325 = 113669416749193588329479515181958467288817713113477084063 ∧ Prefix 56834708374596794164739757590979380663027546583027513325 := by
  exact advance_once 56834708374596794164739757590979380663027546583027513324 113669416749193588329479515181958467288817713113477095290 113669416749193588329479515181958467288817713113477084063 (by decide) state_237.1 state_237.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_239 : a 56834708374596794164739757590979380663027546583027513327 = 113669416749193588329479515181958467288817713113477084061 ∧ Prefix 56834708374596794164739757590979380663027546583027513327 := by
  apply advance_unit_stretch 56834708374596794164739757590979380663027546583027513325 113669416749193588329479515181958467288817713113477084063 2 (by decide) state_238.1 state_238.2 (by decide)
  · have hu : ∀ z : Fin 2, Nat.gcd (113669416749193588329479515181958467288817713113477084063-(z:ℕ)) 341008250247580764988438545545875695903690519393009194777 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_240 : a 56834708374596794164739757590979380663027546583027513328 = 113669416749193588329479515181958467288817713113477084054 ∧ Prefix 56834708374596794164739757590979380663027546583027513328 := by
  exact advance_once 56834708374596794164739757590979380663027546583027513327 113669416749193588329479515181958467288817713113477084061 113669416749193588329479515181958467288817713113477084054 (by decide) state_239.1 state_239.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_241 : a 56834708374596794164739757590979380663027546583027513332 = 113669416749193588329479515181958467288817713113477084050 ∧ Prefix 56834708374596794164739757590979380663027546583027513332 := by
  apply advance_unit_stretch 56834708374596794164739757590979380663027546583027513328 113669416749193588329479515181958467288817713113477084054 4 (by decide) state_240.1 state_240.2 (by decide)
  · have hu : ∀ z : Fin 4, Nat.gcd (113669416749193588329479515181958467288817713113477084054-(z:ℕ)) 341008250247580764988438545545875695903690519393009194765 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_242 : a 56834708374596794164739757590979380663027546583027513333 = 113669416749193588329479515181958467288817713113477084045 ∧ Prefix 56834708374596794164739757590979380663027546583027513333 := by
  exact advance_once 56834708374596794164739757590979380663027546583027513332 113669416749193588329479515181958467288817713113477084050 113669416749193588329479515181958467288817713113477084045 (by decide) state_241.1 state_241.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_243 : a 56834708374596794164739757590979380663027546583027513334 = 113669416749193588329479515181958467288817713113477084044 ∧ Prefix 56834708374596794164739757590979380663027546583027513334 := by
  apply advance_unit_stretch 56834708374596794164739757590979380663027546583027513333 113669416749193588329479515181958467288817713113477084045 1 (by decide) state_242.1 state_242.2 (by decide)
  · have hu : ∀ z : Fin 1, Nat.gcd (113669416749193588329479515181958467288817713113477084045-(z:ℕ)) 341008250247580764988438545545875695903690519393009194757 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_244 : a 56834708374596794164739757590979380663027546583027513335 = 113669416749193588329479515181958467288817713113477084041 ∧ Prefix 56834708374596794164739757590979380663027546583027513335 := by
  exact advance_once 56834708374596794164739757590979380663027546583027513334 113669416749193588329479515181958467288817713113477084044 113669416749193588329479515181958467288817713113477084041 (by decide) state_243.1 state_243.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_245 : a 56834708374596794164739757590979380663027546583027513514 = 113669416749193588329479515181958467288817713113477083862 ∧ Prefix 56834708374596794164739757590979380663027546583027513514 := by
  apply advance_unit_stretch 56834708374596794164739757590979380663027546583027513335 113669416749193588329479515181958467288817713113477084041 179 (by decide) state_244.1 state_244.2 (by decide)
  · have hu : ∀ z : Fin 179, Nat.gcd (113669416749193588329479515181958467288817713113477084041-(z:ℕ)) 341008250247580764988438545545875695903690519393009194753 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_246 : a 56834708374596794164739757590979380663027546583027513515 = 113669416749193588329479515181958467288817713113477083633 ∧ Prefix 56834708374596794164739757590979380663027546583027513515 := by
  exact advance_once 56834708374596794164739757590979380663027546583027513514 113669416749193588329479515181958467288817713113477083862 113669416749193588329479515181958467288817713113477083633 (by decide) state_245.1 state_245.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_247 : a 56834708374596794164739757590979380663027546583028780044 = 113669416749193588329479515181958467288817713113475817104 ∧ Prefix 56834708374596794164739757590979380663027546583028780044 := by
  apply advance_stretch 56834708374596794164739757590979380663027546583027513515 113669416749193588329479515181958467288817713113477083633 1266529 (by decide) state_246.1 state_246.2 (by decide)
  · intro q hq hd
    change q ∣ 341008250247580764988438545545875695903690519393009194297 at hd
    have he : 341008250247580764988438545545875695903690519393009194297 = 2471611^1 * 195518231^1 * 705663261658903485291295830713863879685917^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2471611 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_195518231 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_705663261658903485291295830713863879685917 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_248 : a 56834708374596794164739757590979380663027546583028780045 = 113669416749193588329479515181958467288817713113473345493 ∧ Prefix 56834708374596794164739757590979380663027546583028780045 := by
  exact advance_once 56834708374596794164739757590979380663027546583028780044 113669416749193588329479515181958467288817713113475817104 113669416749193588329479515181958467288817713113473345493 (by decide) state_247.1 state_247.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_249 : a 56834708374596794164739757590979380663027546583028780549 = 113669416749193588329479515181958467288817713113473344989 ∧ Prefix 56834708374596794164739757590979380663027546583028780549 := by
  apply advance_unit_stretch 56834708374596794164739757590979380663027546583028780045 113669416749193588329479515181958467288817713113473345493 504 (by decide) state_248.1 state_248.2 (by decide)
  · have hu : ∀ z : Fin 504, Nat.gcd (113669416749193588329479515181958467288817713113473345493-(z:ℕ)) 341008250247580764988438545545875695903690519393004251077 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_250 : a 56834708374596794164739757590979380663027546583028780550 = 113669416749193588329479515181958467288817713113473343796 ∧ Prefix 56834708374596794164739757590979380663027546583028780550 := by
  exact advance_once 56834708374596794164739757590979380663027546583028780549 113669416749193588329479515181958467288817713113473344989 113669416749193588329479515181958467288817713113473343796 (by decide) state_249.1 state_249.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_251 : a 56834708374596794164739757590979380663027546583028780552 = 113669416749193588329479515181958467288817713113473343794 ∧ Prefix 56834708374596794164739757590979380663027546583028780552 := by
  apply advance_unit_stretch 56834708374596794164739757590979380663027546583028780550 113669416749193588329479515181958467288817713113473343796 2 (by decide) state_250.1 state_250.2 (by decide)
  · have hu : ∀ z : Fin 2, Nat.gcd (113669416749193588329479515181958467288817713113473343796-(z:ℕ)) 341008250247580764988438545545875695903690519393004248693 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_252 : a 56834708374596794164739757590979380663027546583028780553 = 113669416749193588329479515181958467288817713113473343791 ∧ Prefix 56834708374596794164739757590979380663027546583028780553 := by
  exact advance_once 56834708374596794164739757590979380663027546583028780552 113669416749193588329479515181958467288817713113473343794 113669416749193588329479515181958467288817713113473343791 (by decide) state_251.1 state_251.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_253 : a 56834708374596794164739757590979380663027546583028780558 = 113669416749193588329479515181958467288817713113473343786 ∧ Prefix 56834708374596794164739757590979380663027546583028780558 := by
  apply advance_unit_stretch 56834708374596794164739757590979380663027546583028780553 113669416749193588329479515181958467288817713113473343791 5 (by decide) state_252.1 state_252.2 (by decide)
  · have hu : ∀ z : Fin 5, Nat.gcd (113669416749193588329479515181958467288817713113473343791-(z:ℕ)) 341008250247580764988438545545875695903690519393004248689 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_254 : a 56834708374596794164739757590979380663027546583028780559 = 113669416749193588329479515181958467288817713113473343779 ∧ Prefix 56834708374596794164739757590979380663027546583028780559 := by
  exact advance_once 56834708374596794164739757590979380663027546583028780558 113669416749193588329479515181958467288817713113473343786 113669416749193588329479515181958467288817713113473343779 (by decide) state_253.1 state_253.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_255 : a 56834708374596794164739757590979380663027546583029073812 = 113669416749193588329479515181958467288817713113473050526 ∧ Prefix 56834708374596794164739757590979380663027546583029073812 := by
  apply advance_stretch 56834708374596794164739757590979380663027546583028780559 113669416749193588329479515181958467288817713113473343779 293253 (by decide) state_254.1 state_254.2 (by decide)
  · intro q hq hd
    change q ∣ 341008250247580764988438545545875695903690519393004248677 at hd
    have he : 341008250247580764988438545545875695903690519393004248677 = 1590731^1 * 47830606686699061144519^1 * 4481900926652389388606201593^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1590731 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_47830606686699061144519 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_4481900926652389388606201593 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_256 : a 56834708374596794164739757590979380663027546583029073813 = 113669416749193588329479515181958467288817713113471459795 ∧ Prefix 56834708374596794164739757590979380663027546583029073813 := by
  exact advance_once 56834708374596794164739757590979380663027546583029073812 113669416749193588329479515181958467288817713113473050526 113669416749193588329479515181958467288817713113471459795 (by decide) state_255.1 state_255.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_257 : a 56834708374596794164739757590979380663027546583029073814 = 113669416749193588329479515181958467288817713113471459794 ∧ Prefix 56834708374596794164739757590979380663027546583029073814 := by
  apply advance_unit_stretch 56834708374596794164739757590979380663027546583029073813 113669416749193588329479515181958467288817713113471459795 1 (by decide) state_256.1 state_256.2 (by decide)
  · have hu : ∀ z : Fin 1, Nat.gcd (113669416749193588329479515181958467288817713113471459795-(z:ℕ)) 341008250247580764988438545545875695903690519393001067217 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_258 : a 56834708374596794164739757590979380663027546583029073815 = 113669416749193588329479515181958467288817713113471459791 ∧ Prefix 56834708374596794164739757590979380663027546583029073815 := by
  exact advance_once 56834708374596794164739757590979380663027546583029073814 113669416749193588329479515181958467288817713113471459794 113669416749193588329479515181958467288817713113471459791 (by decide) state_257.1 state_257.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_259 : a 56834708374596794164739757590979380663027546583029074148 = 113669416749193588329479515181958467288817713113471459458 ∧ Prefix 56834708374596794164739757590979380663027546583029074148 := by
  apply advance_unit_stretch 56834708374596794164739757590979380663027546583029073815 113669416749193588329479515181958467288817713113471459791 333 (by decide) state_258.1 state_258.2 (by decide)
  · have hu : ∀ z : Fin 333, Nat.gcd (113669416749193588329479515181958467288817713113471459791-(z:ℕ)) 341008250247580764988438545545875695903690519393001067213 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_260 : a 56834708374596794164739757590979380663027546583029074149 = 113669416749193588329479515181958467288817713113471458887 ∧ Prefix 56834708374596794164739757590979380663027546583029074149 := by
  exact advance_once 56834708374596794164739757590979380663027546583029074148 113669416749193588329479515181958467288817713113471459458 113669416749193588329479515181958467288817713113471458887 (by decide) state_259.1 state_259.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_261 : a 56834708374596794164739757590979380663027546583029208863 = 113669416749193588329479515181958467288817713113471324173 ∧ Prefix 56834708374596794164739757590979380663027546583029208863 := by
  apply advance_stretch 56834708374596794164739757590979380663027546583029074149 113669416749193588329479515181958467288817713113471458887 134714 (by decide) state_260.1 state_260.2 (by decide)
  · intro q hq hd
    change q ∣ 341008250247580764988438545545875695903690519393001066073 at hd
    have he : 341008250247580764988438545545875695903690519393001066073 = 279211^1 * 886412648270964343^1 * 1377832478611254770474321501509901^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_279211 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_886412648270964343 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1377832478611254770474321501509901 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_262 : a 56834708374596794164739757590979380663027546583029208864 = 113669416749193588329479515181958467288817713113471044962 ∧ Prefix 56834708374596794164739757590979380663027546583029208864 := by
  exact advance_once 56834708374596794164739757590979380663027546583029208863 113669416749193588329479515181958467288817713113471324173 113669416749193588329479515181958467288817713113471044962 (by decide) state_261.1 state_261.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_263 : a 56834708374596794164739757590979380663027546583029208901 = 113669416749193588329479515181958467288817713113471044925 ∧ Prefix 56834708374596794164739757590979380663027546583029208901 := by
  apply advance_unit_stretch 56834708374596794164739757590979380663027546583029208864 113669416749193588329479515181958467288817713113471044962 37 (by decide) state_262.1 state_262.2 (by decide)
  · have hu : ∀ z : Fin 37, Nat.gcd (113669416749193588329479515181958467288817713113471044962-(z:ℕ)) 341008250247580764988438545545875695903690519393000507653 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_264 : a 56834708374596794164739757590979380663027546583029208902 = 113669416749193588329479515181958467288817713113471044882 ∧ Prefix 56834708374596794164739757590979380663027546583029208902 := by
  exact advance_once 56834708374596794164739757590979380663027546583029208901 113669416749193588329479515181958467288817713113471044925 113669416749193588329479515181958467288817713113471044882 (by decide) state_263.1 state_263.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_265 : a 56834708374596794164739757590979380663027546583029208910 = 113669416749193588329479515181958467288817713113471044874 ∧ Prefix 56834708374596794164739757590979380663027546583029208910 := by
  apply advance_unit_stretch 56834708374596794164739757590979380663027546583029208902 113669416749193588329479515181958467288817713113471044882 8 (by decide) state_264.1 state_264.2 (by decide)
  · have hu : ∀ z : Fin 8, Nat.gcd (113669416749193588329479515181958467288817713113471044882-(z:ℕ)) 341008250247580764988438545545875695903690519393000507569 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_266 : a 56834708374596794164739757590979380663027546583029208911 = 113669416749193588329479515181958467288817713113471044495 ∧ Prefix 56834708374596794164739757590979380663027546583029208911 := by
  exact advance_once 56834708374596794164739757590979380663027546583029208910 113669416749193588329479515181958467288817713113471044874 113669416749193588329479515181958467288817713113471044495 (by decide) state_265.1 state_265.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_267 : a 56834708374596794164739757590979380663027546583029208919 = 113669416749193588329479515181958467288817713113471044487 ∧ Prefix 56834708374596794164739757590979380663027546583029208919 := by
  apply advance_unit_stretch 56834708374596794164739757590979380663027546583029208911 113669416749193588329479515181958467288817713113471044495 8 (by decide) state_266.1 state_266.2 (by decide)
  · have hu : ∀ z : Fin 8, Nat.gcd (113669416749193588329479515181958467288817713113471044495-(z:ℕ)) 341008250247580764988438545545875695903690519393000506813 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_268 : a 56834708374596794164739757590979380663027546583029208920 = 113669416749193588329479515181958467288817713113471044446 ∧ Prefix 56834708374596794164739757590979380663027546583029208920 := by
  exact advance_once 56834708374596794164739757590979380663027546583029208919 113669416749193588329479515181958467288817713113471044487 113669416749193588329479515181958467288817713113471044446 (by decide) state_267.1 state_267.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_269 : a 56834708374596794164739757590979380663027546583029208922 = 113669416749193588329479515181958467288817713113471044444 ∧ Prefix 56834708374596794164739757590979380663027546583029208922 := by
  apply advance_unit_stretch 56834708374596794164739757590979380663027546583029208920 113669416749193588329479515181958467288817713113471044446 2 (by decide) state_268.1 state_268.2 (by decide)
  · have hu : ∀ z : Fin 2, Nat.gcd (113669416749193588329479515181958467288817713113471044446-(z:ℕ)) 341008250247580764988438545545875695903690519393000506733 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_270 : a 56834708374596794164739757590979380663027546583029208923 = 113669416749193588329479515181958467288817713113471044441 ∧ Prefix 56834708374596794164739757590979380663027546583029208923 := by
  exact advance_once 56834708374596794164739757590979380663027546583029208922 113669416749193588329479515181958467288817713113471044444 113669416749193588329479515181958467288817713113471044441 (by decide) state_269.1 state_269.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_271 : a 56834708374596794164739757590979380663027546583029209011 = 113669416749193588329479515181958467288817713113471044353 ∧ Prefix 56834708374596794164739757590979380663027546583029209011 := by
  apply advance_unit_stretch 56834708374596794164739757590979380663027546583029208923 113669416749193588329479515181958467288817713113471044441 88 (by decide) state_270.1 state_270.2 (by decide)
  · have hu : ∀ z : Fin 88, Nat.gcd (113669416749193588329479515181958467288817713113471044441-(z:ℕ)) 341008250247580764988438545545875695903690519393000506729 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_272 : a 56834708374596794164739757590979380663027546583029209012 = 113669416749193588329479515181958467288817713113471044240 ∧ Prefix 56834708374596794164739757590979380663027546583029209012 := by
  exact advance_once 56834708374596794164739757590979380663027546583029209011 113669416749193588329479515181958467288817713113471044353 113669416749193588329479515181958467288817713113471044240 (by decide) state_271.1 state_271.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_273 : a 56834708374596794164739757590979380663027546583029209013 = 113669416749193588329479515181958467288817713113471044195 ∧ Prefix 56834708374596794164739757590979380663027546583029209013 := by
  exact advance_once 56834708374596794164739757590979380663027546583029209012 113669416749193588329479515181958467288817713113471044240 113669416749193588329479515181958467288817713113471044195 (by decide) state_272.1 state_272.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_274 : a 56834708374596794164739757590979380663027546583029209167 = 113669416749193588329479515181958467288817713113471044041 ∧ Prefix 56834708374596794164739757590979380663027546583029209167 := by
  apply advance_unit_stretch 56834708374596794164739757590979380663027546583029209013 113669416749193588329479515181958467288817713113471044195 154 (by decide) state_273.1 state_273.2 (by decide)
  · have hu : ∀ z : Fin 154, Nat.gcd (113669416749193588329479515181958467288817713113471044195-(z:ℕ)) 341008250247580764988438545545875695903690519393000506417 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_275 : a 56834708374596794164739757590979380663027546583029209168 = 113669416749193588329479515181958467288817713113471042372 ∧ Prefix 56834708374596794164739757590979380663027546583029209168 := by
  exact advance_once 56834708374596794164739757590979380663027546583029209167 113669416749193588329479515181958467288817713113471044041 113669416749193588329479515181958467288817713113471042372 (by decide) state_274.1 state_274.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_276 : a 56834708374596794164739757590979380663027546583029209241 = 113669416749193588329479515181958467288817713113471042299 ∧ Prefix 56834708374596794164739757590979380663027546583029209241 := by
  apply advance_unit_stretch 56834708374596794164739757590979380663027546583029209168 113669416749193588329479515181958467288817713113471042372 73 (by decide) state_275.1 state_275.2 (by decide)
  · have hu : ∀ z : Fin 73, Nat.gcd (113669416749193588329479515181958467288817713113471042372-(z:ℕ)) 341008250247580764988438545545875695903690519393000503081 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_277 : a 56834708374596794164739757590979380663027546583029209242 = 113669416749193588329479515181958467288817713113471042132 ∧ Prefix 56834708374596794164739757590979380663027546583029209242 := by
  exact advance_once 56834708374596794164739757590979380663027546583029209241 113669416749193588329479515181958467288817713113471042299 113669416749193588329479515181958467288817713113471042132 (by decide) state_276.1 state_276.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_278 : a 56834708374596794164739757590979380663027546583029209243 = 113669416749193588329479515181958467288817713113471042131 ∧ Prefix 56834708374596794164739757590979380663027546583029209243 := by
  apply advance_unit_stretch 56834708374596794164739757590979380663027546583029209242 113669416749193588329479515181958467288817713113471042132 1 (by decide) state_277.1 state_277.2 (by decide)
  · have hu : ∀ z : Fin 1, Nat.gcd (113669416749193588329479515181958467288817713113471042132-(z:ℕ)) 341008250247580764988438545545875695903690519393000502749 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_279 : a 56834708374596794164739757590979380663027546583029209244 = 113669416749193588329479515181958467288817713113471042128 ∧ Prefix 56834708374596794164739757590979380663027546583029209244 := by
  exact advance_once 56834708374596794164739757590979380663027546583029209243 113669416749193588329479515181958467288817713113471042131 113669416749193588329479515181958467288817713113471042128 (by decide) state_278.1 state_278.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_280 : a 56834708374596794164739757590979380663027546583029209247 = 113669416749193588329479515181958467288817713113471042125 ∧ Prefix 56834708374596794164739757590979380663027546583029209247 := by
  apply advance_unit_stretch 56834708374596794164739757590979380663027546583029209244 113669416749193588329479515181958467288817713113471042128 3 (by decide) state_279.1 state_279.2 (by decide)
  · have hu : ∀ z : Fin 3, Nat.gcd (113669416749193588329479515181958467288817713113471042128-(z:ℕ)) 341008250247580764988438545545875695903690519393000502745 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_281 : a 56834708374596794164739757590979380663027546583029209248 = 113669416749193588329479515181958467288817713113471042120 ∧ Prefix 56834708374596794164739757590979380663027546583029209248 := by
  exact advance_once 56834708374596794164739757590979380663027546583029209247 113669416749193588329479515181958467288817713113471042125 113669416749193588329479515181958467288817713113471042120 (by decide) state_280.1 state_280.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_282 : a 56834708374596794164739757590979380663027546583029209249 = 113669416749193588329479515181958467288817713113471042119 ∧ Prefix 56834708374596794164739757590979380663027546583029209249 := by
  apply advance_unit_stretch 56834708374596794164739757590979380663027546583029209248 113669416749193588329479515181958467288817713113471042120 1 (by decide) state_281.1 state_281.2 (by decide)
  · have hu : ∀ z : Fin 1, Nat.gcd (113669416749193588329479515181958467288817713113471042120-(z:ℕ)) 341008250247580764988438545545875695903690519393000502737 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_283 : a 56834708374596794164739757590979380663027546583029209250 = 113669416749193588329479515181958467288817713113471042116 ∧ Prefix 56834708374596794164739757590979380663027546583029209250 := by
  exact advance_once 56834708374596794164739757590979380663027546583029209249 113669416749193588329479515181958467288817713113471042119 113669416749193588329479515181958467288817713113471042116 (by decide) state_282.1 state_282.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_284 : a 56834708374596794164739757590979380663027546583029209257 = 113669416749193588329479515181958467288817713113471042109 ∧ Prefix 56834708374596794164739757590979380663027546583029209257 := by
  apply advance_unit_stretch 56834708374596794164739757590979380663027546583029209250 113669416749193588329479515181958467288817713113471042116 7 (by decide) state_283.1 state_283.2 (by decide)
  · have hu : ∀ z : Fin 7, Nat.gcd (113669416749193588329479515181958467288817713113471042116-(z:ℕ)) 341008250247580764988438545545875695903690519393000502733 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_285 : a 56834708374596794164739757590979380663027546583029209258 = 113669416749193588329479515181958467288817713113471041988 ∧ Prefix 56834708374596794164739757590979380663027546583029209258 := by
  exact advance_once 56834708374596794164739757590979380663027546583029209257 113669416749193588329479515181958467288817713113471042109 113669416749193588329479515181958467288817713113471041988 (by decide) state_284.1 state_284.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_286 : a 56834708374596794164739757590979380663027546583029209288 = 113669416749193588329479515181958467288817713113471041958 ∧ Prefix 56834708374596794164739757590979380663027546583029209288 := by
  apply advance_unit_stretch 56834708374596794164739757590979380663027546583029209258 113669416749193588329479515181958467288817713113471041988 30 (by decide) state_285.1 state_285.2 (by decide)
  · have hu : ∀ z : Fin 30, Nat.gcd (113669416749193588329479515181958467288817713113471041988-(z:ℕ)) 341008250247580764988438545545875695903690519393000502493 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_287 : a 56834708374596794164739757590979380663027546583029209289 = 113669416749193588329479515181958467288817713113471041915 ∧ Prefix 56834708374596794164739757590979380663027546583029209289 := by
  exact advance_once 56834708374596794164739757590979380663027546583029209288 113669416749193588329479515181958467288817713113471041958 113669416749193588329479515181958467288817713113471041915 (by decide) state_286.1 state_286.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_288 : a 56834708374596794164739757590979400961973025449280885904 = 113669416749193588329479515181958446989872234247219365300 ∧ Prefix 56834708374596794164739757590979400961973025449280885904 := by
  apply advance_stretch 56834708374596794164739757590979380663027546583029209289 113669416749193588329479515181958467288817713113471041915 20298945478866251676615 (by decide) state_287.1 state_287.2 (by decide)
  · intro q hq hd
    change q ∣ 341008250247580764988438545545875695903690519393000502409 at hd
    have he : 341008250247580764988438545545875695903690519393000502409 = 20878474930391255435677^1 * 16333005709684293867319411943786717^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_20878474930391255435677 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_16333005709684293867319411943786717 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_289 : a 56834708374596794164739757590979400961973025449280885905 = 113669416749193588329479515181958426111397303855963929623 ∧ Prefix 56834708374596794164739757590979400961973025449280885905 := by
  exact advance_once 56834708374596794164739757590979400961973025449280885904 113669416749193588329479515181958446989872234247219365300 113669416749193588329479515181958426111397303855963929623 (by decide) state_288.1 state_288.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_290 : a 56834708374596794164739757590979400961973025449280886244 = 113669416749193588329479515181958426111397303855963929284 ∧ Prefix 56834708374596794164739757590979400961973025449280886244 := by
  apply advance_unit_stretch 56834708374596794164739757590979400961973025449280885905 113669416749193588329479515181958426111397303855963929623 339 (by decide) state_289.1 state_289.2 (by decide)
  · have hu : ∀ z : Fin 339, Nat.gcd (113669416749193588329479515181958426111397303855963929623-(z:ℕ)) 341008250247580764988438545545875654146740658610489631057 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_291 : a 56834708374596794164739757590979400961973025449280886245 = 113669416749193588329479515181958426111397303855963928683 ∧ Prefix 56834708374596794164739757590979400961973025449280886245 := by
  exact advance_once 56834708374596794164739757590979400961973025449280886244 113669416749193588329479515181958426111397303855963929284 113669416749193588329479515181958426111397303855963928683 (by decide) state_290.1 state_290.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_292 : a 56834708374596794164739757590979400961973025449280886247 = 113669416749193588329479515181958426111397303855963928681 ∧ Prefix 56834708374596794164739757590979400961973025449280886247 := by
  apply advance_unit_stretch 56834708374596794164739757590979400961973025449280886245 113669416749193588329479515181958426111397303855963928683 2 (by decide) state_291.1 state_291.2 (by decide)
  · have hu : ∀ z : Fin 2, Nat.gcd (113669416749193588329479515181958426111397303855963928683-(z:ℕ)) 341008250247580764988438545545875654146740658610489629857 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_293 : a 56834708374596794164739757590979400961973025449280886248 = 113669416749193588329479515181958426111397303855963928640 ∧ Prefix 56834708374596794164739757590979400961973025449280886248 := by
  exact advance_once 56834708374596794164739757590979400961973025449280886247 113669416749193588329479515181958426111397303855963928681 113669416749193588329479515181958426111397303855963928640 (by decide) state_292.1 state_292.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_294 : a 56834708374596794164739757590979400961973025449280886249 = 113669416749193588329479515181958426111397303855963928637 ∧ Prefix 56834708374596794164739757590979400961973025449280886249 := by
  exact advance_once 56834708374596794164739757590979400961973025449280886248 113669416749193588329479515181958426111397303855963928640 113669416749193588329479515181958426111397303855963928637 (by decide) state_293.1 state_293.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_295 : a 56834708374596794164739757590979400961973025449280893176 = 113669416749193588329479515181958426111397303855963921710 ∧ Prefix 56834708374596794164739757590979400961973025449280893176 := by
  apply advance_unit_stretch 56834708374596794164739757590979400961973025449280886249 113669416749193588329479515181958426111397303855963928637 6927 (by decide) state_294.1 state_294.2 (by decide)
  · have hu : ∀ z : Fin 6927, Nat.gcd (113669416749193588329479515181958426111397303855963928637-(z:ℕ)) 341008250247580764988438545545875654146740658610489629773 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_296 : a 56834708374596794164739757590979400961973025449280893177 = 113669416749193588329479515181958426111397303855963912033 ∧ Prefix 56834708374596794164739757590979400961973025449280893177 := by
  exact advance_once 56834708374596794164739757590979400961973025449280893176 113669416749193588329479515181958426111397303855963921710 113669416749193588329479515181958426111397303855963912033 (by decide) state_295.1 state_295.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_297 : a 56834708374596794164739757590979400961973025449280893178 = 113669416749193588329479515181958426111397303855963912032 ∧ Prefix 56834708374596794164739757590979400961973025449280893178 := by
  apply advance_unit_stretch 56834708374596794164739757590979400961973025449280893177 113669416749193588329479515181958426111397303855963912033 1 (by decide) state_296.1 state_296.2 (by decide)
  · have hu : ∀ z : Fin 1, Nat.gcd (113669416749193588329479515181958426111397303855963912033-(z:ℕ)) 341008250247580764988438545545875654146740658610489610421 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_298 : a 56834708374596794164739757590979400961973025449280893179 = 113669416749193588329479515181958426111397303855963912023 ∧ Prefix 56834708374596794164739757590979400961973025449280893179 := by
  exact advance_once 56834708374596794164739757590979400961973025449280893178 113669416749193588329479515181958426111397303855963912032 113669416749193588329479515181958426111397303855963912023 (by decide) state_297.1 state_297.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_299 : a 56834708374596794164739757590979400961973025449280893182 = 113669416749193588329479515181958426111397303855963912020 ∧ Prefix 56834708374596794164739757590979400961973025449280893182 := by
  apply advance_unit_stretch 56834708374596794164739757590979400961973025449280893179 113669416749193588329479515181958426111397303855963912023 3 (by decide) state_298.1 state_298.2 (by decide)
  · have hu : ∀ z : Fin 3, Nat.gcd (113669416749193588329479515181958426111397303855963912023-(z:ℕ)) 341008250247580764988438545545875654146740658610489610405 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_300 : a 56834708374596794164739757590979400961973025449280893183 = 113669416749193588329479515181958426111397303855963912015 ∧ Prefix 56834708374596794164739757590979400961973025449280893183 := by
  exact advance_once 56834708374596794164739757590979400961973025449280893182 113669416749193588329479515181958426111397303855963912020 113669416749193588329479515181958426111397303855963912015 (by decide) state_299.1 state_299.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_301 : a 56834708374596794164739757590979400961973025449280893184 = 113669416749193588329479515181958426111397303855963912014 ∧ Prefix 56834708374596794164739757590979400961973025449280893184 := by
  apply advance_unit_stretch 56834708374596794164739757590979400961973025449280893183 113669416749193588329479515181958426111397303855963912015 1 (by decide) state_300.1 state_300.2 (by decide)
  · have hu : ∀ z : Fin 1, Nat.gcd (113669416749193588329479515181958426111397303855963912015-(z:ℕ)) 341008250247580764988438545545875654146740658610489610397 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_302 : a 56834708374596794164739757590979400961973025449280893185 = 113669416749193588329479515181958426111397303855963912011 ∧ Prefix 56834708374596794164739757590979400961973025449280893185 := by
  exact advance_once 56834708374596794164739757590979400961973025449280893184 113669416749193588329479515181958426111397303855963912014 113669416749193588329479515181958426111397303855963912011 (by decide) state_301.1 state_301.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_303 : a 56834708374596794164739757590979400961973025449280893194 = 113669416749193588329479515181958426111397303855963912002 ∧ Prefix 56834708374596794164739757590979400961973025449280893194 := by
  apply advance_unit_stretch 56834708374596794164739757590979400961973025449280893185 113669416749193588329479515181958426111397303855963912011 9 (by decide) state_302.1 state_302.2 (by decide)
  · have hu : ∀ z : Fin 9, Nat.gcd (113669416749193588329479515181958426111397303855963912011-(z:ℕ)) 341008250247580764988438545545875654146740658610489610393 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_304 : a 56834708374596794164739757590979400961973025449280893195 = 113669416749193588329479515181958426111397303855963911991 ∧ Prefix 56834708374596794164739757590979400961973025449280893195 := by
  exact advance_once 56834708374596794164739757590979400961973025449280893194 113669416749193588329479515181958426111397303855963912002 113669416749193588329479515181958426111397303855963911991 (by decide) state_303.1 state_303.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_305 : a 56834708374596794164739757590979400961973025449280893196 = 113669416749193588329479515181958426111397303855963911990 ∧ Prefix 56834708374596794164739757590979400961973025449280893196 := by
  apply advance_unit_stretch 56834708374596794164739757590979400961973025449280893195 113669416749193588329479515181958426111397303855963911991 1 (by decide) state_304.1 state_304.2 (by decide)
  · have hu : ∀ z : Fin 1, Nat.gcd (113669416749193588329479515181958426111397303855963911991-(z:ℕ)) 341008250247580764988438545545875654146740658610489610373 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_306 : a 56834708374596794164739757590979400961973025449280893197 = 113669416749193588329479515181958426111397303855963911987 ∧ Prefix 56834708374596794164739757590979400961973025449280893197 := by
  exact advance_once 56834708374596794164739757590979400961973025449280893196 113669416749193588329479515181958426111397303855963911990 113669416749193588329479515181958426111397303855963911987 (by decide) state_305.1 state_305.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_307 : a 56834708374596794164739757590979400961973025449280893294 = 113669416749193588329479515181958426111397303855963911890 ∧ Prefix 56834708374596794164739757590979400961973025449280893294 := by
  apply advance_unit_stretch 56834708374596794164739757590979400961973025449280893197 113669416749193588329479515181958426111397303855963911987 97 (by decide) state_306.1 state_306.2 (by decide)
  · have hu : ∀ z : Fin 97, Nat.gcd (113669416749193588329479515181958426111397303855963911987-(z:ℕ)) 341008250247580764988438545545875654146740658610489610369 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_308 : a 56834708374596794164739757590979400961973025449280893295 = 113669416749193588329479515181958426111397303855963911171 ∧ Prefix 56834708374596794164739757590979400961973025449280893295 := by
  exact advance_once 56834708374596794164739757590979400961973025449280893294 113669416749193588329479515181958426111397303855963911890 113669416749193588329479515181958426111397303855963911171 (by decide) state_307.1 state_307.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_309 : a 56834708374596794164739757590979400961973025449280893296 = 113669416749193588329479515181958426111397303855963911168 ∧ Prefix 56834708374596794164739757590979400961973025449280893296 := by
  exact advance_once 56834708374596794164739757590979400961973025449280893295 113669416749193588329479515181958426111397303855963911171 113669416749193588329479515181958426111397303855963911168 (by decide) state_308.1 state_308.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_310 : a 56834708374596794164739757590979400961973025449280893308 = 113669416749193588329479515181958426111397303855963911156 ∧ Prefix 56834708374596794164739757590979400961973025449280893308 := by
  apply advance_unit_stretch 56834708374596794164739757590979400961973025449280893296 113669416749193588329479515181958426111397303855963911168 12 (by decide) state_309.1 state_309.2 (by decide)
  · have hu : ∀ z : Fin 12, Nat.gcd (113669416749193588329479515181958426111397303855963911168-(z:ℕ)) 341008250247580764988438545545875654146740658610489608929 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_311 : a 56834708374596794164739757590979400961973025449280893309 = 113669416749193588329479515181958426111397303855963911133 ∧ Prefix 56834708374596794164739757590979400961973025449280893309 := by
  exact advance_once 56834708374596794164739757590979400961973025449280893308 113669416749193588329479515181958426111397303855963911156 113669416749193588329479515181958426111397303855963911133 (by decide) state_310.1 state_310.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_312 : a 56834708374596794164739757590979400961973025449280893310 = 113669416749193588329479515181958426111397303855963911132 ∧ Prefix 56834708374596794164739757590979400961973025449280893310 := by
  apply advance_unit_stretch 56834708374596794164739757590979400961973025449280893309 113669416749193588329479515181958426111397303855963911133 1 (by decide) state_311.1 state_311.2 (by decide)
  · have hu : ∀ z : Fin 1, Nat.gcd (113669416749193588329479515181958426111397303855963911133-(z:ℕ)) 341008250247580764988438545545875654146740658610489608885 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_313 : a 56834708374596794164739757590979400961973025449280893311 = 113669416749193588329479515181958426111397303855963911129 ∧ Prefix 56834708374596794164739757590979400961973025449280893311 := by
  exact advance_once 56834708374596794164739757590979400961973025449280893310 113669416749193588329479515181958426111397303855963911132 113669416749193588329479515181958426111397303855963911129 (by decide) state_312.1 state_312.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_314 : a 56834708374596794164739757590979400961973025449284255218 = 113669416749193588329479515181958426111397303855960549222 ∧ Prefix 56834708374596794164739757590979400961973025449284255218 := by
  apply advance_stretch 56834708374596794164739757590979400961973025449280893311 113669416749193588329479515181958426111397303855963911129 3361907 (by decide) state_313.1 state_313.2 (by decide)
  · intro q hq hd
    change q ∣ 341008250247580764988438545545875654146740658610489608881 at hd
    have he : 341008250247580764988438545545875654146740658610489608881 = 12438947^1 * 54649305791^1 * 2737230796230102517^1 * 183267392954645335409^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_12438947 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_54649305791 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2737230796230102517 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_183267392954645335409 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_315 : a 56834708374596794164739757590979400961973025449284255219 = 113669416749193588329479515181958426111397303855948110275 ∧ Prefix 56834708374596794164739757590979400961973025449284255219 := by
  exact advance_once 56834708374596794164739757590979400961973025449284255218 113669416749193588329479515181958426111397303855960549222 113669416749193588329479515181958426111397303855948110275 (by decide) state_314.1 state_314.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_316 : a 56834708374596794164739757590979400961973025449284255221 = 113669416749193588329479515181958426111397303855948110273 ∧ Prefix 56834708374596794164739757590979400961973025449284255221 := by
  apply advance_unit_stretch 56834708374596794164739757590979400961973025449284255219 113669416749193588329479515181958426111397303855948110275 2 (by decide) state_315.1 state_315.2 (by decide)
  · have hu : ∀ z : Fin 2, Nat.gcd (113669416749193588329479515181958426111397303855948110275-(z:ℕ)) 341008250247580764988438545545875654146740658610464730989 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_317 : a 56834708374596794164739757590979400961973025449284255222 = 113669416749193588329479515181958426111397303855948110270 ∧ Prefix 56834708374596794164739757590979400961973025449284255222 := by
  exact advance_once 56834708374596794164739757590979400961973025449284255221 113669416749193588329479515181958426111397303855948110273 113669416749193588329479515181958426111397303855948110270 (by decide) state_316.1 state_316.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_318 : a 56834708374596794164739757590979400961973025449284255223 = 113669416749193588329479515181958426111397303855948110265 ∧ Prefix 56834708374596794164739757590979400961973025449284255223 := by
  exact advance_once 56834708374596794164739757590979400961973025449284255222 113669416749193588329479515181958426111397303855948110270 113669416749193588329479515181958426111397303855948110265 (by decide) state_317.1 state_317.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_319 : a 56834708374596794164739757590979400961973025449284255224 = 113669416749193588329479515181958426111397303855948110264 ∧ Prefix 56834708374596794164739757590979400961973025449284255224 := by
  apply advance_unit_stretch 56834708374596794164739757590979400961973025449284255223 113669416749193588329479515181958426111397303855948110265 1 (by decide) state_318.1 state_318.2 (by decide)
  · have hu : ∀ z : Fin 1, Nat.gcd (113669416749193588329479515181958426111397303855948110265-(z:ℕ)) 341008250247580764988438545545875654146740658610464730977 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_320 : a 56834708374596794164739757590979400961973025449284255225 = 113669416749193588329479515181958426111397303855948110261 ∧ Prefix 56834708374596794164739757590979400961973025449284255225 := by
  exact advance_once 56834708374596794164739757590979400961973025449284255224 113669416749193588329479515181958426111397303855948110264 113669416749193588329479515181958426111397303855948110261 (by decide) state_319.1 state_319.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_321 : a 56834708374596794164739757590979400961973025449284454001 = 113669416749193588329479515181958426111397303855947911485 ∧ Prefix 56834708374596794164739757590979400961973025449284454001 := by
  apply advance_stretch 56834708374596794164739757590979400961973025449284255225 113669416749193588329479515181958426111397303855948110261 198776 (by decide) state_320.1 state_320.2 (by decide)
  · intro q hq hd
    change q ∣ 341008250247580764988438545545875654146740658610464730973 at hd
    have he : 341008250247580764988438545545875654146740658610464730973 = 1130039^1 * 1298993309^1 * 232308200171187901712852016933943727482823^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1130039 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1298993309 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_232308200171187901712852016933943727482823 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_322 : a 56834708374596794164739757590979400961973025449284454002 = 113669416749193588329479515181958426111397303855946781446 ∧ Prefix 56834708374596794164739757590979400961973025449284454002 := by
  exact advance_once 56834708374596794164739757590979400961973025449284454001 113669416749193588329479515181958426111397303855947911485 113669416749193588329479515181958426111397303855946781446 (by decide) state_321.1 state_321.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_323 : a 56834708374596794164739757590979400961973025449284454004 = 113669416749193588329479515181958426111397303855946781444 ∧ Prefix 56834708374596794164739757590979400961973025449284454004 := by
  apply advance_unit_stretch 56834708374596794164739757590979400961973025449284454002 113669416749193588329479515181958426111397303855946781446 2 (by decide) state_322.1 state_322.2 (by decide)
  · have hu : ∀ z : Fin 2, Nat.gcd (113669416749193588329479515181958426111397303855946781446-(z:ℕ)) 341008250247580764988438545545875654146740658610462470897 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_324 : a 56834708374596794164739757590979400961973025449284454005 = 113669416749193588329479515181958426111397303855946781441 ∧ Prefix 56834708374596794164739757590979400961973025449284454005 := by
  exact advance_once 56834708374596794164739757590979400961973025449284454004 113669416749193588329479515181958426111397303855946781444 113669416749193588329479515181958426111397303855946781441 (by decide) state_323.1 state_323.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_325 : a 56834708374596794164739757590979400961973025449284454639 = 113669416749193588329479515181958426111397303855946780807 ∧ Prefix 56834708374596794164739757590979400961973025449284454639 := by
  apply advance_unit_stretch 56834708374596794164739757590979400961973025449284454005 113669416749193588329479515181958426111397303855946781441 634 (by decide) state_324.1 state_324.2 (by decide)
  · have hu : ∀ z : Fin 634, Nat.gcd (113669416749193588329479515181958426111397303855946781441-(z:ℕ)) 341008250247580764988438545545875654146740658610462470893 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_326 : a 56834708374596794164739757590979400961973025449284454640 = 113669416749193588329479515181958426111397303855946779978 ∧ Prefix 56834708374596794164739757590979400961973025449284454640 := by
  exact advance_once 56834708374596794164739757590979400961973025449284454639 113669416749193588329479515181958426111397303855946780807 113669416749193588329479515181958426111397303855946779978 (by decide) state_325.1 state_325.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_327 : a 56834708374596794164739757590979400961973025449284454653 = 113669416749193588329479515181958426111397303855946779965 ∧ Prefix 56834708374596794164739757590979400961973025449284454653 := by
  apply advance_unit_stretch 56834708374596794164739757590979400961973025449284454640 113669416749193588329479515181958426111397303855946779978 13 (by decide) state_326.1 state_326.2 (by decide)
  · have hu : ∀ z : Fin 13, Nat.gcd (113669416749193588329479515181958426111397303855946779978-(z:ℕ)) 341008250247580764988438545545875654146740658610462469237 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_328 : a 56834708374596794164739757590979400961973025449284454654 = 113669416749193588329479515181958426111397303855946779876 ∧ Prefix 56834708374596794164739757590979400961973025449284454654 := by
  exact advance_once 56834708374596794164739757590979400961973025449284454653 113669416749193588329479515181958426111397303855946779965 113669416749193588329479515181958426111397303855946779876 (by decide) state_327.1 state_327.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_329 : a 56834708374596794164739757590979400961973025449284454655 = 113669416749193588329479515181958426111397303855946779875 ∧ Prefix 56834708374596794164739757590979400961973025449284454655 := by
  apply advance_unit_stretch 56834708374596794164739757590979400961973025449284454654 113669416749193588329479515181958426111397303855946779876 1 (by decide) state_328.1 state_328.2 (by decide)
  · have hu : ∀ z : Fin 1, Nat.gcd (113669416749193588329479515181958426111397303855946779876-(z:ℕ)) 341008250247580764988438545545875654146740658610462469061 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_330 : a 56834708374596794164739757590979400961973025449284454656 = 113669416749193588329479515181958426111397303855946779872 ∧ Prefix 56834708374596794164739757590979400961973025449284454656 := by
  exact advance_once 56834708374596794164739757590979400961973025449284454655 113669416749193588329479515181958426111397303855946779875 113669416749193588329479515181958426111397303855946779872 (by decide) state_329.1 state_329.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_331 : a 56834708374596794164739757590979400961973025449284454660 = 113669416749193588329479515181958426111397303855946779868 ∧ Prefix 56834708374596794164739757590979400961973025449284454660 := by
  apply advance_unit_stretch 56834708374596794164739757590979400961973025449284454656 113669416749193588329479515181958426111397303855946779872 4 (by decide) state_330.1 state_330.2 (by decide)
  · have hu : ∀ z : Fin 4, Nat.gcd (113669416749193588329479515181958426111397303855946779872-(z:ℕ)) 341008250247580764988438545545875654146740658610462469057 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_332 : a 56834708374596794164739757590979400961973025449284454661 = 113669416749193588329479515181958426111397303855946779861 ∧ Prefix 56834708374596794164739757590979400961973025449284454661 := by
  exact advance_once 56834708374596794164739757590979400961973025449284454660 113669416749193588329479515181958426111397303855946779868 113669416749193588329479515181958426111397303855946779861 (by decide) state_331.1 state_331.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_333 : a 56834708374596794164739757590979400961973025449284454662 = 113669416749193588329479515181958426111397303855946779860 ∧ Prefix 56834708374596794164739757590979400961973025449284454662 := by
  apply advance_unit_stretch 56834708374596794164739757590979400961973025449284454661 113669416749193588329479515181958426111397303855946779861 1 (by decide) state_332.1 state_332.2 (by decide)
  · have hu : ∀ z : Fin 1, Nat.gcd (113669416749193588329479515181958426111397303855946779861-(z:ℕ)) 341008250247580764988438545545875654146740658610462469045 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_334 : a 56834708374596794164739757590979400961973025449284454663 = 113669416749193588329479515181958426111397303855946779855 ∧ Prefix 56834708374596794164739757590979400961973025449284454663 := by
  exact advance_once 56834708374596794164739757590979400961973025449284454662 113669416749193588329479515181958426111397303855946779860 113669416749193588329479515181958426111397303855946779855 (by decide) state_333.1 state_333.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_335 : a 56834708374596794164739757590979400961973025449284454664 = 113669416749193588329479515181958426111397303855946779854 ∧ Prefix 56834708374596794164739757590979400961973025449284454664 := by
  apply advance_unit_stretch 56834708374596794164739757590979400961973025449284454663 113669416749193588329479515181958426111397303855946779855 1 (by decide) state_334.1 state_334.2 (by decide)
  · have hu : ∀ z : Fin 1, Nat.gcd (113669416749193588329479515181958426111397303855946779855-(z:ℕ)) 341008250247580764988438545545875654146740658610462469037 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_336 : a 56834708374596794164739757590979400961973025449284454665 = 113669416749193588329479515181958426111397303855946779821 ∧ Prefix 56834708374596794164739757590979400961973025449284454665 := by
  exact advance_once 56834708374596794164739757590979400961973025449284454664 113669416749193588329479515181958426111397303855946779854 113669416749193588329479515181958426111397303855946779821 (by decide) state_335.1 state_335.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_337 : a 56834708374596794164739757590979400961973025449284454667 = 113669416749193588329479515181958426111397303855946779819 ∧ Prefix 56834708374596794164739757590979400961973025449284454667 := by
  apply advance_unit_stretch 56834708374596794164739757590979400961973025449284454665 113669416749193588329479515181958426111397303855946779821 2 (by decide) state_336.1 state_336.2 (by decide)
  · have hu : ∀ z : Fin 2, Nat.gcd (113669416749193588329479515181958426111397303855946779821-(z:ℕ)) 341008250247580764988438545545875654146740658610462468973 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_338 : a 56834708374596794164739757590979400961973025449284454668 = 113669416749193588329479515181958426111397303855946779812 ∧ Prefix 56834708374596794164739757590979400961973025449284454668 := by
  exact advance_once 56834708374596794164739757590979400961973025449284454667 113669416749193588329479515181958426111397303855946779819 113669416749193588329479515181958426111397303855946779812 (by decide) state_337.1 state_337.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_339 : a 56834708374596794164739757590979400961973025449284455509 = 113669416749193588329479515181958426111397303855946778971 ∧ Prefix 56834708374596794164739757590979400961973025449284455509 := by
  apply advance_unit_stretch 56834708374596794164739757590979400961973025449284454668 113669416749193588329479515181958426111397303855946779812 841 (by decide) state_338.1 state_338.2 (by decide)
  · have hu : ∀ z : Fin 841, Nat.gcd (113669416749193588329479515181958426111397303855946779812-(z:ℕ)) 341008250247580764988438545545875654146740658610462468961 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_340 : a 56834708374596794164739757590979400961973025449284455510 = 113669416749193588329479515181958426111397303855946778112 ∧ Prefix 56834708374596794164739757590979400961973025449284455510 := by
  exact advance_once 56834708374596794164739757590979400961973025449284455509 113669416749193588329479515181958426111397303855946778971 113669416749193588329479515181958426111397303855946778112 (by decide) state_339.1 state_339.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_341 : a 56834708374596794164739757590979400961973025449284455512 = 113669416749193588329479515181958426111397303855946778110 ∧ Prefix 56834708374596794164739757590979400961973025449284455512 := by
  apply advance_unit_stretch 56834708374596794164739757590979400961973025449284455510 113669416749193588329479515181958426111397303855946778112 2 (by decide) state_340.1 state_340.2 (by decide)
  · have hu : ∀ z : Fin 2, Nat.gcd (113669416749193588329479515181958426111397303855946778112-(z:ℕ)) 341008250247580764988438545545875654146740658610462467245 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_342 : a 56834708374596794164739757590979400961973025449284455513 = 113669416749193588329479515181958426111397303855946778105 ∧ Prefix 56834708374596794164739757590979400961973025449284455513 := by
  exact advance_once 56834708374596794164739757590979400961973025449284455512 113669416749193588329479515181958426111397303855946778110 113669416749193588329479515181958426111397303855946778105 (by decide) state_341.1 state_341.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_343 : a 56834708374596794164739757590979400961973025449284455514 = 113669416749193588329479515181958426111397303855946778102 ∧ Prefix 56834708374596794164739757590979400961973025449284455514 := by
  exact advance_once 56834708374596794164739757590979400961973025449284455513 113669416749193588329479515181958426111397303855946778105 113669416749193588329479515181958426111397303855946778102 (by decide) state_342.1 state_342.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_344 : a 56834708374596794164739757590979400961973025449284455522 = 113669416749193588329479515181958426111397303855946778094 ∧ Prefix 56834708374596794164739757590979400961973025449284455522 := by
  apply advance_unit_stretch 56834708374596794164739757590979400961973025449284455514 113669416749193588329479515181958426111397303855946778102 8 (by decide) state_343.1 state_343.2 (by decide)
  · have hu : ∀ z : Fin 8, Nat.gcd (113669416749193588329479515181958426111397303855946778102-(z:ℕ)) 341008250247580764988438545545875654146740658610462467233 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_345 : a 56834708374596794164739757590979400961973025449284455523 = 113669416749193588329479515181958426111397303855946778083 ∧ Prefix 56834708374596794164739757590979400961973025449284455523 := by
  exact advance_once 56834708374596794164739757590979400961973025449284455522 113669416749193588329479515181958426111397303855946778094 113669416749193588329479515181958426111397303855946778083 (by decide) state_344.1 state_344.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_346 : a 56834708374596794164739757590979400961973025449284455525 = 113669416749193588329479515181958426111397303855946778081 ∧ Prefix 56834708374596794164739757590979400961973025449284455525 := by
  apply advance_unit_stretch 56834708374596794164739757590979400961973025449284455523 113669416749193588329479515181958426111397303855946778083 2 (by decide) state_345.1 state_345.2 (by decide)
  · have hu : ∀ z : Fin 2, Nat.gcd (113669416749193588329479515181958426111397303855946778083-(z:ℕ)) 341008250247580764988438545545875654146740658610462467213 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_347 : a 56834708374596794164739757590979400961973025449284455526 = 113669416749193588329479515181958426111397303855946778042 ∧ Prefix 56834708374596794164739757590979400961973025449284455526 := by
  exact advance_once 56834708374596794164739757590979400961973025449284455525 113669416749193588329479515181958426111397303855946778081 113669416749193588329479515181958426111397303855946778042 (by decide) state_346.1 state_346.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_348 : a 56834708374596794164739757590979400961973025449284457851 = 113669416749193588329479515181958426111397303855946775717 ∧ Prefix 56834708374596794164739757590979400961973025449284457851 := by
  apply advance_unit_stretch 56834708374596794164739757590979400961973025449284455526 113669416749193588329479515181958426111397303855946778042 2325 (by decide) state_347.1 state_347.2 (by decide)
  · have hu : ∀ z : Fin 2325, Nat.gcd (113669416749193588329479515181958426111397303855946778042-(z:ℕ)) 341008250247580764988438545545875654146740658610462467137 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_349 : a 56834708374596794164739757590979400961973025449284457852 = 113669416749193588329479515181958426111397303855946770958 ∧ Prefix 56834708374596794164739757590979400961973025449284457852 := by
  exact advance_once 56834708374596794164739757590979400961973025449284457851 113669416749193588329479515181958426111397303855946775717 113669416749193588329479515181958426111397303855946770958 (by decide) state_348.1 state_348.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_350 : a 56834708374596794164739757590979400961973025449284458009 = 113669416749193588329479515181958426111397303855946770801 ∧ Prefix 56834708374596794164739757590979400961973025449284458009 := by
  apply advance_unit_stretch 56834708374596794164739757590979400961973025449284457852 113669416749193588329479515181958426111397303855946770958 157 (by decide) state_349.1 state_349.2 (by decide)
  · have hu : ∀ z : Fin 157, Nat.gcd (113669416749193588329479515181958426111397303855946770958-(z:ℕ)) 341008250247580764988438545545875654146740658610462457621 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_351 : a 56834708374596794164739757590979400961973025449284458010 = 113669416749193588329479515181958426111397303855946770494 ∧ Prefix 56834708374596794164739757590979400961973025449284458010 := by
  exact advance_once 56834708374596794164739757590979400961973025449284458009 113669416749193588329479515181958426111397303855946770801 113669416749193588329479515181958426111397303855946770494 (by decide) state_350.1 state_350.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_352 : a 56834708374596794164739757590979400961973025449284458496 = 113669416749193588329479515181958426111397303855946770008 ∧ Prefix 56834708374596794164739757590979400961973025449284458496 := by
  apply advance_unit_stretch 56834708374596794164739757590979400961973025449284458010 113669416749193588329479515181958426111397303855946770494 486 (by decide) state_351.1 state_351.2 (by decide)
  · have hu : ∀ z : Fin 486, Nat.gcd (113669416749193588329479515181958426111397303855946770494-(z:ℕ)) 341008250247580764988438545545875654146740658610462457009 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_353 : a 56834708374596794164739757590979400961973025449284458497 = 113669416749193588329479515181958426111397303855946763461 ∧ Prefix 56834708374596794164739757590979400961973025449284458497 := by
  exact advance_once 56834708374596794164739757590979400961973025449284458496 113669416749193588329479515181958426111397303855946770008 113669416749193588329479515181958426111397303855946763461 (by decide) state_352.1 state_352.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_354 : a 56834708374596794164739757590979400961973025449284458502 = 113669416749193588329479515181958426111397303855946763456 ∧ Prefix 56834708374596794164739757590979400961973025449284458502 := by
  apply advance_unit_stretch 56834708374596794164739757590979400961973025449284458497 113669416749193588329479515181958426111397303855946763461 5 (by decide) state_353.1 state_353.2 (by decide)
  · have hu : ∀ z : Fin 5, Nat.gcd (113669416749193588329479515181958426111397303855946763461-(z:ℕ)) 341008250247580764988438545545875654146740658610462443917 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_355 : a 56834708374596794164739757590979400961973025449284458503 = 113669416749193588329479515181958426111397303855946763443 ∧ Prefix 56834708374596794164739757590979400961973025449284458503 := by
  exact advance_once 56834708374596794164739757590979400961973025449284458502 113669416749193588329479515181958426111397303855946763456 113669416749193588329479515181958426111397303855946763443 (by decide) state_354.1 state_354.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_356 : a 56834708374596794164739757590979400961973025449284458513 = 113669416749193588329479515181958426111397303855946763433 ∧ Prefix 56834708374596794164739757590979400961973025449284458513 := by
  apply advance_unit_stretch 56834708374596794164739757590979400961973025449284458503 113669416749193588329479515181958426111397303855946763443 10 (by decide) state_355.1 state_355.2 (by decide)
  · have hu : ∀ z : Fin 10, Nat.gcd (113669416749193588329479515181958426111397303855946763443-(z:ℕ)) 341008250247580764988438545545875654146740658610462443893 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_357 : a 56834708374596794164739757590979400961973025449284458514 = 113669416749193588329479515181958426111397303855946763380 ∧ Prefix 56834708374596794164739757590979400961973025449284458514 := by
  exact advance_once 56834708374596794164739757590979400961973025449284458513 113669416749193588329479515181958426111397303855946763433 113669416749193588329479515181958426111397303855946763380 (by decide) state_356.1 state_356.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_358 : a 56834708374596794164739757590979400961973025449284458516 = 113669416749193588329479515181958426111397303855946763378 ∧ Prefix 56834708374596794164739757590979400961973025449284458516 := by
  apply advance_unit_stretch 56834708374596794164739757590979400961973025449284458514 113669416749193588329479515181958426111397303855946763380 2 (by decide) state_357.1 state_357.2 (by decide)
  · have hu : ∀ z : Fin 2, Nat.gcd (113669416749193588329479515181958426111397303855946763380-(z:ℕ)) 341008250247580764988438545545875654146740658610462443789 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_359 : a 56834708374596794164739757590979400961973025449284458517 = 113669416749193588329479515181958426111397303855946763375 ∧ Prefix 56834708374596794164739757590979400961973025449284458517 := by
  exact advance_once 56834708374596794164739757590979400961973025449284458516 113669416749193588329479515181958426111397303855946763378 113669416749193588329479515181958426111397303855946763375 (by decide) state_358.1 state_358.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_360 : a 56834708374596794164739757590979400961973025449284458518 = 113669416749193588329479515181958426111397303855946763370 ∧ Prefix 56834708374596794164739757590979400961973025449284458518 := by
  exact advance_once 56834708374596794164739757590979400961973025449284458517 113669416749193588329479515181958426111397303855946763375 113669416749193588329479515181958426111397303855946763370 (by decide) state_359.1 state_359.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_361 : a 56834708374596794164739757590979400961973025449284458519 = 113669416749193588329479515181958426111397303855946763369 ∧ Prefix 56834708374596794164739757590979400961973025449284458519 := by
  apply advance_unit_stretch 56834708374596794164739757590979400961973025449284458518 113669416749193588329479515181958426111397303855946763370 1 (by decide) state_360.1 state_360.2 (by decide)
  · have hu : ∀ z : Fin 1, Nat.gcd (113669416749193588329479515181958426111397303855946763370-(z:ℕ)) 341008250247580764988438545545875654146740658610462443777 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_362 : a 56834708374596794164739757590979400961973025449284458520 = 113669416749193588329479515181958426111397303855946763360 ∧ Prefix 56834708374596794164739757590979400961973025449284458520 := by
  exact advance_once 56834708374596794164739757590979400961973025449284458519 113669416749193588329479515181958426111397303855946763369 113669416749193588329479515181958426111397303855946763360 (by decide) state_361.1 state_361.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_363 : a 56834708374596794164739757590979400961973025449284458528 = 113669416749193588329479515181958426111397303855946763352 ∧ Prefix 56834708374596794164739757590979400961973025449284458528 := by
  apply advance_unit_stretch 56834708374596794164739757590979400961973025449284458520 113669416749193588329479515181958426111397303855946763360 8 (by decide) state_362.1 state_362.2 (by decide)
  · have hu : ∀ z : Fin 8, Nat.gcd (113669416749193588329479515181958426111397303855946763360-(z:ℕ)) 341008250247580764988438545545875654146740658610462443761 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_364 : a 56834708374596794164739757590979400961973025449284458529 = 113669416749193588329479515181958426111397303855946763339 ∧ Prefix 56834708374596794164739757590979400961973025449284458529 := by
  exact advance_once 56834708374596794164739757590979400961973025449284458528 113669416749193588329479515181958426111397303855946763352 113669416749193588329479515181958426111397303855946763339 (by decide) state_363.1 state_363.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_365 : a 56834708374596794164739757590979400961973025449284458530 = 113669416749193588329479515181958426111397303855946763338 ∧ Prefix 56834708374596794164739757590979400961973025449284458530 := by
  apply advance_unit_stretch 56834708374596794164739757590979400961973025449284458529 113669416749193588329479515181958426111397303855946763339 1 (by decide) state_364.1 state_364.2 (by decide)
  · have hu : ∀ z : Fin 1, Nat.gcd (113669416749193588329479515181958426111397303855946763339-(z:ℕ)) 341008250247580764988438545545875654146740658610462443737 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_366 : a 56834708374596794164739757590979400961973025449284458531 = 113669416749193588329479515181958426111397303855946763321 ∧ Prefix 56834708374596794164739757590979400961973025449284458531 := by
  exact advance_once 56834708374596794164739757590979400961973025449284458530 113669416749193588329479515181958426111397303855946763338 113669416749193588329479515181958426111397303855946763321 (by decide) state_365.1 state_365.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_367 : a 56834708374596794164739757590979400961973025449284458532 = 113669416749193588329479515181958426111397303855946763318 ∧ Prefix 56834708374596794164739757590979400961973025449284458532 := by
  exact advance_once 56834708374596794164739757590979400961973025449284458531 113669416749193588329479515181958426111397303855946763321 113669416749193588329479515181958426111397303855946763318 (by decide) state_366.1 state_366.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_368 : a 56834708374596794164739757590979400961973025449284458570 = 113669416749193588329479515181958426111397303855946763280 ∧ Prefix 56834708374596794164739757590979400961973025449284458570 := by
  apply advance_unit_stretch 56834708374596794164739757590979400961973025449284458532 113669416749193588329479515181958426111397303855946763318 38 (by decide) state_367.1 state_367.2 (by decide)
  · have hu : ∀ z : Fin 38, Nat.gcd (113669416749193588329479515181958426111397303855946763318-(z:ℕ)) 341008250247580764988438545545875654146740658610462443701 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_369 : a 56834708374596794164739757590979400961973025449284458571 = 113669416749193588329479515181958426111397303855946763143 ∧ Prefix 56834708374596794164739757590979400961973025449284458571 := by
  exact advance_once 56834708374596794164739757590979400961973025449284458570 113669416749193588329479515181958426111397303855946763280 113669416749193588329479515181958426111397303855946763143 (by decide) state_368.1 state_368.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_370 : a 56834708374596794164739757590979400961973025449284458573 = 113669416749193588329479515181958426111397303855946763141 ∧ Prefix 56834708374596794164739757590979400961973025449284458573 := by
  apply advance_unit_stretch 56834708374596794164739757590979400961973025449284458571 113669416749193588329479515181958426111397303855946763143 2 (by decide) state_369.1 state_369.2 (by decide)
  · have hu : ∀ z : Fin 2, Nat.gcd (113669416749193588329479515181958426111397303855946763143-(z:ℕ)) 341008250247580764988438545545875654146740658610462443429 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_371 : a 56834708374596794164739757590979400961973025449284458574 = 113669416749193588329479515181958426111397303855946763138 ∧ Prefix 56834708374596794164739757590979400961973025449284458574 := by
  exact advance_once 56834708374596794164739757590979400961973025449284458573 113669416749193588329479515181958426111397303855946763141 113669416749193588329479515181958426111397303855946763138 (by decide) state_370.1 state_370.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_372 : a 56834708374596794164739757590979400961973025449284458577 = 113669416749193588329479515181958426111397303855946763135 ∧ Prefix 56834708374596794164739757590979400961973025449284458577 := by
  apply advance_unit_stretch 56834708374596794164739757590979400961973025449284458574 113669416749193588329479515181958426111397303855946763138 3 (by decide) state_371.1 state_371.2 (by decide)
  · have hu : ∀ z : Fin 3, Nat.gcd (113669416749193588329479515181958426111397303855946763138-(z:ℕ)) 341008250247580764988438545545875654146740658610462443425 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_373 : a 56834708374596794164739757590979400961973025449284458578 = 113669416749193588329479515181958426111397303855946763130 ∧ Prefix 56834708374596794164739757590979400961973025449284458578 := by
  exact advance_once 56834708374596794164739757590979400961973025449284458577 113669416749193588329479515181958426111397303855946763135 113669416749193588329479515181958426111397303855946763130 (by decide) state_372.1 state_372.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_374 : a 56834708374596794164739757590979400961973025449284458579 = 113669416749193588329479515181958426111397303855946763129 ∧ Prefix 56834708374596794164739757590979400961973025449284458579 := by
  apply advance_unit_stretch 56834708374596794164739757590979400961973025449284458578 113669416749193588329479515181958426111397303855946763130 1 (by decide) state_373.1 state_373.2 (by decide)
  · have hu : ∀ z : Fin 1, Nat.gcd (113669416749193588329479515181958426111397303855946763130-(z:ℕ)) 341008250247580764988438545545875654146740658610462443417 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_375 : a 56834708374596794164739757590979400961973025449284458580 = 113669416749193588329479515181958426111397303855946763126 ∧ Prefix 56834708374596794164739757590979400961973025449284458580 := by
  exact advance_once 56834708374596794164739757590979400961973025449284458579 113669416749193588329479515181958426111397303855946763129 113669416749193588329479515181958426111397303855946763126 (by decide) state_374.1 state_374.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_376 : a 56834708374596794164739757590979400961973025449284458618 = 113669416749193588329479515181958426111397303855946763088 ∧ Prefix 56834708374596794164739757590979400961973025449284458618 := by
  apply advance_unit_stretch 56834708374596794164739757590979400961973025449284458580 113669416749193588329479515181958426111397303855946763126 38 (by decide) state_375.1 state_375.2 (by decide)
  · have hu : ∀ z : Fin 38, Nat.gcd (113669416749193588329479515181958426111397303855946763126-(z:ℕ)) 341008250247580764988438545545875654146740658610462443413 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_377 : a 56834708374596794164739757590979400961973025449284458619 = 113669416749193588329479515181958426111397303855946763047 ∧ Prefix 56834708374596794164739757590979400961973025449284458619 := by
  exact advance_once 56834708374596794164739757590979400961973025449284458618 113669416749193588329479515181958426111397303855946763088 113669416749193588329479515181958426111397303855946763047 (by decide) state_376.1 state_376.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_378 : a 56834708374596794164739757590979400961973025449284458621 = 113669416749193588329479515181958426111397303855946763045 ∧ Prefix 56834708374596794164739757590979400961973025449284458621 := by
  apply advance_unit_stretch 56834708374596794164739757590979400961973025449284458619 113669416749193588329479515181958426111397303855946763047 2 (by decide) state_377.1 state_377.2 (by decide)
  · have hu : ∀ z : Fin 2, Nat.gcd (113669416749193588329479515181958426111397303855946763047-(z:ℕ)) 341008250247580764988438545545875654146740658610462443333 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_379 : a 56834708374596794164739757590979400961973025449284458622 = 113669416749193588329479515181958426111397303855946763042 ∧ Prefix 56834708374596794164739757590979400961973025449284458622 := by
  exact advance_once 56834708374596794164739757590979400961973025449284458621 113669416749193588329479515181958426111397303855946763045 113669416749193588329479515181958426111397303855946763042 (by decide) state_378.1 state_378.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_380 : a 56834708374596794164739757590979400961973025449284458632 = 113669416749193588329479515181958426111397303855946763032 ∧ Prefix 56834708374596794164739757590979400961973025449284458632 := by
  apply advance_unit_stretch 56834708374596794164739757590979400961973025449284458622 113669416749193588329479515181958426111397303855946763042 10 (by decide) state_379.1 state_379.2 (by decide)
  · have hu : ∀ z : Fin 10, Nat.gcd (113669416749193588329479515181958426111397303855946763042-(z:ℕ)) 341008250247580764988438545545875654146740658610462443329 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_381 : a 56834708374596794164739757590979400961973025449284458633 = 113669416749193588329479515181958426111397303855946763015 ∧ Prefix 56834708374596794164739757590979400961973025449284458633 := by
  exact advance_once 56834708374596794164739757590979400961973025449284458632 113669416749193588329479515181958426111397303855946763032 113669416749193588329479515181958426111397303855946763015 (by decide) state_380.1 state_380.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_382 : a 56834708374596794164739757590979400961973025449284458634 = 113669416749193588329479515181958426111397303855946763012 ∧ Prefix 56834708374596794164739757590979400961973025449284458634 := by
  exact advance_once 56834708374596794164739757590979400961973025449284458633 113669416749193588329479515181958426111397303855946763015 113669416749193588329479515181958426111397303855946763012 (by decide) state_381.1 state_381.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_383 : a 56834708374596794164739757590979400961973025449284458645 = 113669416749193588329479515181958426111397303855946763001 ∧ Prefix 56834708374596794164739757590979400961973025449284458645 := by
  apply advance_unit_stretch 56834708374596794164739757590979400961973025449284458634 113669416749193588329479515181958426111397303855946763012 11 (by decide) state_382.1 state_382.2 (by decide)
  · have hu : ∀ z : Fin 11, Nat.gcd (113669416749193588329479515181958426111397303855946763012-(z:ℕ)) 341008250247580764988438545545875654146740658610462443293 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_384 : a 56834708374596794164739757590979400961973025449284458646 = 113669416749193588329479515181958426111397303855946762988 ∧ Prefix 56834708374596794164739757590979400961973025449284458646 := by
  exact advance_once 56834708374596794164739757590979400961973025449284458645 113669416749193588329479515181958426111397303855946763001 113669416749193588329479515181958426111397303855946762988 (by decide) state_383.1 state_383.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_385 : a 56834708374596794164739757590979400961973025449284458650 = 113669416749193588329479515181958426111397303855946762984 ∧ Prefix 56834708374596794164739757590979400961973025449284458650 := by
  apply advance_unit_stretch 56834708374596794164739757590979400961973025449284458646 113669416749193588329479515181958426111397303855946762988 4 (by decide) state_384.1 state_384.2 (by decide)
  · have hu : ∀ z : Fin 4, Nat.gcd (113669416749193588329479515181958426111397303855946762988-(z:ℕ)) 341008250247580764988438545545875654146740658610462443269 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_386 : a 56834708374596794164739757590979400961973025449284458651 = 113669416749193588329479515181958426111397303855946762977 ∧ Prefix 56834708374596794164739757590979400961973025449284458651 := by
  exact advance_once 56834708374596794164739757590979400961973025449284458650 113669416749193588329479515181958426111397303855946762984 113669416749193588329479515181958426111397303855946762977 (by decide) state_385.1 state_385.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_387 : a 56834708374596794164739757590979400961973025449284458672 = 113669416749193588329479515181958426111397303855946762956 ∧ Prefix 56834708374596794164739757590979400961973025449284458672 := by
  apply advance_unit_stretch 56834708374596794164739757590979400961973025449284458651 113669416749193588329479515181958426111397303855946762977 21 (by decide) state_386.1 state_386.2 (by decide)
  · have hu : ∀ z : Fin 21, Nat.gcd (113669416749193588329479515181958426111397303855946762977-(z:ℕ)) 341008250247580764988438545545875654146740658610462443257 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_388 : a 56834708374596794164739757590979400961973025449284458673 = 113669416749193588329479515181958426111397303855946762903 ∧ Prefix 56834708374596794164739757590979400961973025449284458673 := by
  exact advance_once 56834708374596794164739757590979400961973025449284458672 113669416749193588329479515181958426111397303855946762956 113669416749193588329479515181958426111397303855946762903 (by decide) state_387.1 state_387.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_389 : a 56834708374596794164739757590979400961973025449284458675 = 113669416749193588329479515181958426111397303855946762901 ∧ Prefix 56834708374596794164739757590979400961973025449284458675 := by
  apply advance_unit_stretch 56834708374596794164739757590979400961973025449284458673 113669416749193588329479515181958426111397303855946762903 2 (by decide) state_388.1 state_388.2 (by decide)
  · have hu : ∀ z : Fin 2, Nat.gcd (113669416749193588329479515181958426111397303855946762903-(z:ℕ)) 341008250247580764988438545545875654146740658610462443153 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_390 : a 56834708374596794164739757590979400961973025449284458676 = 113669416749193588329479515181958426111397303855946762898 ∧ Prefix 56834708374596794164739757590979400961973025449284458676 := by
  exact advance_once 56834708374596794164739757590979400961973025449284458675 113669416749193588329479515181958426111397303855946762901 113669416749193588329479515181958426111397303855946762898 (by decide) state_389.1 state_389.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_391 : a 56834708374596794164739757590979400961973025449284459131 = 113669416749193588329479515181958426111397303855946762443 ∧ Prefix 56834708374596794164739757590979400961973025449284459131 := by
  apply advance_unit_stretch 56834708374596794164739757590979400961973025449284458676 113669416749193588329479515181958426111397303855946762898 455 (by decide) state_390.1 state_390.2 (by decide)
  · have hu : ∀ z : Fin 455, Nat.gcd (113669416749193588329479515181958426111397303855946762898-(z:ℕ)) 341008250247580764988438545545875654146740658610462443149 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_392 : a 56834708374596794164739757590979400961973025449284459132 = 113669416749193588329479515181958426111397303855946761472 ∧ Prefix 56834708374596794164739757590979400961973025449284459132 := by
  exact advance_once 56834708374596794164739757590979400961973025449284459131 113669416749193588329479515181958426111397303855946762443 113669416749193588329479515181958426111397303855946761472 (by decide) state_391.1 state_391.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_393 : a 56834708374596794164739757590979400961973025449284459134 = 113669416749193588329479515181958426111397303855946761470 ∧ Prefix 56834708374596794164739757590979400961973025449284459134 := by
  apply advance_unit_stretch 56834708374596794164739757590979400961973025449284459132 113669416749193588329479515181958426111397303855946761472 2 (by decide) state_392.1 state_392.2 (by decide)
  · have hu : ∀ z : Fin 2, Nat.gcd (113669416749193588329479515181958426111397303855946761472-(z:ℕ)) 341008250247580764988438545545875654146740658610462441209 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_394 : a 56834708374596794164739757590979400961973025449284459135 = 113669416749193588329479515181958426111397303855946761467 ∧ Prefix 56834708374596794164739757590979400961973025449284459135 := by
  exact advance_once 56834708374596794164739757590979400961973025449284459134 113669416749193588329479515181958426111397303855946761470 113669416749193588329479515181958426111397303855946761467 (by decide) state_393.1 state_393.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_395 : a 56834708374596794164739757590979400961973025449284459137 = 113669416749193588329479515181958426111397303855946761465 ∧ Prefix 56834708374596794164739757590979400961973025449284459137 := by
  apply advance_unit_stretch 56834708374596794164739757590979400961973025449284459135 113669416749193588329479515181958426111397303855946761467 2 (by decide) state_394.1 state_394.2 (by decide)
  · have hu : ∀ z : Fin 2, Nat.gcd (113669416749193588329479515181958426111397303855946761467-(z:ℕ)) 341008250247580764988438545545875654146740658610462441205 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_396 : a 56834708374596794164739757590979400961973025449284459138 = 113669416749193588329479515181958426111397303855946761460 ∧ Prefix 56834708374596794164739757590979400961973025449284459138 := by
  exact advance_once 56834708374596794164739757590979400961973025449284459137 113669416749193588329479515181958426111397303855946761465 113669416749193588329479515181958426111397303855946761460 (by decide) state_395.1 state_395.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_397 : a 56834708374596794164739757590979400961973025449284459140 = 113669416749193588329479515181958426111397303855946761458 ∧ Prefix 56834708374596794164739757590979400961973025449284459140 := by
  apply advance_unit_stretch 56834708374596794164739757590979400961973025449284459138 113669416749193588329479515181958426111397303855946761460 2 (by decide) state_396.1 state_396.2 (by decide)
  · have hu : ∀ z : Fin 2, Nat.gcd (113669416749193588329479515181958426111397303855946761460-(z:ℕ)) 341008250247580764988438545545875654146740658610462441197 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_398 : a 56834708374596794164739757590979400961973025449284459141 = 113669416749193588329479515181958426111397303855946761437 ∧ Prefix 56834708374596794164739757590979400961973025449284459141 := by
  exact advance_once 56834708374596794164739757590979400961973025449284459140 113669416749193588329479515181958426111397303855946761458 113669416749193588329479515181958426111397303855946761437 (by decide) state_397.1 state_397.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_399 : a 56834708374596794164739757590979400961973025449284523860 = 113669416749193588329479515181958426111397303855946696718 ∧ Prefix 56834708374596794164739757590979400961973025449284523860 := by
  apply advance_stretch 56834708374596794164739757590979400961973025449284459141 113669416749193588329479515181958426111397303855946761437 64719 (by decide) state_398.1 state_398.2 (by decide)
  · intro q hq hd
    change q ∣ 341008250247580764988438545545875654146740658610462441157 at hd
    have he : 341008250247580764988438545545875654146740658610462441157 = 634177^1 * 7215927819323^1 * 1133921549395529623^1 * 65717224010584619929^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_634177 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_7215927819323 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1133921549395529623 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_65717224010584619929 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_400 : a 56834708374596794164739757590979400961973025449284523861 = 113669416749193588329479515181958426111397303855946062541 ∧ Prefix 56834708374596794164739757590979400961973025449284523861 := by
  exact advance_once 56834708374596794164739757590979400961973025449284523860 113669416749193588329479515181958426111397303855946696718 113669416749193588329479515181958426111397303855946062541 (by decide) state_399.1 state_399.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_401 : a 56834708374596794164739757590979400961973025449284523862 = 113669416749193588329479515181958426111397303855946062540 ∧ Prefix 56834708374596794164739757590979400961973025449284523862 := by
  apply advance_unit_stretch 56834708374596794164739757590979400961973025449284523861 113669416749193588329479515181958426111397303855946062541 1 (by decide) state_400.1 state_400.2 (by decide)
  · have hu : ∀ z : Fin 1, Nat.gcd (113669416749193588329479515181958426111397303855946062541-(z:ℕ)) 341008250247580764988438545545875654146740658610461172805 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_402 : a 56834708374596794164739757590979400961973025449284523863 = 113669416749193588329479515181958426111397303855946062535 ∧ Prefix 56834708374596794164739757590979400961973025449284523863 := by
  exact advance_once 56834708374596794164739757590979400961973025449284523862 113669416749193588329479515181958426111397303855946062540 113669416749193588329479515181958426111397303855946062535 (by decide) state_401.1 state_401.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_403 : a 56834708374596794164739757590979400961973025449284523865 = 113669416749193588329479515181958426111397303855946062533 ∧ Prefix 56834708374596794164739757590979400961973025449284523865 := by
  apply advance_unit_stretch 56834708374596794164739757590979400961973025449284523863 113669416749193588329479515181958426111397303855946062535 2 (by decide) state_402.1 state_402.2 (by decide)
  · have hu : ∀ z : Fin 2, Nat.gcd (113669416749193588329479515181958426111397303855946062535-(z:ℕ)) 341008250247580764988438545545875654146740658610461172797 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_404 : a 56834708374596794164739757590979400961973025449284523866 = 113669416749193588329479515181958426111397303855946062500 ∧ Prefix 56834708374596794164739757590979400961973025449284523866 := by
  exact advance_once 56834708374596794164739757590979400961973025449284523865 113669416749193588329479515181958426111397303855946062533 113669416749193588329479515181958426111397303855946062500 (by decide) state_403.1 state_403.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_405 : a 56834708374596794164739757590979400961973025449284524241 = 113669416749193588329479515181958426111397303855946062125 ∧ Prefix 56834708374596794164739757590979400961973025449284524241 := by
  apply advance_unit_stretch 56834708374596794164739757590979400961973025449284523866 113669416749193588329479515181958426111397303855946062500 375 (by decide) state_404.1 state_404.2 (by decide)
  · have hu : ∀ z : Fin 375, Nat.gcd (113669416749193588329479515181958426111397303855946062500-(z:ℕ)) 341008250247580764988438545545875654146740658610461172733 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_406 : a 56834708374596794164739757590979400961973025449284524242 = 113669416749193588329479515181958426111397303855946061554 ∧ Prefix 56834708374596794164739757590979400961973025449284524242 := by
  exact advance_once 56834708374596794164739757590979400961973025449284524241 113669416749193588329479515181958426111397303855946062125 113669416749193588329479515181958426111397303855946061554 (by decide) state_405.1 state_405.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_407 : a 56834708374596794164739757590979400961973025449284524247 = 113669416749193588329479515181958426111397303855946061549 ∧ Prefix 56834708374596794164739757590979400961973025449284524247 := by
  apply advance_unit_stretch 56834708374596794164739757590979400961973025449284524242 113669416749193588329479515181958426111397303855946061554 5 (by decide) state_406.1 state_406.2 (by decide)
  · have hu : ∀ z : Fin 5, Nat.gcd (113669416749193588329479515181958426111397303855946061554-(z:ℕ)) 341008250247580764988438545545875654146740658610461171593 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_408 : a 56834708374596794164739757590979400961973025449284524248 = 113669416749193588329479515181958426111397303855946061542 ∧ Prefix 56834708374596794164739757590979400961973025449284524248 := by
  exact advance_once 56834708374596794164739757590979400961973025449284524247 113669416749193588329479515181958426111397303855946061549 113669416749193588329479515181958426111397303855946061542 (by decide) state_407.1 state_407.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_409 : a 56834708374596794164739757590979400961973025449284524256 = 113669416749193588329479515181958426111397303855946061534 ∧ Prefix 56834708374596794164739757590979400961973025449284524256 := by
  apply advance_unit_stretch 56834708374596794164739757590979400961973025449284524248 113669416749193588329479515181958426111397303855946061542 8 (by decide) state_408.1 state_408.2 (by decide)
  · have hu : ∀ z : Fin 8, Nat.gcd (113669416749193588329479515181958426111397303855946061542-(z:ℕ)) 341008250247580764988438545545875654146740658610461171581 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_410 : a 56834708374596794164739757590979400961973025449284524257 = 113669416749193588329479515181958426111397303855946061521 ∧ Prefix 56834708374596794164739757590979400961973025449284524257 := by
  exact advance_once 56834708374596794164739757590979400961973025449284524256 113669416749193588329479515181958426111397303855946061534 113669416749193588329479515181958426111397303855946061521 (by decide) state_409.1 state_409.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_411 : a 56834708374596794164739757590979400961973025449284524489 = 113669416749193588329479515181958426111397303855946061289 ∧ Prefix 56834708374596794164739757590979400961973025449284524489 := by
  apply advance_unit_stretch 56834708374596794164739757590979400961973025449284524257 113669416749193588329479515181958426111397303855946061521 232 (by decide) state_410.1 state_410.2 (by decide)
  · have hu : ∀ z : Fin 232, Nat.gcd (113669416749193588329479515181958426111397303855946061521-(z:ℕ)) 341008250247580764988438545545875654146740658610461171557 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_412 : a 56834708374596794164739757590979400961973025449284524490 = 113669416749193588329479515181958426111397303855946060906 ∧ Prefix 56834708374596794164739757590979400961973025449284524490 := by
  exact advance_once 56834708374596794164739757590979400961973025449284524489 113669416749193588329479515181958426111397303855946061289 113669416749193588329479515181958426111397303855946060906 (by decide) state_411.1 state_411.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_413 : a 56834708374596794164739757590979400961973025449284524492 = 113669416749193588329479515181958426111397303855946060904 ∧ Prefix 56834708374596794164739757590979400961973025449284524492 := by
  apply advance_unit_stretch 56834708374596794164739757590979400961973025449284524490 113669416749193588329479515181958426111397303855946060906 2 (by decide) state_412.1 state_412.2 (by decide)
  · have hu : ∀ z : Fin 2, Nat.gcd (113669416749193588329479515181958426111397303855946060906-(z:ℕ)) 341008250247580764988438545545875654146740658610461170793 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_414 : a 56834708374596794164739757590979400961973025449284524493 = 113669416749193588329479515181958426111397303855946060901 ∧ Prefix 56834708374596794164739757590979400961973025449284524493 := by
  exact advance_once 56834708374596794164739757590979400961973025449284524492 113669416749193588329479515181958426111397303855946060904 113669416749193588329479515181958426111397303855946060901 (by decide) state_413.1 state_413.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_415 : a 56834708374596794164739757590979400961973025449284524510 = 113669416749193588329479515181958426111397303855946060884 ∧ Prefix 56834708374596794164739757590979400961973025449284524510 := by
  apply advance_unit_stretch 56834708374596794164739757590979400961973025449284524493 113669416749193588329479515181958426111397303855946060901 17 (by decide) state_414.1 state_414.2 (by decide)
  · have hu : ∀ z : Fin 17, Nat.gcd (113669416749193588329479515181958426111397303855946060901-(z:ℕ)) 341008250247580764988438545545875654146740658610461170789 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_416 : a 56834708374596794164739757590979400961973025449284524511 = 113669416749193588329479515181958426111397303855946060853 ∧ Prefix 56834708374596794164739757590979400961973025449284524511 := by
  exact advance_once 56834708374596794164739757590979400961973025449284524510 113669416749193588329479515181958426111397303855946060884 113669416749193588329479515181958426111397303855946060853 (by decide) state_415.1 state_415.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_417 : a 56834708374596794164739757590979400961973025449284524514 = 113669416749193588329479515181958426111397303855946060850 ∧ Prefix 56834708374596794164739757590979400961973025449284524514 := by
  apply advance_unit_stretch 56834708374596794164739757590979400961973025449284524511 113669416749193588329479515181958426111397303855946060853 3 (by decide) state_416.1 state_416.2 (by decide)
  · have hu : ∀ z : Fin 3, Nat.gcd (113669416749193588329479515181958426111397303855946060853-(z:ℕ)) 341008250247580764988438545545875654146740658610461170729 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_418 : a 56834708374596794164739757590979400961973025449284524515 = 113669416749193588329479515181958426111397303855946060839 ∧ Prefix 56834708374596794164739757590979400961973025449284524515 := by
  exact advance_once 56834708374596794164739757590979400961973025449284524514 113669416749193588329479515181958426111397303855946060850 113669416749193588329479515181958426111397303855946060839 (by decide) state_417.1 state_417.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_419 : a 56834708374596794164739757590979400961973025449284524516 = 113669416749193588329479515181958426111397303855946060838 ∧ Prefix 56834708374596794164739757590979400961973025449284524516 := by
  apply advance_unit_stretch 56834708374596794164739757590979400961973025449284524515 113669416749193588329479515181958426111397303855946060839 1 (by decide) state_418.1 state_418.2 (by decide)
  · have hu : ∀ z : Fin 1, Nat.gcd (113669416749193588329479515181958426111397303855946060839-(z:ℕ)) 341008250247580764988438545545875654146740658610461170709 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_420 : a 56834708374596794164739757590979400961973025449284524517 = 113669416749193588329479515181958426111397303855946060829 ∧ Prefix 56834708374596794164739757590979400961973025449284524517 := by
  exact advance_once 56834708374596794164739757590979400961973025449284524516 113669416749193588329479515181958426111397303855946060838 113669416749193588329479515181958426111397303855946060829 (by decide) state_419.1 state_419.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_421 : a 56834708374596794164739757590979400961973025449284524779 = 113669416749193588329479515181958426111397303855946060567 ∧ Prefix 56834708374596794164739757590979400961973025449284524779 := by
  apply advance_unit_stretch 56834708374596794164739757590979400961973025449284524517 113669416749193588329479515181958426111397303855946060829 262 (by decide) state_420.1 state_420.2 (by decide)
  · have hu : ∀ z : Fin 262, Nat.gcd (113669416749193588329479515181958426111397303855946060829-(z:ℕ)) 341008250247580764988438545545875654146740658610461170693 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_422 : a 56834708374596794164739757590979400961973025449284524780 = 113669416749193588329479515181958426111397303855946059014 ∧ Prefix 56834708374596794164739757590979400961973025449284524780 := by
  exact advance_once 56834708374596794164739757590979400961973025449284524779 113669416749193588329479515181958426111397303855946060567 113669416749193588329479515181958426111397303855946059014 (by decide) state_421.1 state_421.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_423 : a 56834708374596794164739757590979400961973025449284524781 = 113669416749193588329479515181958426111397303855946059011 ∧ Prefix 56834708374596794164739757590979400961973025449284524781 := by
  exact advance_once 56834708374596794164739757590979400961973025449284524780 113669416749193588329479515181958426111397303855946059014 113669416749193588329479515181958426111397303855946059011 (by decide) state_422.1 state_422.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_424 : a 56834708374596794164739757590979400961973025449284524782 = 113669416749193588329479515181958426111397303855946059010 ∧ Prefix 56834708374596794164739757590979400961973025449284524782 := by
  apply advance_unit_stretch 56834708374596794164739757590979400961973025449284524781 113669416749193588329479515181958426111397303855946059011 1 (by decide) state_423.1 state_423.2 (by decide)
  · have hu : ∀ z : Fin 1, Nat.gcd (113669416749193588329479515181958426111397303855946059011-(z:ℕ)) 341008250247580764988438545545875654146740658610461167585 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_425 : a 56834708374596794164739757590979400961973025449284524783 = 113669416749193588329479515181958426111397303855946059005 ∧ Prefix 56834708374596794164739757590979400961973025449284524783 := by
  exact advance_once 56834708374596794164739757590979400961973025449284524782 113669416749193588329479515181958426111397303855946059010 113669416749193588329479515181958426111397303855946059005 (by decide) state_424.1 state_424.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_426 : a 56834708374596794164739757590979400961973025449284524784 = 113669416749193588329479515181958426111397303855946059002 ∧ Prefix 56834708374596794164739757590979400961973025449284524784 := by
  exact advance_once 56834708374596794164739757590979400961973025449284524783 113669416749193588329479515181958426111397303855946059005 113669416749193588329479515181958426111397303855946059002 (by decide) state_425.1 state_425.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_427 : a 56834708374596794164739757590979400961973025449284524786 = 113669416749193588329479515181958426111397303855946059000 ∧ Prefix 56834708374596794164739757590979400961973025449284524786 := by
  apply advance_unit_stretch 56834708374596794164739757590979400961973025449284524784 113669416749193588329479515181958426111397303855946059002 2 (by decide) state_426.1 state_426.2 (by decide)
  · have hu : ∀ z : Fin 2, Nat.gcd (113669416749193588329479515181958426111397303855946059002-(z:ℕ)) 341008250247580764988438545545875654146740658610461167573 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_428 : a 56834708374596794164739757590979400961973025449284524787 = 113669416749193588329479515181958426111397303855946058971 ∧ Prefix 56834708374596794164739757590979400961973025449284524787 := by
  exact advance_once 56834708374596794164739757590979400961973025449284524786 113669416749193588329479515181958426111397303855946059000 113669416749193588329479515181958426111397303855946058971 (by decide) state_427.1 state_427.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_429 : a 56834708374596794164739757590979400961973025449284524789 = 113669416749193588329479515181958426111397303855946058969 ∧ Prefix 56834708374596794164739757590979400961973025449284524789 := by
  apply advance_unit_stretch 56834708374596794164739757590979400961973025449284524787 113669416749193588329479515181958426111397303855946058971 2 (by decide) state_428.1 state_428.2 (by decide)
  · have hu : ∀ z : Fin 2, Nat.gcd (113669416749193588329479515181958426111397303855946058971-(z:ℕ)) 341008250247580764988438545545875654146740658610461167517 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_430 : a 56834708374596794164739757590979400961973025449284524790 = 113669416749193588329479515181958426111397303855946058936 ∧ Prefix 56834708374596794164739757590979400961973025449284524790 := by
  exact advance_once 56834708374596794164739757590979400961973025449284524789 113669416749193588329479515181958426111397303855946058969 113669416749193588329479515181958426111397303855946058936 (by decide) state_429.1 state_429.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_431 : a 56834708374596794164739757590979400961973025449284524819 = 113669416749193588329479515181958426111397303855946058907 ∧ Prefix 56834708374596794164739757590979400961973025449284524819 := by
  apply advance_unit_stretch 56834708374596794164739757590979400961973025449284524790 113669416749193588329479515181958426111397303855946058936 29 (by decide) state_430.1 state_430.2 (by decide)
  · have hu : ∀ z : Fin 29, Nat.gcd (113669416749193588329479515181958426111397303855946058936-(z:ℕ)) 341008250247580764988438545545875654146740658610461167453 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_432 : a 56834708374596794164739757590979400961973025449284524820 = 113669416749193588329479515181958426111397303855946058726 ∧ Prefix 56834708374596794164739757590979400961973025449284524820 := by
  exact advance_once 56834708374596794164739757590979400961973025449284524819 113669416749193588329479515181958426111397303855946058907 113669416749193588329479515181958426111397303855946058726 (by decide) state_431.1 state_431.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_433 : a 56834708374596794164739757590979400961973025449284525052 = 113669416749193588329479515181958426111397303855946058494 ∧ Prefix 56834708374596794164739757590979400961973025449284525052 := by
  apply advance_unit_stretch 56834708374596794164739757590979400961973025449284524820 113669416749193588329479515181958426111397303855946058726 232 (by decide) state_432.1 state_432.2 (by decide)
  · have hu : ∀ z : Fin 232, Nat.gcd (113669416749193588329479515181958426111397303855946058726-(z:ℕ)) 341008250247580764988438545545875654146740658610461167093 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_434 : a 56834708374596794164739757590979400961973025449284525053 = 113669416749193588329479515181958426111397303855946058217 ∧ Prefix 56834708374596794164739757590979400961973025449284525053 := by
  exact advance_once 56834708374596794164739757590979400961973025449284525052 113669416749193588329479515181958426111397303855946058494 113669416749193588329479515181958426111397303855946058217 (by decide) state_433.1 state_433.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_435 : a 56834708374596794164739757590979400961973025449284525073 = 113669416749193588329479515181958426111397303855946058197 ∧ Prefix 56834708374596794164739757590979400961973025449284525073 := by
  apply advance_unit_stretch 56834708374596794164739757590979400961973025449284525053 113669416749193588329479515181958426111397303855946058217 20 (by decide) state_434.1 state_434.2 (by decide)
  · have hu : ∀ z : Fin 20, Nat.gcd (113669416749193588329479515181958426111397303855946058217-(z:ℕ)) 341008250247580764988438545545875654146740658610461166541 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_436 : a 56834708374596794164739757590979400961973025449284525074 = 113669416749193588329479515181958426111397303855946057914 ∧ Prefix 56834708374596794164739757590979400961973025449284525074 := by
  exact advance_once 56834708374596794164739757590979400961973025449284525073 113669416749193588329479515181958426111397303855946058197 113669416749193588329479515181958426111397303855946057914 (by decide) state_435.1 state_435.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_437 : a 56834708374596794164739757590979400961973025449284525075 = 113669416749193588329479515181958426111397303855946057913 ∧ Prefix 56834708374596794164739757590979400961973025449284525075 := by
  apply advance_unit_stretch 56834708374596794164739757590979400961973025449284525074 113669416749193588329479515181958426111397303855946057914 1 (by decide) state_436.1 state_436.2 (by decide)
  · have hu : ∀ z : Fin 1, Nat.gcd (113669416749193588329479515181958426111397303855946057914-(z:ℕ)) 341008250247580764988438545545875654146740658610461165977 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_438 : a 56834708374596794164739757590979400961973025449284525076 = 113669416749193588329479515181958426111397303855946057902 ∧ Prefix 56834708374596794164739757590979400961973025449284525076 := by
  exact advance_once 56834708374596794164739757590979400961973025449284525075 113669416749193588329479515181958426111397303855946057913 113669416749193588329479515181958426111397303855946057902 (by decide) state_437.1 state_437.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_439 : a 56834708374596794164739757590979400961973025449284525077 = 113669416749193588329479515181958426111397303855946057901 ∧ Prefix 56834708374596794164739757590979400961973025449284525077 := by
  apply advance_unit_stretch 56834708374596794164739757590979400961973025449284525076 113669416749193588329479515181958426111397303855946057902 1 (by decide) state_438.1 state_438.2 (by decide)
  · have hu : ∀ z : Fin 1, Nat.gcd (113669416749193588329479515181958426111397303855946057902-(z:ℕ)) 341008250247580764988438545545875654146740658610461165957 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_440 : a 56834708374596794164739757590979400961973025449284525078 = 113669416749193588329479515181958426111397303855946057898 ∧ Prefix 56834708374596794164739757590979400961973025449284525078 := by
  exact advance_once 56834708374596794164739757590979400961973025449284525077 113669416749193588329479515181958426111397303855946057901 113669416749193588329479515181958426111397303855946057898 (by decide) state_439.1 state_439.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_441 : a 56834708374596794164739757590979400961973025449284525099 = 113669416749193588329479515181958426111397303855946057877 ∧ Prefix 56834708374596794164739757590979400961973025449284525099 := by
  apply advance_unit_stretch 56834708374596794164739757590979400961973025449284525078 113669416749193588329479515181958426111397303855946057898 21 (by decide) state_440.1 state_440.2 (by decide)
  · have hu : ∀ z : Fin 21, Nat.gcd (113669416749193588329479515181958426111397303855946057898-(z:ℕ)) 341008250247580764988438545545875654146740658610461165953 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_442 : a 56834708374596794164739757590979400961973025449284525100 = 113669416749193588329479515181958426111397303855946057846 ∧ Prefix 56834708374596794164739757590979400961973025449284525100 := by
  exact advance_once 56834708374596794164739757590979400961973025449284525099 113669416749193588329479515181958426111397303855946057877 113669416749193588329479515181958426111397303855946057846 (by decide) state_441.1 state_441.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_443 : a 56834708374596794164739757590979400961973025449284541968 = 113669416749193588329479515181958426111397303855946040978 ∧ Prefix 56834708374596794164739757590979400961973025449284541968 := by
  apply advance_stretch 56834708374596794164739757590979400961973025449284525100 113669416749193588329479515181958426111397303855946057846 16868 (by decide) state_442.1 state_442.2 (by decide)
  · intro q hq hd
    change q ∣ 341008250247580764988438545545875654146740658610461165893 at hd
    have he : 341008250247580764988438545545875654146740658610461165893 = 30983^1 * 251957238865823^1 * 151544319221^1 * 178674574776743^1 * 1613288955359^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_30983 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_251957238865823 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_151544319221 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_178674574776743 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1613288955359 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_444 : a 56834708374596794164739757590979400961973025449284541969 = 113669416749193588329479515181958426111397303855946009995 ∧ Prefix 56834708374596794164739757590979400961973025449284541969 := by
  exact advance_once 56834708374596794164739757590979400961973025449284541968 113669416749193588329479515181958426111397303855946040978 113669416749193588329479515181958426111397303855946009995 (by decide) state_443.1 state_443.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_445 : a 56834708374596794164739757590979400961973025449284541970 = 113669416749193588329479515181958426111397303855946009994 ∧ Prefix 56834708374596794164739757590979400961973025449284541970 := by
  apply advance_unit_stretch 56834708374596794164739757590979400961973025449284541969 113669416749193588329479515181958426111397303855946009995 1 (by decide) state_444.1 state_444.2 (by decide)
  · have hu : ∀ z : Fin 1, Nat.gcd (113669416749193588329479515181958426111397303855946009995-(z:ℕ)) 341008250247580764988438545545875654146740658610461103929 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_446 : a 56834708374596794164739757590979400961973025449284541971 = 113669416749193588329479515181958426111397303855946009991 ∧ Prefix 56834708374596794164739757590979400961973025449284541971 := by
  exact advance_once 56834708374596794164739757590979400961973025449284541970 113669416749193588329479515181958426111397303855946009994 113669416749193588329479515181958426111397303855946009991 (by decide) state_445.1 state_445.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_447 : a 56834708374596794164739757590979400961973025449284541972 = 113669416749193588329479515181958426111397303855946009990 ∧ Prefix 56834708374596794164739757590979400961973025449284541972 := by
  apply advance_unit_stretch 56834708374596794164739757590979400961973025449284541971 113669416749193588329479515181958426111397303855946009991 1 (by decide) state_446.1 state_446.2 (by decide)
  · have hu : ∀ z : Fin 1, Nat.gcd (113669416749193588329479515181958426111397303855946009991-(z:ℕ)) 341008250247580764988438545545875654146740658610461103925 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_448 : a 56834708374596794164739757590979400961973025449284541973 = 113669416749193588329479515181958426111397303855946009985 ∧ Prefix 56834708374596794164739757590979400961973025449284541973 := by
  exact advance_once 56834708374596794164739757590979400961973025449284541972 113669416749193588329479515181958426111397303855946009990 113669416749193588329479515181958426111397303855946009985 (by decide) state_447.1 state_447.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_449 : a 56834708374596794164739757590979400961973025449284541974 = 113669416749193588329479515181958426111397303855946009982 ∧ Prefix 56834708374596794164739757590979400961973025449284541974 := by
  exact advance_once 56834708374596794164739757590979400961973025449284541973 113669416749193588329479515181958426111397303855946009985 113669416749193588329479515181958426111397303855946009982 (by decide) state_448.1 state_448.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_450 : a 56834708374596794164739757590979400961973025449284542596 = 113669416749193588329479515181958426111397303855946009360 ∧ Prefix 56834708374596794164739757590979400961973025449284542596 := by
  apply advance_unit_stretch 56834708374596794164739757590979400961973025449284541974 113669416749193588329479515181958426111397303855946009982 622 (by decide) state_449.1 state_449.2 (by decide)
  · have hu : ∀ z : Fin 622, Nat.gcd (113669416749193588329479515181958426111397303855946009982-(z:ℕ)) 341008250247580764988438545545875654146740658610461103913 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_451 : a 56834708374596794164739757590979400961973025449284542597 = 113669416749193588329479515181958426111397303855946008329 ∧ Prefix 56834708374596794164739757590979400961973025449284542597 := by
  exact advance_once 56834708374596794164739757590979400961973025449284542596 113669416749193588329479515181958426111397303855946009360 113669416749193588329479515181958426111397303855946008329 (by decide) state_450.1 state_450.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_452 : a 56834708374596794164739757590979400961973025449284542598 = 113669416749193588329479515181958426111397303855946008326 ∧ Prefix 56834708374596794164739757590979400961973025449284542598 := by
  exact advance_once 56834708374596794164739757590979400961973025449284542597 113669416749193588329479515181958426111397303855946008329 113669416749193588329479515181958426111397303855946008326 (by decide) state_451.1 state_451.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_453 : a 56834708374596794164739757590979400961973025449284542599 = 113669416749193588329479515181958426111397303855946008325 ∧ Prefix 56834708374596794164739757590979400961973025449284542599 := by
  apply advance_unit_stretch 56834708374596794164739757590979400961973025449284542598 113669416749193588329479515181958426111397303855946008326 1 (by decide) state_452.1 state_452.2 (by decide)
  · have hu : ∀ z : Fin 1, Nat.gcd (113669416749193588329479515181958426111397303855946008326-(z:ℕ)) 341008250247580764988438545545875654146740658610461101849 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_454 : a 56834708374596794164739757590979400961973025449284542600 = 113669416749193588329479515181958426111397303855946008312 ∧ Prefix 56834708374596794164739757590979400961973025449284542600 := by
  exact advance_once 56834708374596794164739757590979400961973025449284542599 113669416749193588329479515181958426111397303855946008325 113669416749193588329479515181958426111397303855946008312 (by decide) state_453.1 state_453.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_455 : a 56834708374596794164739757590979400961973025449284542602 = 113669416749193588329479515181958426111397303855946008310 ∧ Prefix 56834708374596794164739757590979400961973025449284542602 := by
  apply advance_unit_stretch 56834708374596794164739757590979400961973025449284542600 113669416749193588329479515181958426111397303855946008312 2 (by decide) state_454.1 state_454.2 (by decide)
  · have hu : ∀ z : Fin 2, Nat.gcd (113669416749193588329479515181958426111397303855946008312-(z:ℕ)) 341008250247580764988438545545875654146740658610461101825 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_456 : a 56834708374596794164739757590979400961973025449284542603 = 113669416749193588329479515181958426111397303855946008305 ∧ Prefix 56834708374596794164739757590979400961973025449284542603 := by
  exact advance_once 56834708374596794164739757590979400961973025449284542602 113669416749193588329479515181958426111397303855946008310 113669416749193588329479515181958426111397303855946008305 (by decide) state_455.1 state_455.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_457 : a 56834708374596794164739757590979400961973025449284542604 = 113669416749193588329479515181958426111397303855946008302 ∧ Prefix 56834708374596794164739757590979400961973025449284542604 := by
  exact advance_once 56834708374596794164739757590979400961973025449284542603 113669416749193588329479515181958426111397303855946008305 113669416749193588329479515181958426111397303855946008302 (by decide) state_456.1 state_456.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_458 : a 56834708374596794164739757590979400961973025449284542695 = 113669416749193588329479515181958426111397303855946008211 ∧ Prefix 56834708374596794164739757590979400961973025449284542695 := by
  apply advance_unit_stretch 56834708374596794164739757590979400961973025449284542604 113669416749193588329479515181958426111397303855946008302 91 (by decide) state_457.1 state_457.2 (by decide)
  · have hu : ∀ z : Fin 91, Nat.gcd (113669416749193588329479515181958426111397303855946008302-(z:ℕ)) 341008250247580764988438545545875654146740658610461101813 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_459 : a 56834708374596794164739757590979400961973025449284542696 = 113669416749193588329479515181958426111397303855946008104 ∧ Prefix 56834708374596794164739757590979400961973025449284542696 := by
  exact advance_once 56834708374596794164739757590979400961973025449284542695 113669416749193588329479515181958426111397303855946008211 113669416749193588329479515181958426111397303855946008104 (by decide) state_458.1 state_458.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_460 : a 56834708374596794164739757590979400961973025449284542697 = 113669416749193588329479515181958426111397303855946008101 ∧ Prefix 56834708374596794164739757590979400961973025449284542697 := by
  exact advance_once 56834708374596794164739757590979400961973025449284542696 113669416749193588329479515181958426111397303855946008104 113669416749193588329479515181958426111397303855946008101 (by decide) state_459.1 state_459.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_461 : a 56834708374596794164739757590979400961973025449284542707 = 113669416749193588329479515181958426111397303855946008091 ∧ Prefix 56834708374596794164739757590979400961973025449284542707 := by
  apply advance_unit_stretch 56834708374596794164739757590979400961973025449284542697 113669416749193588329479515181958426111397303855946008101 10 (by decide) state_460.1 state_460.2 (by decide)
  · have hu : ∀ z : Fin 10, Nat.gcd (113669416749193588329479515181958426111397303855946008101-(z:ℕ)) 341008250247580764988438545545875654146740658610461101597 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_462 : a 56834708374596794164739757590979400961973025449284542708 = 113669416749193588329479515181958426111397303855946008060 ∧ Prefix 56834708374596794164739757590979400961973025449284542708 := by
  exact advance_once 56834708374596794164739757590979400961973025449284542707 113669416749193588329479515181958426111397303855946008091 113669416749193588329479515181958426111397303855946008060 (by decide) state_461.1 state_461.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_463 : a 56834708374596794164739757590979400961973025449284542713 = 113669416749193588329479515181958426111397303855946008055 ∧ Prefix 56834708374596794164739757590979400961973025449284542713 := by
  apply advance_unit_stretch 56834708374596794164739757590979400961973025449284542708 113669416749193588329479515181958426111397303855946008060 5 (by decide) state_462.1 state_462.2 (by decide)
  · have hu : ∀ z : Fin 5, Nat.gcd (113669416749193588329479515181958426111397303855946008060-(z:ℕ)) 341008250247580764988438545545875654146740658610461101537 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_464 : a 56834708374596794164739757590979400961973025449284542714 = 113669416749193588329479515181958426111397303855946008048 ∧ Prefix 56834708374596794164739757590979400961973025449284542714 := by
  exact advance_once 56834708374596794164739757590979400961973025449284542713 113669416749193588329479515181958426111397303855946008055 113669416749193588329479515181958426111397303855946008048 (by decide) state_463.1 state_463.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_465 : a 56834708374596794164739757590979400961973025449284542717 = 113669416749193588329479515181958426111397303855946008045 ∧ Prefix 56834708374596794164739757590979400961973025449284542717 := by
  apply advance_unit_stretch 56834708374596794164739757590979400961973025449284542714 113669416749193588329479515181958426111397303855946008048 3 (by decide) state_464.1 state_464.2 (by decide)
  · have hu : ∀ z : Fin 3, Nat.gcd (113669416749193588329479515181958426111397303855946008048-(z:ℕ)) 341008250247580764988438545545875654146740658610461101525 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_466 : a 56834708374596794164739757590979400961973025449284542718 = 113669416749193588329479515181958426111397303855946008040 ∧ Prefix 56834708374596794164739757590979400961973025449284542718 := by
  exact advance_once 56834708374596794164739757590979400961973025449284542717 113669416749193588329479515181958426111397303855946008045 113669416749193588329479515181958426111397303855946008040 (by decide) state_465.1 state_465.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_467 : a 56834708374596794164739757590979400961973025449284542719 = 113669416749193588329479515181958426111397303855946008039 ∧ Prefix 56834708374596794164739757590979400961973025449284542719 := by
  apply advance_unit_stretch 56834708374596794164739757590979400961973025449284542718 113669416749193588329479515181958426111397303855946008040 1 (by decide) state_466.1 state_466.2 (by decide)
  · have hu : ∀ z : Fin 1, Nat.gcd (113669416749193588329479515181958426111397303855946008040-(z:ℕ)) 341008250247580764988438545545875654146740658610461101517 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_468 : a 56834708374596794164739757590979400961973025449284542720 = 113669416749193588329479515181958426111397303855946008028 ∧ Prefix 56834708374596794164739757590979400961973025449284542720 := by
  exact advance_once 56834708374596794164739757590979400961973025449284542719 113669416749193588329479515181958426111397303855946008039 113669416749193588329479515181958426111397303855946008028 (by decide) state_467.1 state_467.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_469 : a 56834708374596794164739757590979400961973025449334478827 = 113669416749193588329479515181958426111397303855896071921 ∧ Prefix 56834708374596794164739757590979400961973025449334478827 := by
  apply advance_stretch 56834708374596794164739757590979400961973025449284542720 113669416749193588329479515181958426111397303855946008028 49936107 (by decide) state_468.1 state_468.2 (by decide)
  · intro q hq hd
    change q ∣ 341008250247580764988438545545875654146740658610461101497 at hd
    have he : 341008250247580764988438545545875654146740658610461101497 = 77888749^1 * 10868518867^1 * 402828133601287406468568490375445237359^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_77888749 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_10868518867 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_402828133601287406468568490375445237359 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_470 : a 56834708374596794164739757590979400961973025449334478828 = 113669416749193588329479515181958426111397303855818183172 ∧ Prefix 56834708374596794164739757590979400961973025449334478828 := by
  exact advance_once 56834708374596794164739757590979400961973025449334478827 113669416749193588329479515181958426111397303855896071921 113669416749193588329479515181958426111397303855818183172 (by decide) state_469.1 state_469.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_471 : a 56834708374596794164739757590979400961973025449334479080 = 113669416749193588329479515181958426111397303855818182920 ∧ Prefix 56834708374596794164739757590979400961973025449334479080 := by
  apply advance_unit_stretch 56834708374596794164739757590979400961973025449334478828 113669416749193588329479515181958426111397303855818183172 252 (by decide) state_470.1 state_470.2 (by decide)
  · have hu : ∀ z : Fin 252, Nat.gcd (113669416749193588329479515181958426111397303855818183172-(z:ℕ)) 341008250247580764988438545545875654146740658610305324001 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_472 : a 56834708374596794164739757590979400961973025449334479081 = 113669416749193588329479515181958426111397303855818182663 ∧ Prefix 56834708374596794164739757590979400961973025449334479081 := by
  exact advance_once 56834708374596794164739757590979400961973025449334479080 113669416749193588329479515181958426111397303855818182920 113669416749193588329479515181958426111397303855818182663 (by decide) state_471.1 state_471.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_473 : a 56834708374596794164739757590979400961973025449334480803 = 113669416749193588329479515181958426111397303855818180941 ∧ Prefix 56834708374596794164739757590979400961973025449334480803 := by
  apply advance_unit_stretch 56834708374596794164739757590979400961973025449334479081 113669416749193588329479515181958426111397303855818182663 1722 (by decide) state_472.1 state_472.2 (by decide)
  · have hu : ∀ z : Fin 1722, Nat.gcd (113669416749193588329479515181958426111397303855818182663-(z:ℕ)) 341008250247580764988438545545875654146740658610305323489 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_474 : a 56834708374596794164739757590979400961973025449334480804 = 113669416749193588329479515181958426111397303855818176490 ∧ Prefix 56834708374596794164739757590979400961973025449334480804 := by
  exact advance_once 56834708374596794164739757590979400961973025449334480803 113669416749193588329479515181958426111397303855818180941 113669416749193588329479515181958426111397303855818176490 (by decide) state_473.1 state_473.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_475 : a 56834708374596794164739757590979400961973025449334480805 = 113669416749193588329479515181958426111397303855818176487 ∧ Prefix 56834708374596794164739757590979400961973025449334480805 := by
  exact advance_once 56834708374596794164739757590979400961973025449334480804 113669416749193588329479515181958426111397303855818176490 113669416749193588329479515181958426111397303855818176487 (by decide) state_474.1 state_474.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_476 : a 56834708374596794164739757590979400961973025449334480807 = 113669416749193588329479515181958426111397303855818176485 ∧ Prefix 56834708374596794164739757590979400961973025449334480807 := by
  apply advance_unit_stretch 56834708374596794164739757590979400961973025449334480805 113669416749193588329479515181958426111397303855818176487 2 (by decide) state_475.1 state_475.2 (by decide)
  · have hu : ∀ z : Fin 2, Nat.gcd (113669416749193588329479515181958426111397303855818176487-(z:ℕ)) 341008250247580764988438545545875654146740658610305314585 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_477 : a 56834708374596794164739757590979400961973025449334480808 = 113669416749193588329479515181958426111397303855818176480 ∧ Prefix 56834708374596794164739757590979400961973025449334480808 := by
  exact advance_once 56834708374596794164739757590979400961973025449334480807 113669416749193588329479515181958426111397303855818176485 113669416749193588329479515181958426111397303855818176480 (by decide) state_476.1 state_476.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_478 : a 56834708374596794164739757590979400961973025449334480810 = 113669416749193588329479515181958426111397303855818176478 ∧ Prefix 56834708374596794164739757590979400961973025449334480810 := by
  apply advance_unit_stretch 56834708374596794164739757590979400961973025449334480808 113669416749193588329479515181958426111397303855818176480 2 (by decide) state_477.1 state_477.2 (by decide)
  · have hu : ∀ z : Fin 2, Nat.gcd (113669416749193588329479515181958426111397303855818176480-(z:ℕ)) 341008250247580764988438545545875654146740658610305314577 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_479 : a 56834708374596794164739757590979400961973025449334480811 = 113669416749193588329479515181958426111397303855818176475 ∧ Prefix 56834708374596794164739757590979400961973025449334480811 := by
  exact advance_once 56834708374596794164739757590979400961973025449334480810 113669416749193588329479515181958426111397303855818176478 113669416749193588329479515181958426111397303855818176475 (by decide) state_478.1 state_478.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_480 : a 56834708374596794164739757590979400961973025449334480826 = 113669416749193588329479515181958426111397303855818176460 ∧ Prefix 56834708374596794164739757590979400961973025449334480826 := by
  apply advance_unit_stretch 56834708374596794164739757590979400961973025449334480811 113669416749193588329479515181958426111397303855818176475 15 (by decide) state_479.1 state_479.2 (by decide)
  · have hu : ∀ z : Fin 15, Nat.gcd (113669416749193588329479515181958426111397303855818176475-(z:ℕ)) 341008250247580764988438545545875654146740658610305314573 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_481 : a 56834708374596794164739757590979400961973025449334480827 = 113669416749193588329479515181958426111397303855818176443 ∧ Prefix 56834708374596794164739757590979400961973025449334480827 := by
  exact advance_once 56834708374596794164739757590979400961973025449334480826 113669416749193588329479515181958426111397303855818176460 113669416749193588329479515181958426111397303855818176443 (by decide) state_480.1 state_480.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_482 : a 56834708374596794164739757590979400961973025449334480828 = 113669416749193588329479515181958426111397303855818176442 ∧ Prefix 56834708374596794164739757590979400961973025449334480828 := by
  apply advance_unit_stretch 56834708374596794164739757590979400961973025449334480827 113669416749193588329479515181958426111397303855818176443 1 (by decide) state_481.1 state_481.2 (by decide)
  · have hu : ∀ z : Fin 1, Nat.gcd (113669416749193588329479515181958426111397303855818176443-(z:ℕ)) 341008250247580764988438545545875654146740658610305314541 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_483 : a 56834708374596794164739757590979400961973025449334480829 = 113669416749193588329479515181958426111397303855818176439 ∧ Prefix 56834708374596794164739757590979400961973025449334480829 := by
  exact advance_once 56834708374596794164739757590979400961973025449334480828 113669416749193588329479515181958426111397303855818176442 113669416749193588329479515181958426111397303855818176439 (by decide) state_482.1 state_482.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_484 : a 56834708374596794164739757591330835320475479461720028728 = 113669416749193588329479515181606991752894849843432628540 ∧ Prefix 56834708374596794164739757591330835320475479461720028728 := by
  apply advance_stretch 56834708374596794164739757590979400961973025449334480829 113669416749193588329479515181958426111397303855818176439 351434358502454012385547899 (by decide) state_483.1 state_483.2 (by decide)
  · intro q hq hd
    change q ∣ 341008250247580764988438545545875654146740658610305314537 at hd
    have he : 341008250247580764988438545545875654146740658610305314537 = 1054678888056109080007428917^1 * 323328981085510335274665301861^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1054678888056109080007428917 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_323328981085510335274665301861 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_485 : a 56834708374596794164739757591330835320475479461720028729 = 113669416749193588329479515180552312864838740763425199623 ∧ Prefix 56834708374596794164739757591330835320475479461720028729 := by
  exact advance_once 56834708374596794164739757591330835320475479461720028728 113669416749193588329479515181606991752894849843432628540 113669416749193588329479515180552312864838740763425199623 (by decide) state_484.1 state_484.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_486 : a 56834708374596794164739757591330835320475479461720028730 = 113669416749193588329479515180552312864838740763425199622 ∧ Prefix 56834708374596794164739757591330835320475479461720028730 := by
  apply advance_unit_stretch 56834708374596794164739757591330835320475479461720028729 113669416749193588329479515180552312864838740763425199623 1 (by decide) state_485.1 state_485.2 (by decide)
  · have hu : ∀ z : Fin 1, Nat.gcd (113669416749193588329479515180552312864838740763425199623-(z:ℕ)) 341008250247580764988438545543766296370628440450290456705 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_487 : a 56834708374596794164739757591330835320475479461720028731 = 113669416749193588329479515180552312864838740763425199619 ∧ Prefix 56834708374596794164739757591330835320475479461720028731 := by
  exact advance_once 56834708374596794164739757591330835320475479461720028730 113669416749193588329479515180552312864838740763425199622 113669416749193588329479515180552312864838740763425199619 (by decide) state_486.1 state_486.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_488 : a 56834708374596794164739757591330835320475479461720028732 = 113669416749193588329479515180552312864838740763425199608 ∧ Prefix 56834708374596794164739757591330835320475479461720028732 := by
  exact advance_once 56834708374596794164739757591330835320475479461720028731 113669416749193588329479515180552312864838740763425199619 113669416749193588329479515180552312864838740763425199608 (by decide) state_487.1 state_487.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_489 : a 56834708374596794164739757591330835320475479461720028733 = 113669416749193588329479515180552312864838740763425199607 ∧ Prefix 56834708374596794164739757591330835320475479461720028733 := by
  apply advance_unit_stretch 56834708374596794164739757591330835320475479461720028732 113669416749193588329479515180552312864838740763425199608 1 (by decide) state_488.1 state_488.2 (by decide)
  · have hu : ∀ z : Fin 1, Nat.gcd (113669416749193588329479515180552312864838740763425199608-(z:ℕ)) 341008250247580764988438545543766296370628440450290456681 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_490 : a 56834708374596794164739757591330835320475479461720028734 = 113669416749193588329479515180552312864838740763425199598 ∧ Prefix 56834708374596794164739757591330835320475479461720028734 := by
  exact advance_once 56834708374596794164739757591330835320475479461720028733 113669416749193588329479515180552312864838740763425199607 113669416749193588329479515180552312864838740763425199598 (by decide) state_489.1 state_489.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_491 : a 56834708374596794164739757591330835320475479461720028737 = 113669416749193588329479515180552312864838740763425199595 ∧ Prefix 56834708374596794164739757591330835320475479461720028737 := by
  apply advance_unit_stretch 56834708374596794164739757591330835320475479461720028734 113669416749193588329479515180552312864838740763425199598 3 (by decide) state_490.1 state_490.2 (by decide)
  · have hu : ∀ z : Fin 3, Nat.gcd (113669416749193588329479515180552312864838740763425199598-(z:ℕ)) 341008250247580764988438545543766296370628440450290456665 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_492 : a 56834708374596794164739757591330835320475479461720028738 = 113669416749193588329479515180552312864838740763425199590 ∧ Prefix 56834708374596794164739757591330835320475479461720028738 := by
  exact advance_once 56834708374596794164739757591330835320475479461720028737 113669416749193588329479515180552312864838740763425199595 113669416749193588329479515180552312864838740763425199590 (by decide) state_491.1 state_491.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_493 : a 56834708374596794164739757591330835320475479461720028739 = 113669416749193588329479515180552312864838740763425199589 ∧ Prefix 56834708374596794164739757591330835320475479461720028739 := by
  apply advance_unit_stretch 56834708374596794164739757591330835320475479461720028738 113669416749193588329479515180552312864838740763425199590 1 (by decide) state_492.1 state_492.2 (by decide)
  · have hu : ∀ z : Fin 1, Nat.gcd (113669416749193588329479515180552312864838740763425199590-(z:ℕ)) 341008250247580764988438545543766296370628440450290456657 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_494 : a 56834708374596794164739757591330835320475479461720028740 = 113669416749193588329479515180552312864838740763425199586 ∧ Prefix 56834708374596794164739757591330835320475479461720028740 := by
  exact advance_once 56834708374596794164739757591330835320475479461720028739 113669416749193588329479515180552312864838740763425199589 113669416749193588329479515180552312864838740763425199586 (by decide) state_493.1 state_493.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_495 : a 56834708374596794164739757591330835320475479461720028745 = 113669416749193588329479515180552312864838740763425199581 ∧ Prefix 56834708374596794164739757591330835320475479461720028745 := by
  apply advance_unit_stretch 56834708374596794164739757591330835320475479461720028740 113669416749193588329479515180552312864838740763425199586 5 (by decide) state_494.1 state_494.2 (by decide)
  · have hu : ∀ z : Fin 5, Nat.gcd (113669416749193588329479515180552312864838740763425199586-(z:ℕ)) 341008250247580764988438545543766296370628440450290456653 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_496 : a 56834708374596794164739757591330835320475479461720028746 = 113669416749193588329479515180552312864838740763425199574 ∧ Prefix 56834708374596794164739757591330835320475479461720028746 := by
  exact advance_once 56834708374596794164739757591330835320475479461720028745 113669416749193588329479515180552312864838740763425199581 113669416749193588329479515180552312864838740763425199574 (by decide) state_495.1 state_495.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_497 : a 56834708374596794164739757591330835320475479461720028787 = 113669416749193588329479515180552312864838740763425199533 ∧ Prefix 56834708374596794164739757591330835320475479461720028787 := by
  apply advance_unit_stretch 56834708374596794164739757591330835320475479461720028746 113669416749193588329479515180552312864838740763425199574 41 (by decide) state_496.1 state_496.2 (by decide)
  · have hu : ∀ z : Fin 41, Nat.gcd (113669416749193588329479515180552312864838740763425199574-(z:ℕ)) 341008250247580764988438545543766296370628440450290456641 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_498 : a 56834708374596794164739757591330835320475479461720028788 = 113669416749193588329479515180552312864838740763425199424 ∧ Prefix 56834708374596794164739757591330835320475479461720028788 := by
  exact advance_once 56834708374596794164739757591330835320475479461720028787 113669416749193588329479515180552312864838740763425199533 113669416749193588329479515180552312864838740763425199424 (by decide) state_497.1 state_497.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_499 : a 56834708374596794164739757591330835320475479461720028792 = 113669416749193588329479515180552312864838740763425199420 ∧ Prefix 56834708374596794164739757591330835320475479461720028792 := by
  apply advance_unit_stretch 56834708374596794164739757591330835320475479461720028788 113669416749193588329479515180552312864838740763425199424 4 (by decide) state_498.1 state_498.2 (by decide)
  · have hu : ∀ z : Fin 4, Nat.gcd (113669416749193588329479515180552312864838740763425199424-(z:ℕ)) 341008250247580764988438545543766296370628440450290456425 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_500 : a 56834708374596794164739757591330835320475479461720028793 = 113669416749193588329479515180552312864838740763425199335 ∧ Prefix 56834708374596794164739757591330835320475479461720028793 := by
  exact advance_once 56834708374596794164739757591330835320475479461720028792 113669416749193588329479515180552312864838740763425199420 113669416749193588329479515180552312864838740763425199335 (by decide) state_499.1 state_499.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_501 : a 56834708374596794164739757591330835320475479461720028842 = 113669416749193588329479515180552312864838740763425199286 ∧ Prefix 56834708374596794164739757591330835320475479461720028842 := by
  apply advance_unit_stretch 56834708374596794164739757591330835320475479461720028793 113669416749193588329479515180552312864838740763425199335 49 (by decide) state_500.1 state_500.2 (by decide)
  · have hu : ∀ z : Fin 49, Nat.gcd (113669416749193588329479515180552312864838740763425199335-(z:ℕ)) 341008250247580764988438545543766296370628440450290456257 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_502 : a 56834708374596794164739757591330835320475479461720028843 = 113669416749193588329479515180552312864838740763425199227 ∧ Prefix 56834708374596794164739757591330835320475479461720028843 := by
  exact advance_once 56834708374596794164739757591330835320475479461720028842 113669416749193588329479515180552312864838740763425199286 113669416749193588329479515180552312864838740763425199227 (by decide) state_501.1 state_501.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_503 : a 56834708374596794164739757591330835320475479461720028844 = 113669416749193588329479515180552312864838740763425199226 ∧ Prefix 56834708374596794164739757591330835320475479461720028844 := by
  apply advance_unit_stretch 56834708374596794164739757591330835320475479461720028843 113669416749193588329479515180552312864838740763425199227 1 (by decide) state_502.1 state_502.2 (by decide)
  · have hu : ∀ z : Fin 1, Nat.gcd (113669416749193588329479515180552312864838740763425199227-(z:ℕ)) 341008250247580764988438545543766296370628440450290456141 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_504 : a 56834708374596794164739757591330835320475479461720028845 = 113669416749193588329479515180552312864838740763425199223 ∧ Prefix 56834708374596794164739757591330835320475479461720028845 := by
  exact advance_once 56834708374596794164739757591330835320475479461720028844 113669416749193588329479515180552312864838740763425199226 113669416749193588329479515180552312864838740763425199223 (by decide) state_503.1 state_503.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_505 : a 56834708374596794164739757591330835320475479461720030296 = 113669416749193588329479515180552312864838740763425197772 ∧ Prefix 56834708374596794164739757591330835320475479461720030296 := by
  apply advance_unit_stretch 56834708374596794164739757591330835320475479461720028845 113669416749193588329479515180552312864838740763425199223 1451 (by decide) state_504.1 state_504.2 (by decide)
  · have hu : ∀ z : Fin 1451, Nat.gcd (113669416749193588329479515180552312864838740763425199223-(z:ℕ)) 341008250247580764988438545543766296370628440450290456137 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_506 : a 56834708374596794164739757591330835320475479461720030297 = 113669416749193588329479515180552312864838740763425194273 ∧ Prefix 56834708374596794164739757591330835320475479461720030297 := by
  exact advance_once 56834708374596794164739757591330835320475479461720030296 113669416749193588329479515180552312864838740763425197772 113669416749193588329479515180552312864838740763425194273 (by decide) state_505.1 state_505.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_507 : a 56834708374596794164739757591330835320475479461720030301 = 113669416749193588329479515180552312864838740763425194269 ∧ Prefix 56834708374596794164739757591330835320475479461720030301 := by
  apply advance_unit_stretch 56834708374596794164739757591330835320475479461720030297 113669416749193588329479515180552312864838740763425194273 4 (by decide) state_506.1 state_506.2 (by decide)
  · have hu : ∀ z : Fin 4, Nat.gcd (113669416749193588329479515180552312864838740763425194273-(z:ℕ)) 341008250247580764988438545543766296370628440450290449141 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_508 : a 56834708374596794164739757591330835320475479461720030302 = 113669416749193588329479515180552312864838740763425194250 ∧ Prefix 56834708374596794164739757591330835320475479461720030302 := by
  exact advance_once 56834708374596794164739757591330835320475479461720030301 113669416749193588329479515180552312864838740763425194269 113669416749193588329479515180552312864838740763425194250 (by decide) state_507.1 state_507.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_509 : a 56834708374596794164739757591330835320475479461720030303 = 113669416749193588329479515180552312864838740763425194245 ∧ Prefix 56834708374596794164739757591330835320475479461720030303 := by
  exact advance_once 56834708374596794164739757591330835320475479461720030302 113669416749193588329479515180552312864838740763425194250 113669416749193588329479515180552312864838740763425194245 (by decide) state_508.1 state_508.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_510 : a 56834708374596794164739757591330835320475479461720030305 = 113669416749193588329479515180552312864838740763425194243 ∧ Prefix 56834708374596794164739757591330835320475479461720030305 := by
  apply advance_unit_stretch 56834708374596794164739757591330835320475479461720030303 113669416749193588329479515180552312864838740763425194245 2 (by decide) state_509.1 state_509.2 (by decide)
  · have hu : ∀ z : Fin 2, Nat.gcd (113669416749193588329479515180552312864838740763425194245-(z:ℕ)) 341008250247580764988438545543766296370628440450290449097 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_511 : a 56834708374596794164739757591330835320475479461720030306 = 113669416749193588329479515180552312864838740763425194240 ∧ Prefix 56834708374596794164739757591330835320475479461720030306 := by
  exact advance_once 56834708374596794164739757591330835320475479461720030305 113669416749193588329479515180552312864838740763425194243 113669416749193588329479515180552312864838740763425194240 (by decide) state_510.1 state_510.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_512 : a 56834708374596794164739757591330835320475479461720030307 = 113669416749193588329479515180552312864838740763425194233 ∧ Prefix 56834708374596794164739757591330835320475479461720030307 := by
  exact advance_once 56834708374596794164739757591330835320475479461720030306 113669416749193588329479515180552312864838740763425194240 113669416749193588329479515180552312864838740763425194233 (by decide) state_511.1 state_511.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_513 : a 56834708374596794164739757591330835320475479461720030319 = 113669416749193588329479515180552312864838740763425194221 ∧ Prefix 56834708374596794164739757591330835320475479461720030319 := by
  apply advance_unit_stretch 56834708374596794164739757591330835320475479461720030307 113669416749193588329479515180552312864838740763425194233 12 (by decide) state_512.1 state_512.2 (by decide)
  · have hu : ∀ z : Fin 12, Nat.gcd (113669416749193588329479515180552312864838740763425194233-(z:ℕ)) 341008250247580764988438545543766296370628440450290449081 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_514 : a 56834708374596794164739757591330835320475479461720030320 = 113669416749193588329479515180552312864838740763425194190 ∧ Prefix 56834708374596794164739757591330835320475479461720030320 := by
  exact advance_once 56834708374596794164739757591330835320475479461720030319 113669416749193588329479515180552312864838740763425194221 113669416749193588329479515180552312864838740763425194190 (by decide) state_513.1 state_513.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_515 : a 56834708374596794164739757591330835320475479461720030321 = 113669416749193588329479515180552312864838740763425194167 ∧ Prefix 56834708374596794164739757591330835320475479461720030321 := by
  exact advance_once 56834708374596794164739757591330835320475479461720030320 113669416749193588329479515180552312864838740763425194190 113669416749193588329479515180552312864838740763425194167 (by decide) state_514.1 state_514.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_516 : a 56834708374596794164739757591330835320475479461720030323 = 113669416749193588329479515180552312864838740763425194165 ∧ Prefix 56834708374596794164739757591330835320475479461720030323 := by
  apply advance_unit_stretch 56834708374596794164739757591330835320475479461720030321 113669416749193588329479515180552312864838740763425194167 2 (by decide) state_515.1 state_515.2 (by decide)
  · have hu : ∀ z : Fin 2, Nat.gcd (113669416749193588329479515180552312864838740763425194167-(z:ℕ)) 341008250247580764988438545543766296370628440450290448977 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_517 : a 56834708374596794164739757591330835320475479461720030324 = 113669416749193588329479515180552312864838740763425194162 ∧ Prefix 56834708374596794164739757591330835320475479461720030324 := by
  exact advance_once 56834708374596794164739757591330835320475479461720030323 113669416749193588329479515180552312864838740763425194165 113669416749193588329479515180552312864838740763425194162 (by decide) state_516.1 state_516.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_518 : a 56834708374596794164739757591330835320475479461720030415 = 113669416749193588329479515180552312864838740763425194071 ∧ Prefix 56834708374596794164739757591330835320475479461720030415 := by
  apply advance_unit_stretch 56834708374596794164739757591330835320475479461720030324 113669416749193588329479515180552312864838740763425194162 91 (by decide) state_517.1 state_517.2 (by decide)
  · have hu : ∀ z : Fin 91, Nat.gcd (113669416749193588329479515180552312864838740763425194162-(z:ℕ)) 341008250247580764988438545543766296370628440450290448973 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_519 : a 56834708374596794164739757591330835320475479461720030416 = 113669416749193588329479515180552312864838740763425193898 ∧ Prefix 56834708374596794164739757591330835320475479461720030416 := by
  exact advance_once 56834708374596794164739757591330835320475479461720030415 113669416749193588329479515180552312864838740763425194071 113669416749193588329479515180552312864838740763425193898 (by decide) state_518.1 state_518.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_520 : a 56834708374596794164739757591330835320475479461720030417 = 113669416749193588329479515180552312864838740763425193895 ∧ Prefix 56834708374596794164739757591330835320475479461720030417 := by
  exact advance_once 56834708374596794164739757591330835320475479461720030416 113669416749193588329479515180552312864838740763425193898 113669416749193588329479515180552312864838740763425193895 (by decide) state_519.1 state_519.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_521 : a 56834708374596794164739757591330835320475479461720030418 = 113669416749193588329479515180552312864838740763425193890 ∧ Prefix 56834708374596794164739757591330835320475479461720030418 := by
  exact advance_once 56834708374596794164739757591330835320475479461720030417 113669416749193588329479515180552312864838740763425193895 113669416749193588329479515180552312864838740763425193890 (by decide) state_520.1 state_520.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_522 : a 56834708374596794164739757591330835320475479461720030419 = 113669416749193588329479515180552312864838740763425193883 ∧ Prefix 56834708374596794164739757591330835320475479461720030419 := by
  exact advance_once 56834708374596794164739757591330835320475479461720030418 113669416749193588329479515180552312864838740763425193890 113669416749193588329479515180552312864838740763425193883 (by decide) state_521.1 state_521.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_523 : a 56834708374596794164739757591330835320475479461720030420 = 113669416749193588329479515180552312864838740763425193880 ∧ Prefix 56834708374596794164739757591330835320475479461720030420 := by
  exact advance_once 56834708374596794164739757591330835320475479461720030419 113669416749193588329479515180552312864838740763425193883 113669416749193588329479515180552312864838740763425193880 (by decide) state_522.1 state_522.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_524 : a 170504125123790382494219272771883148185314220225145224300 = 0 ∧ Prefix 170504125123790382494219272771883148185314220225145224300 := by
  apply advance_stretch 56834708374596794164739757591330835320475479461720030420 113669416749193588329479515180552312864838740763425193880 113669416749193588329479515180552312864838740763425193880 (by decide) state_523.1 state_523.2 (by decide)
  · intro q hq hd
    change q ∣ 341008250247580764988438545543766296370628440450290448601 at hd
    have heq := (Nat.prime_dvd_prime_iff_eq hq prime_341008250247580764988438545543766296370628440450290448601).mp hd
    subst q
    decide
  · intro _
    exact prime_341008250247580764988438545543766296370628440450290448601

theorem state_525 : a 170504125123790382494219272771883148185314220225145224301 = 341008250247580764988438545543766296370628440450290448601 ∧ Prefix 170504125123790382494219272771883148185314220225145224301 := by
  exact advance_once 170504125123790382494219272771883148185314220225145224300 0 341008250247580764988438545543766296370628440450290448601 (by decide) state_524.1 state_524.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_526 : a 170504125123790382494219272771883148185314220225145224302 = 341008250247580764988438545543766296370628440450290448600 ∧ Prefix 170504125123790382494219272771883148185314220225145224302 := by
  apply advance_unit_stretch 170504125123790382494219272771883148185314220225145224301 341008250247580764988438545543766296370628440450290448601 1 (by decide) state_525.1 state_525.2 (by decide)
  · have hu : ∀ z : Fin 1, Nat.gcd (341008250247580764988438545543766296370628440450290448601-(z:ℕ)) 1023024750742742294965315636631298889111885321350871345805 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_527 : a 170504125123790382494219272771883148185314220225145224303 = 341008250247580764988438545543766296370628440450290448595 ∧ Prefix 170504125123790382494219272771883148185314220225145224303 := by
  exact advance_once 170504125123790382494219272771883148185314220225145224302 341008250247580764988438545543766296370628440450290448600 341008250247580764988438545543766296370628440450290448595 (by decide) state_526.1 state_526.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_528 : a 170504125123790382494219272771883148185314220225145224305 = 341008250247580764988438545543766296370628440450290448593 ∧ Prefix 170504125123790382494219272771883148185314220225145224305 := by
  apply advance_unit_stretch 170504125123790382494219272771883148185314220225145224303 341008250247580764988438545543766296370628440450290448595 2 (by decide) state_527.1 state_527.2 (by decide)
  · have hu : ∀ z : Fin 2, Nat.gcd (341008250247580764988438545543766296370628440450290448595-(z:ℕ)) 1023024750742742294965315636631298889111885321350871345797 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_529 : a 170504125123790382494219272771883148185314220225145224306 = 341008250247580764988438545543766296370628440450290448590 ∧ Prefix 170504125123790382494219272771883148185314220225145224306 := by
  exact advance_once 170504125123790382494219272771883148185314220225145224305 341008250247580764988438545543766296370628440450290448593 341008250247580764988438545543766296370628440450290448590 (by decide) state_528.1 state_528.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_530 : a 170504125123790382494219272771883148185314220225145224313 = 341008250247580764988438545543766296370628440450290448583 ∧ Prefix 170504125123790382494219272771883148185314220225145224313 := by
  apply advance_unit_stretch 170504125123790382494219272771883148185314220225145224306 341008250247580764988438545543766296370628440450290448590 7 (by decide) state_529.1 state_529.2 (by decide)
  · have hu : ∀ z : Fin 7, Nat.gcd (341008250247580764988438545543766296370628440450290448590-(z:ℕ)) 1023024750742742294965315636631298889111885321350871345793 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_531 : a 170504125123790382494219272771883148185314220225145224314 = 341008250247580764988438545543766296370628440450290448572 ∧ Prefix 170504125123790382494219272771883148185314220225145224314 := by
  exact advance_once 170504125123790382494219272771883148185314220225145224313 341008250247580764988438545543766296370628440450290448583 341008250247580764988438545543766296370628440450290448572 (by decide) state_530.1 state_530.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_532 : a 170504125123790382494219272771883148185314220225145224315 = 341008250247580764988438545543766296370628440450290448569 ∧ Prefix 170504125123790382494219272771883148185314220225145224315 := by
  exact advance_once 170504125123790382494219272771883148185314220225145224314 341008250247580764988438545543766296370628440450290448572 341008250247580764988438545543766296370628440450290448569 (by decide) state_531.1 state_531.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_533 : a 170504125123790382494219272771883148185314220225145224349 = 341008250247580764988438545543766296370628440450290448535 ∧ Prefix 170504125123790382494219272771883148185314220225145224349 := by
  apply advance_unit_stretch 170504125123790382494219272771883148185314220225145224315 341008250247580764988438545543766296370628440450290448569 34 (by decide) state_532.1 state_532.2 (by decide)
  · have hu : ∀ z : Fin 34, Nat.gcd (341008250247580764988438545543766296370628440450290448569-(z:ℕ)) 1023024750742742294965315636631298889111885321350871345769 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_534 : a 170504125123790382494219272771883148185314220225145224350 = 341008250247580764988438545543766296370628440450290448494 ∧ Prefix 170504125123790382494219272771883148185314220225145224350 := by
  exact advance_once 170504125123790382494219272771883148185314220225145224349 341008250247580764988438545543766296370628440450290448535 341008250247580764988438545543766296370628440450290448494 (by decide) state_533.1 state_533.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_535 : a 170504125123790382494219272771883148185314220225145224351 = 341008250247580764988438545543766296370628440450290448491 ∧ Prefix 170504125123790382494219272771883148185314220225145224351 := by
  exact advance_once 170504125123790382494219272771883148185314220225145224350 341008250247580764988438545543766296370628440450290448494 341008250247580764988438545543766296370628440450290448491 (by decide) state_534.1 state_534.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_536 : a 170504125123790382494219272771883148185314220225145224352 = 341008250247580764988438545543766296370628440450290448490 ∧ Prefix 170504125123790382494219272771883148185314220225145224352 := by
  apply advance_unit_stretch 170504125123790382494219272771883148185314220225145224351 341008250247580764988438545543766296370628440450290448491 1 (by decide) state_535.1 state_535.2 (by decide)
  · have hu : ∀ z : Fin 1, Nat.gcd (341008250247580764988438545543766296370628440450290448491-(z:ℕ)) 1023024750742742294965315636631298889111885321350871345685 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_537 : a 170504125123790382494219272771883148185314220225145224353 = 341008250247580764988438545543766296370628440450290448485 ∧ Prefix 170504125123790382494219272771883148185314220225145224353 := by
  exact advance_once 170504125123790382494219272771883148185314220225145224352 341008250247580764988438545543766296370628440450290448490 341008250247580764988438545543766296370628440450290448485 (by decide) state_536.1 state_536.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_538 : a 170504125123790382494219272771883148185314220225145224354 = 341008250247580764988438545543766296370628440450290448482 ∧ Prefix 170504125123790382494219272771883148185314220225145224354 := by
  exact advance_once 170504125123790382494219272771883148185314220225145224353 341008250247580764988438545543766296370628440450290448485 341008250247580764988438545543766296370628440450290448482 (by decide) state_537.1 state_537.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_539 : a 170504125123790382494219272771883148185314220225279511048 = 341008250247580764988438545543766296370628440450156161788 ∧ Prefix 170504125123790382494219272771883148185314220225279511048 := by
  apply advance_stretch 170504125123790382494219272771883148185314220225145224354 341008250247580764988438545543766296370628440450290448482 134286694 (by decide) state_538.1 state_538.2 (by decide)
  · intro q hq hd
    change q ∣ 1023024750742742294965315636631298889111885321350871345673 at hd
    have he : 1023024750742742294965315636631298889111885321350871345673 = 386658277^1 * 402860309^1 * 6567564522648612015406480320778311562561^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_386658277 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_402860309 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_6567564522648612015406480320778311562561 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_540 : a 170504125123790382494219272771883148185314220225279511049 = 341008250247580764988438545543766296370628440449753301479 ∧ Prefix 170504125123790382494219272771883148185314220225279511049 := by
  exact advance_once 170504125123790382494219272771883148185314220225279511048 341008250247580764988438545543766296370628440450156161788 341008250247580764988438545543766296370628440449753301479 (by decide) state_539.1 state_539.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_541 : a 170504125123790382494219272771883148185314220225279511050 = 341008250247580764988438545543766296370628440449753301476 ∧ Prefix 170504125123790382494219272771883148185314220225279511050 := by
  exact advance_once 170504125123790382494219272771883148185314220225279511049 341008250247580764988438545543766296370628440449753301479 341008250247580764988438545543766296370628440449753301476 (by decide) state_540.1 state_540.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_542 : a 170504125123790382494219272771883148185314220225279511059 = 341008250247580764988438545543766296370628440449753301467 ∧ Prefix 170504125123790382494219272771883148185314220225279511059 := by
  apply advance_unit_stretch 170504125123790382494219272771883148185314220225279511050 341008250247580764988438545543766296370628440449753301476 9 (by decide) state_541.1 state_541.2 (by decide)
  · have hu : ∀ z : Fin 9, Nat.gcd (341008250247580764988438545543766296370628440449753301476-(z:ℕ)) 1023024750742742294965315636631298889111885321350065625053 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_543 : a 170504125123790382494219272771883148185314220225279511060 = 341008250247580764988438545543766296370628440449753301456 ∧ Prefix 170504125123790382494219272771883148185314220225279511060 := by
  exact advance_once 170504125123790382494219272771883148185314220225279511059 341008250247580764988438545543766296370628440449753301467 341008250247580764988438545543766296370628440449753301456 (by decide) state_542.1 state_542.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_544 : a 170504125123790382494219272771883148185314220225279511061 = 341008250247580764988438545543766296370628440449753301455 ∧ Prefix 170504125123790382494219272771883148185314220225279511061 := by
  apply advance_unit_stretch 170504125123790382494219272771883148185314220225279511060 341008250247580764988438545543766296370628440449753301456 1 (by decide) state_543.1 state_543.2 (by decide)
  · have hu : ∀ z : Fin 1, Nat.gcd (341008250247580764988438545543766296370628440449753301456-(z:ℕ)) 1023024750742742294965315636631298889111885321350065625033 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_545 : a 170504125123790382494219272771883148185314220225279511062 = 341008250247580764988438545543766296370628440449753301452 ∧ Prefix 170504125123790382494219272771883148185314220225279511062 := by
  exact advance_once 170504125123790382494219272771883148185314220225279511061 341008250247580764988438545543766296370628440449753301455 341008250247580764988438545543766296370628440449753301452 (by decide) state_544.1 state_544.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_546 : a 170504125123790382494219272771883148185314220225279511694 = 341008250247580764988438545543766296370628440449753300820 ∧ Prefix 170504125123790382494219272771883148185314220225279511694 := by
  apply advance_unit_stretch 170504125123790382494219272771883148185314220225279511062 341008250247580764988438545543766296370628440449753301452 632 (by decide) state_545.1 state_545.2 (by decide)
  · have hu : ∀ z : Fin 632, Nat.gcd (341008250247580764988438545543766296370628440449753301452-(z:ℕ)) 1023024750742742294965315636631298889111885321350065625029 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_547 : a 170504125123790382494219272771883148185314220225279511695 = 341008250247580764988438545543766296370628440449753297963 ∧ Prefix 170504125123790382494219272771883148185314220225279511695 := by
  exact advance_once 170504125123790382494219272771883148185314220225279511694 341008250247580764988438545543766296370628440449753300820 341008250247580764988438545543766296370628440449753297963 (by decide) state_546.1 state_546.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_548 : a 170504125123790382494219272771883148185314220225292736912 = 341008250247580764988438545543766296370628440449740072746 ∧ Prefix 170504125123790382494219272771883148185314220225292736912 := by
  apply advance_stretch 170504125123790382494219272771883148185314220225279511695 341008250247580764988438545543766296370628440449753297963 13225217 (by decide) state_547.1 state_547.2 (by decide)
  · intro q hq hd
    change q ∣ 1023024750742742294965315636631298889111885321350065619317 at hd
    have he : 1023024750742742294965315636631298889111885321350065619317 = 17987257^1 * 21054506077260013^1 * 2701320681038085788043886836570737^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_17987257 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_21054506077260013 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2701320681038085788043886836570737 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_549 : a 170504125123790382494219272771883148185314220225292736913 = 341008250247580764988438545543766296370628440449722085489 ∧ Prefix 170504125123790382494219272771883148185314220225292736913 := by
  exact advance_once 170504125123790382494219272771883148185314220225292736912 341008250247580764988438545543766296370628440449740072746 341008250247580764988438545543766296370628440449722085489 (by decide) state_548.1 state_548.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_550 : a 170504125123790382494219272771883148185314220225292736917 = 341008250247580764988438545543766296370628440449722085485 ∧ Prefix 170504125123790382494219272771883148185314220225292736917 := by
  apply advance_unit_stretch 170504125123790382494219272771883148185314220225292736913 341008250247580764988438545543766296370628440449722085489 4 (by decide) state_549.1 state_549.2 (by decide)
  · have hu : ∀ z : Fin 4, Nat.gcd (341008250247580764988438545543766296370628440449722085489-(z:ℕ)) 1023024750742742294965315636631298889111885321350029644805 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_551 : a 170504125123790382494219272771883148185314220225292736918 = 341008250247580764988438545543766296370628440449722085480 ∧ Prefix 170504125123790382494219272771883148185314220225292736918 := by
  exact advance_once 170504125123790382494219272771883148185314220225292736917 341008250247580764988438545543766296370628440449722085485 341008250247580764988438545543766296370628440449722085480 (by decide) state_550.1 state_550.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_552 : a 170504125123790382494219272771883148185314220225292736919 = 341008250247580764988438545543766296370628440449722085477 ∧ Prefix 170504125123790382494219272771883148185314220225292736919 := by
  exact advance_once 170504125123790382494219272771883148185314220225292736918 341008250247580764988438545543766296370628440449722085480 341008250247580764988438545543766296370628440449722085477 (by decide) state_551.1 state_551.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_553 : a 170504125123790382494219272771883148185314220225292744213 = 341008250247580764988438545543766296370628440449722078183 ∧ Prefix 170504125123790382494219272771883148185314220225292744213 := by
  apply advance_unit_stretch 170504125123790382494219272771883148185314220225292736919 341008250247580764988438545543766296370628440449722085477 7294 (by decide) state_552.1 state_552.2 (by decide)
  · have hu : ∀ z : Fin 7294, Nat.gcd (341008250247580764988438545543766296370628440449722085477-(z:ℕ)) 1023024750742742294965315636631298889111885321350029644793 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_554 : a 170504125123790382494219272771883148185314220225292744214 = 341008250247580764988438545543766296370628440449721942512 ∧ Prefix 170504125123790382494219272771883148185314220225292744214 := by
  exact advance_once 170504125123790382494219272771883148185314220225292744213 341008250247580764988438545543766296370628440449722078183 341008250247580764988438545543766296370628440449721942512 (by decide) state_553.1 state_553.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_555 : a 170504125123790382494219272771883148185314220225292744215 = 341008250247580764988438545543766296370628440449721942509 ∧ Prefix 170504125123790382494219272771883148185314220225292744215 := by
  exact advance_once 170504125123790382494219272771883148185314220225292744214 341008250247580764988438545543766296370628440449721942512 341008250247580764988438545543766296370628440449721942509 (by decide) state_554.1 state_554.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_556 : a 170504125123790382494219272771883148185314220225292744471 = 341008250247580764988438545543766296370628440449721942253 ∧ Prefix 170504125123790382494219272771883148185314220225292744471 := by
  apply advance_unit_stretch 170504125123790382494219272771883148185314220225292744215 341008250247580764988438545543766296370628440449721942509 256 (by decide) state_555.1 state_555.2 (by decide)
  · have hu : ∀ z : Fin 256, Nat.gcd (341008250247580764988438545543766296370628440449721942509-(z:ℕ)) 1023024750742742294965315636631298889111885321350029373449 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_557 : a 170504125123790382494219272771883148185314220225292744472 = 341008250247580764988438545543766296370628440449721941036 ∧ Prefix 170504125123790382494219272771883148185314220225292744472 := by
  exact advance_once 170504125123790382494219272771883148185314220225292744471 341008250247580764988438545543766296370628440449721942253 341008250247580764988438545543766296370628440449721941036 (by decide) state_556.1 state_556.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_558 : a 170504125123790382494219272771883148185314220225292744473 = 341008250247580764988438545543766296370628440449721941033 ∧ Prefix 170504125123790382494219272771883148185314220225292744473 := by
  exact advance_once 170504125123790382494219272771883148185314220225292744472 341008250247580764988438545543766296370628440449721941036 341008250247580764988438545543766296370628440449721941033 (by decide) state_557.1 state_557.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_559 : a 170504125123790382494219272771883148185314220225292744818 = 341008250247580764988438545543766296370628440449721940688 ∧ Prefix 170504125123790382494219272771883148185314220225292744818 := by
  apply advance_unit_stretch 170504125123790382494219272771883148185314220225292744473 341008250247580764988438545543766296370628440449721941033 345 (by decide) state_558.1 state_558.2 (by decide)
  · have hu : ∀ z : Fin 345, Nat.gcd (341008250247580764988438545543766296370628440449721941033-(z:ℕ)) 1023024750742742294965315636631298889111885321350029371013 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_560 : a 170504125123790382494219272771883148185314220225292744819 = 341008250247580764988438545543766296370628440449721940089 ∧ Prefix 170504125123790382494219272771883148185314220225292744819 := by
  exact advance_once 170504125123790382494219272771883148185314220225292744818 341008250247580764988438545543766296370628440449721940688 341008250247580764988438545543766296370628440449721940089 (by decide) state_559.1 state_559.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_561 : a 170504125123790382494219272771883148185314220225292744820 = 341008250247580764988438545543766296370628440449721940088 ∧ Prefix 170504125123790382494219272771883148185314220225292744820 := by
  apply advance_unit_stretch 170504125123790382494219272771883148185314220225292744819 341008250247580764988438545543766296370628440449721940089 1 (by decide) state_560.1 state_560.2 (by decide)
  · have hu : ∀ z : Fin 1, Nat.gcd (341008250247580764988438545543766296370628440449721940089-(z:ℕ)) 1023024750742742294965315636631298889111885321350029369817 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_562 : a 170504125123790382494219272771883148185314220225292744821 = 341008250247580764988438545543766296370628440449721940085 ∧ Prefix 170504125123790382494219272771883148185314220225292744821 := by
  exact advance_once 170504125123790382494219272771883148185314220225292744820 341008250247580764988438545543766296370628440449721940088 341008250247580764988438545543766296370628440449721940085 (by decide) state_561.1 state_561.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_563 : a 170504125123790382494219272771883148185314220225292744859 = 341008250247580764988438545543766296370628440449721940047 ∧ Prefix 170504125123790382494219272771883148185314220225292744859 := by
  apply advance_unit_stretch 170504125123790382494219272771883148185314220225292744821 341008250247580764988438545543766296370628440449721940085 38 (by decide) state_562.1 state_562.2 (by decide)
  · have hu : ∀ z : Fin 38, Nat.gcd (341008250247580764988438545543766296370628440449721940085-(z:ℕ)) 1023024750742742294965315636631298889111885321350029369813 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_564 : a 170504125123790382494219272771883148185314220225292744860 = 341008250247580764988438545543766296370628440449721939986 ∧ Prefix 170504125123790382494219272771883148185314220225292744860 := by
  exact advance_once 170504125123790382494219272771883148185314220225292744859 341008250247580764988438545543766296370628440449721940047 341008250247580764988438545543766296370628440449721939986 (by decide) state_563.1 state_563.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_565 : a 170504125123790382494219272771883148185314220225292744876 = 341008250247580764988438545543766296370628440449721939970 ∧ Prefix 170504125123790382494219272771883148185314220225292744876 := by
  apply advance_unit_stretch 170504125123790382494219272771883148185314220225292744860 341008250247580764988438545543766296370628440449721939986 16 (by decide) state_564.1 state_564.2 (by decide)
  · have hu : ∀ z : Fin 16, Nat.gcd (341008250247580764988438545543766296370628440449721939986-(z:ℕ)) 1023024750742742294965315636631298889111885321350029369693 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_566 : a 170504125123790382494219272771883148185314220225292744877 = 341008250247580764988438545543766296370628440449721939899 ∧ Prefix 170504125123790382494219272771883148185314220225292744877 := by
  exact advance_once 170504125123790382494219272771883148185314220225292744876 341008250247580764988438545543766296370628440449721939970 341008250247580764988438545543766296370628440449721939899 (by decide) state_565.1 state_565.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_567 : a 170504125123790382494219272771883148185314220225292744878 = 341008250247580764988438545543766296370628440449721939896 ∧ Prefix 170504125123790382494219272771883148185314220225292744878 := by
  exact advance_once 170504125123790382494219272771883148185314220225292744877 341008250247580764988438545543766296370628440449721939899 341008250247580764988438545543766296370628440449721939896 (by decide) state_566.1 state_566.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_568 : a 170504125123790382494219272771883148185314220225292744900 = 341008250247580764988438545543766296370628440449721939874 ∧ Prefix 170504125123790382494219272771883148185314220225292744900 := by
  apply advance_unit_stretch 170504125123790382494219272771883148185314220225292744878 341008250247580764988438545543766296370628440449721939896 22 (by decide) state_567.1 state_567.2 (by decide)
  · have hu : ∀ z : Fin 22, Nat.gcd (341008250247580764988438545543766296370628440449721939896-(z:ℕ)) 1023024750742742294965315636631298889111885321350029369549 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_569 : a 170504125123790382494219272771883148185314220225292744901 = 341008250247580764988438545543766296370628440449721939851 ∧ Prefix 170504125123790382494219272771883148185314220225292744901 := by
  exact advance_once 170504125123790382494219272771883148185314220225292744900 341008250247580764988438545543766296370628440449721939874 341008250247580764988438545543766296370628440449721939851 (by decide) state_568.1 state_568.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_570 : a 170504125123790382494219272771883148185314220225292744902 = 341008250247580764988438545543766296370628440449721939848 ∧ Prefix 170504125123790382494219272771883148185314220225292744902 := by
  exact advance_once 170504125123790382494219272771883148185314220225292744901 341008250247580764988438545543766296370628440449721939851 341008250247580764988438545543766296370628440449721939848 (by decide) state_569.1 state_569.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_571 : a 170504125123790382494219272771883148185314220225292744962 = 341008250247580764988438545543766296370628440449721939788 ∧ Prefix 170504125123790382494219272771883148185314220225292744962 := by
  apply advance_unit_stretch 170504125123790382494219272771883148185314220225292744902 341008250247580764988438545543766296370628440449721939848 60 (by decide) state_570.1 state_570.2 (by decide)
  · have hu : ∀ z : Fin 60, Nat.gcd (341008250247580764988438545543766296370628440449721939848-(z:ℕ)) 1023024750742742294965315636631298889111885321350029369501 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_572 : a 170504125123790382494219272771883148185314220225292744963 = 341008250247580764988438545543766296370628440449721939217 ∧ Prefix 170504125123790382494219272771883148185314220225292744963 := by
  exact advance_once 170504125123790382494219272771883148185314220225292744962 341008250247580764988438545543766296370628440449721939788 341008250247580764988438545543766296370628440449721939217 (by decide) state_571.1 state_571.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_573 : a 170504125123790382494219272771883148185314220225467308116 = 341008250247580764988438545543766296370628440449547376064 ∧ Prefix 170504125123790382494219272771883148185314220225467308116 := by
  apply advance_stretch 170504125123790382494219272771883148185314220225292744963 341008250247580764988438545543766296370628440449721939217 174563153 (by decide) state_572.1 state_572.2 (by decide)
  · intro q hq hd
    change q ∣ 1023024750742742294965315636631298889111885321350029368361 at hd
    have he : 1023024750742742294965315636631298889111885321350029368361 = 198177167^1 * 96876305011^1 * 53286225629586056067794475353258825053^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_198177167 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_96876305011 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_53286225629586056067794475353258825053 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_574 : a 170504125123790382494219272771883148185314220225467308117 = 341008250247580764988438545543766296370628440449349198897 ∧ Prefix 170504125123790382494219272771883148185314220225467308117 := by
  exact advance_once 170504125123790382494219272771883148185314220225467308116 341008250247580764988438545543766296370628440449547376064 341008250247580764988438545543766296370628440449349198897 (by decide) state_573.1 state_573.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_575 : a 170504125123790382494219272771883148185314220225467308118 = 341008250247580764988438545543766296370628440449349198896 ∧ Prefix 170504125123790382494219272771883148185314220225467308118 := by
  apply advance_unit_stretch 170504125123790382494219272771883148185314220225467308117 341008250247580764988438545543766296370628440449349198897 1 (by decide) state_574.1 state_574.2 (by decide)
  · have hu : ∀ z : Fin 1, Nat.gcd (341008250247580764988438545543766296370628440449349198897-(z:ℕ)) 1023024750742742294965315636631298889111885321349633014029 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_576 : a 170504125123790382494219272771883148185314220225467308119 = 341008250247580764988438545543766296370628440449349198893 ∧ Prefix 170504125123790382494219272771883148185314220225467308119 := by
  exact advance_once 170504125123790382494219272771883148185314220225467308118 341008250247580764988438545543766296370628440449349198896 341008250247580764988438545543766296370628440449349198893 (by decide) state_575.1 state_575.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_577 : a 170504125123790382494219272771883148185314220225467308122 = 341008250247580764988438545543766296370628440449349198890 ∧ Prefix 170504125123790382494219272771883148185314220225467308122 := by
  apply advance_unit_stretch 170504125123790382494219272771883148185314220225467308119 341008250247580764988438545543766296370628440449349198893 3 (by decide) state_576.1 state_576.2 (by decide)
  · have hu : ∀ z : Fin 3, Nat.gcd (341008250247580764988438545543766296370628440449349198893-(z:ℕ)) 1023024750742742294965315636631298889111885321349633014025 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_578 : a 170504125123790382494219272771883148185314220225467308123 = 341008250247580764988438545543766296370628440449349198885 ∧ Prefix 170504125123790382494219272771883148185314220225467308123 := by
  exact advance_once 170504125123790382494219272771883148185314220225467308122 341008250247580764988438545543766296370628440449349198890 341008250247580764988438545543766296370628440449349198885 (by decide) state_577.1 state_577.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_579 : a 170504125123790382494219272771883148185314220225467308124 = 341008250247580764988438545543766296370628440449349198884 ∧ Prefix 170504125123790382494219272771883148185314220225467308124 := by
  apply advance_unit_stretch 170504125123790382494219272771883148185314220225467308123 341008250247580764988438545543766296370628440449349198885 1 (by decide) state_578.1 state_578.2 (by decide)
  · have hu : ∀ z : Fin 1, Nat.gcd (341008250247580764988438545543766296370628440449349198885-(z:ℕ)) 1023024750742742294965315636631298889111885321349633014017 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_580 : a 170504125123790382494219272771883148185314220225467308125 = 341008250247580764988438545543766296370628440449349198881 ∧ Prefix 170504125123790382494219272771883148185314220225467308125 := by
  exact advance_once 170504125123790382494219272771883148185314220225467308124 341008250247580764988438545543766296370628440449349198884 341008250247580764988438545543766296370628440449349198881 (by decide) state_579.1 state_579.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_581 : a 511512375371371147482657818315649444555942660674816507006 = 0 ∧ Prefix 511512375371371147482657818315649444555942660674816507006 := by
  apply advance_stretch 170504125123790382494219272771883148185314220225467308125 341008250247580764988438545543766296370628440449349198881 341008250247580764988438545543766296370628440449349198881 (by decide) state_580.1 state_580.2 (by decide)
  · intro q hq hd
    change q ∣ 1023024750742742294965315636631298889111885321349633014013 at hd
    have heq := (Nat.prime_dvd_prime_iff_eq hq prime_1023024750742742294965315636631298889111885321349633014013).mp hd
    subst q
    decide
  · intro _
    exact prime_1023024750742742294965315636631298889111885321349633014013

theorem state_582 : a 511512375371371147482657818315649444555942660674816507007 = 1023024750742742294965315636631298889111885321349633014013 ∧ Prefix 511512375371371147482657818315649444555942660674816507007 := by
  exact advance_once 511512375371371147482657818315649444555942660674816507006 0 1023024750742742294965315636631298889111885321349633014013 (by decide) state_581.1 state_581.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_583 : a 511512375371371147482657818315649444555942660674816512167 = 1023024750742742294965315636631298889111885321349633008853 ∧ Prefix 511512375371371147482657818315649444555942660674816512167 := by
  apply advance_unit_stretch 511512375371371147482657818315649444555942660674816507007 1023024750742742294965315636631298889111885321349633014013 5160 (by decide) state_582.1 state_582.2 (by decide)
  · have hu : ∀ z : Fin 5160, Nat.gcd (1023024750742742294965315636631298889111885321349633014013-(z:ℕ)) 3069074252228226884895946909893896667335655964048899042041 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_584 : a 511512375371371147482657818315649444555942660674816512168 = 1023024750742742294965315636631298889111885321349633001112 ∧ Prefix 511512375371371147482657818315649444555942660674816512168 := by
  exact advance_once 511512375371371147482657818315649444555942660674816512167 1023024750742742294965315636631298889111885321349633008853 1023024750742742294965315636631298889111885321349633001112 (by decide) state_583.1 state_583.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_585 : a 511512375371371147482657818315649444555942660674816512173 = 1023024750742742294965315636631298889111885321349633001107 ∧ Prefix 511512375371371147482657818315649444555942660674816512173 := by
  apply advance_unit_stretch 511512375371371147482657818315649444555942660674816512168 1023024750742742294965315636631298889111885321349633001112 5 (by decide) state_584.1 state_584.2 (by decide)
  · have hu : ∀ z : Fin 5, Nat.gcd (1023024750742742294965315636631298889111885321349633001112-(z:ℕ)) 3069074252228226884895946909893896667335655964048899026561 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_586 : a 511512375371371147482657818315649444555942660674816512174 = 1023024750742742294965315636631298889111885321349633001100 ∧ Prefix 511512375371371147482657818315649444555942660674816512174 := by
  exact advance_once 511512375371371147482657818315649444555942660674816512173 1023024750742742294965315636631298889111885321349633001107 1023024750742742294965315636631298889111885321349633001100 (by decide) state_585.1 state_585.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_587 : a 511512375371371147482657818315649444555942660674816512555 = 1023024750742742294965315636631298889111885321349633000719 ∧ Prefix 511512375371371147482657818315649444555942660674816512555 := by
  apply advance_unit_stretch 511512375371371147482657818315649444555942660674816512174 1023024750742742294965315636631298889111885321349633001100 381 (by decide) state_586.1 state_586.2 (by decide)
  · have hu : ∀ z : Fin 381, Nat.gcd (1023024750742742294965315636631298889111885321349633001100-(z:ℕ)) 3069074252228226884895946909893896667335655964048899026549 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_588 : a 511512375371371147482657818315649444555942660674816512556 = 1023024750742742294965315636631298889111885321349632997670 ∧ Prefix 511512375371371147482657818315649444555942660674816512556 := by
  exact advance_once 511512375371371147482657818315649444555942660674816512555 1023024750742742294965315636631298889111885321349633000719 1023024750742742294965315636631298889111885321349632997670 (by decide) state_587.1 state_587.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_589 : a 511512375371371147482657818315649444555942660674816512560 = 1023024750742742294965315636631298889111885321349632997666 ∧ Prefix 511512375371371147482657818315649444555942660674816512560 := by
  apply advance_unit_stretch 511512375371371147482657818315649444555942660674816512556 1023024750742742294965315636631298889111885321349632997670 4 (by decide) state_588.1 state_588.2 (by decide)
  · have hu : ∀ z : Fin 4, Nat.gcd (1023024750742742294965315636631298889111885321349632997670-(z:ℕ)) 3069074252228226884895946909893896667335655964048899020453 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_590 : a 511512375371371147482657818315649444555942660674816512561 = 1023024750742742294965315636631298889111885321349632997647 ∧ Prefix 511512375371371147482657818315649444555942660674816512561 := by
  exact advance_once 511512375371371147482657818315649444555942660674816512560 1023024750742742294965315636631298889111885321349632997666 1023024750742742294965315636631298889111885321349632997647 (by decide) state_589.1 state_589.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_591 : a 511512375371371147482657818315649444555942660674816512576 = 1023024750742742294965315636631298889111885321349632997632 ∧ Prefix 511512375371371147482657818315649444555942660674816512576 := by
  apply advance_unit_stretch 511512375371371147482657818315649444555942660674816512561 1023024750742742294965315636631298889111885321349632997647 15 (by decide) state_590.1 state_590.2 (by decide)
  · have hu : ∀ z : Fin 15, Nat.gcd (1023024750742742294965315636631298889111885321349632997647-(z:ℕ)) 3069074252228226884895946909893896667335655964048899020417 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_592 : a 511512375371371147482657818315649444555942660674816512577 = 1023024750742742294965315636631298889111885321349632997603 ∧ Prefix 511512375371371147482657818315649444555942660674816512577 := by
  exact advance_once 511512375371371147482657818315649444555942660674816512576 1023024750742742294965315636631298889111885321349632997632 1023024750742742294965315636631298889111885321349632997603 (by decide) state_591.1 state_591.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_593 : a 511512375371371147482657818315649444555942660674816512579 = 1023024750742742294965315636631298889111885321349632997601 ∧ Prefix 511512375371371147482657818315649444555942660674816512579 := by
  apply advance_unit_stretch 511512375371371147482657818315649444555942660674816512577 1023024750742742294965315636631298889111885321349632997603 2 (by decide) state_592.1 state_592.2 (by decide)
  · have hu : ∀ z : Fin 2, Nat.gcd (1023024750742742294965315636631298889111885321349632997603-(z:ℕ)) 3069074252228226884895946909893896667335655964048899020361 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_594 : a 511512375371371147482657818315649444555942660674816512580 = 1023024750742742294965315636631298889111885321349632997592 ∧ Prefix 511512375371371147482657818315649444555942660674816512580 := by
  exact advance_once 511512375371371147482657818315649444555942660674816512579 1023024750742742294965315636631298889111885321349632997601 1023024750742742294965315636631298889111885321349632997592 (by decide) state_593.1 state_593.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_595 : a 511512375371371147482657818315649444555942660674816512582 = 1023024750742742294965315636631298889111885321349632997590 ∧ Prefix 511512375371371147482657818315649444555942660674816512582 := by
  apply advance_unit_stretch 511512375371371147482657818315649444555942660674816512580 1023024750742742294965315636631298889111885321349632997592 2 (by decide) state_594.1 state_594.2 (by decide)
  · have hu : ∀ z : Fin 2, Nat.gcd (1023024750742742294965315636631298889111885321349632997592-(z:ℕ)) 3069074252228226884895946909893896667335655964048899020345 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_596 : a 511512375371371147482657818315649444555942660674816512583 = 1023024750742742294965315636631298889111885321349632997585 ∧ Prefix 511512375371371147482657818315649444555942660674816512583 := by
  exact advance_once 511512375371371147482657818315649444555942660674816512582 1023024750742742294965315636631298889111885321349632997590 1023024750742742294965315636631298889111885321349632997585 (by decide) state_595.1 state_595.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_597 : a 511512375371371147482657818315649444555942660674816512585 = 1023024750742742294965315636631298889111885321349632997583 ∧ Prefix 511512375371371147482657818315649444555942660674816512585 := by
  apply advance_unit_stretch 511512375371371147482657818315649444555942660674816512583 1023024750742742294965315636631298889111885321349632997585 2 (by decide) state_596.1 state_596.2 (by decide)
  · have hu : ∀ z : Fin 2, Nat.gcd (1023024750742742294965315636631298889111885321349632997585-(z:ℕ)) 3069074252228226884895946909893896667335655964048899020337 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_598 : a 511512375371371147482657818315649444555942660674816512586 = 1023024750742742294965315636631298889111885321349632997550 ∧ Prefix 511512375371371147482657818315649444555942660674816512586 := by
  exact advance_once 511512375371371147482657818315649444555942660674816512585 1023024750742742294965315636631298889111885321349632997583 1023024750742742294965315636631298889111885321349632997550 (by decide) state_597.1 state_597.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_599 : a 511512375371371147482657818315649444555942660674816512591 = 1023024750742742294965315636631298889111885321349632997545 ∧ Prefix 511512375371371147482657818315649444555942660674816512591 := by
  apply advance_unit_stretch 511512375371371147482657818315649444555942660674816512586 1023024750742742294965315636631298889111885321349632997550 5 (by decide) state_598.1 state_598.2 (by decide)
  · have hu : ∀ z : Fin 5, Nat.gcd (1023024750742742294965315636631298889111885321349632997550-(z:ℕ)) 3069074252228226884895946909893896667335655964048899020273 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_600 : a 511512375371371147482657818315649444555942660674816512592 = 1023024750742742294965315636631298889111885321349632997532 ∧ Prefix 511512375371371147482657818315649444555942660674816512592 := by
  exact advance_once 511512375371371147482657818315649444555942660674816512591 1023024750742742294965315636631298889111885321349632997545 1023024750742742294965315636631298889111885321349632997532 (by decide) state_599.1 state_599.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_601 : a 511512375371371147482657818315649444555942660674816512596 = 1023024750742742294965315636631298889111885321349632997528 ∧ Prefix 511512375371371147482657818315649444555942660674816512596 := by
  apply advance_unit_stretch 511512375371371147482657818315649444555942660674816512592 1023024750742742294965315636631298889111885321349632997532 4 (by decide) state_600.1 state_600.2 (by decide)
  · have hu : ∀ z : Fin 4, Nat.gcd (1023024750742742294965315636631298889111885321349632997532-(z:ℕ)) 3069074252228226884895946909893896667335655964048899020249 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_602 : a 511512375371371147482657818315649444555942660674816512597 = 1023024750742742294965315636631298889111885321349632997517 ∧ Prefix 511512375371371147482657818315649444555942660674816512597 := by
  exact advance_once 511512375371371147482657818315649444555942660674816512596 1023024750742742294965315636631298889111885321349632997528 1023024750742742294965315636631298889111885321349632997517 (by decide) state_601.1 state_601.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_603 : a 511512375371371147482657818315649444555942660674816512598 = 1023024750742742294965315636631298889111885321349632997514 ∧ Prefix 511512375371371147482657818315649444555942660674816512598 := by
  exact advance_once 511512375371371147482657818315649444555942660674816512597 1023024750742742294965315636631298889111885321349632997517 1023024750742742294965315636631298889111885321349632997514 (by decide) state_602.1 state_602.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_604 : a 511512375371371147482657818315649444555942660674816512599 = 1023024750742742294965315636631298889111885321349632997495 ∧ Prefix 511512375371371147482657818315649444555942660674816512599 := by
  exact advance_once 511512375371371147482657818315649444555942660674816512598 1023024750742742294965315636631298889111885321349632997514 1023024750742742294965315636631298889111885321349632997495 (by decide) state_603.1 state_603.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_605 : a 511512375371371147482657818315649444555942980467743518114 = 1023024750742742294965315636631298889111885001556705991980 ∧ Prefix 511512375371371147482657818315649444555942980467743518114 := by
  apply advance_stretch 511512375371371147482657818315649444555942660674816512599 1023024750742742294965315636631298889111885321349632997495 319792927005515 (by decide) state_604.1 state_604.2 (by decide)
  · intro q hq hd
    change q ∣ 3069074252228226884895946909893896667335655964048899020189 at hd
    have he : 3069074252228226884895946909893896667335655964048899020189 = 959378781044249^1 * 3199022443343650875264077476312597852929061^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_959378781044249 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3199022443343650875264077476312597852929061 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_606 : a 511512375371371147482657818315649444555942980467743518115 = 1023024750742742294965315636631298889111884042177924947731 ∧ Prefix 511512375371371147482657818315649444555942980467743518115 := by
  exact advance_once 511512375371371147482657818315649444555942980467743518114 1023024750742742294965315636631298889111885001556705991980 1023024750742742294965315636631298889111884042177924947731 (by decide) state_605.1 state_605.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_607 : a 511512375371371147482657818315649444555942980467743518116 = 1023024750742742294965315636631298889111884042177924947730 ∧ Prefix 511512375371371147482657818315649444555942980467743518116 := by
  apply advance_unit_stretch 511512375371371147482657818315649444555942980467743518115 1023024750742742294965315636631298889111884042177924947731 1 (by decide) state_606.1 state_606.2 (by decide)
  · have hu : ∀ z : Fin 1, Nat.gcd (1023024750742742294965315636631298889111884042177924947731-(z:ℕ)) 3069074252228226884895946909893896667335654045291336931693 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_608 : a 511512375371371147482657818315649444555942980467743518117 = 1023024750742742294965315636631298889111884042177924947727 ∧ Prefix 511512375371371147482657818315649444555942980467743518117 := by
  exact advance_once 511512375371371147482657818315649444555942980467743518116 1023024750742742294965315636631298889111884042177924947730 1023024750742742294965315636631298889111884042177924947727 (by decide) state_607.1 state_607.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_609 : a 511512375371371147482657818315649444555942980467743518305 = 1023024750742742294965315636631298889111884042177924947539 ∧ Prefix 511512375371371147482657818315649444555942980467743518305 := by
  apply advance_unit_stretch 511512375371371147482657818315649444555942980467743518117 1023024750742742294965315636631298889111884042177924947727 188 (by decide) state_608.1 state_608.2 (by decide)
  · have hu : ∀ z : Fin 188, Nat.gcd (1023024750742742294965315636631298889111884042177924947727-(z:ℕ)) 3069074252228226884895946909893896667335654045291336931689 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_610 : a 511512375371371147482657818315649444555942980467743518306 = 1023024750742742294965315636631298889111884042177924947142 ∧ Prefix 511512375371371147482657818315649444555942980467743518306 := by
  exact advance_once 511512375371371147482657818315649444555942980467743518305 1023024750742742294965315636631298889111884042177924947539 1023024750742742294965315636631298889111884042177924947142 (by decide) state_609.1 state_609.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_611 : a 511512375371371147482657818315649444555942980467743518338 = 1023024750742742294965315636631298889111884042177924947110 ∧ Prefix 511512375371371147482657818315649444555942980467743518338 := by
  apply advance_unit_stretch 511512375371371147482657818315649444555942980467743518306 1023024750742742294965315636631298889111884042177924947142 32 (by decide) state_610.1 state_610.2 (by decide)
  · have hu : ∀ z : Fin 32, Nat.gcd (1023024750742742294965315636631298889111884042177924947142-(z:ℕ)) 3069074252228226884895946909893896667335654045291336930897 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_612 : a 511512375371371147482657818315649444555942980467743518339 = 1023024750742742294965315636631298889111884042177924947043 ∧ Prefix 511512375371371147482657818315649444555942980467743518339 := by
  exact advance_once 511512375371371147482657818315649444555942980467743518338 1023024750742742294965315636631298889111884042177924947110 1023024750742742294965315636631298889111884042177924947043 (by decide) state_611.1 state_611.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_613 : a 511512375371371147482657818315649444555942980467743518341 = 1023024750742742294965315636631298889111884042177924947041 ∧ Prefix 511512375371371147482657818315649444555942980467743518341 := by
  apply advance_unit_stretch 511512375371371147482657818315649444555942980467743518339 1023024750742742294965315636631298889111884042177924947043 2 (by decide) state_612.1 state_612.2 (by decide)
  · have hu : ∀ z : Fin 2, Nat.gcd (1023024750742742294965315636631298889111884042177924947043-(z:ℕ)) 3069074252228226884895946909893896667335654045291336930765 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_614 : a 511512375371371147482657818315649444555942980467743518342 = 1023024750742742294965315636631298889111884042177924947024 ∧ Prefix 511512375371371147482657818315649444555942980467743518342 := by
  exact advance_once 511512375371371147482657818315649444555942980467743518341 1023024750742742294965315636631298889111884042177924947041 1023024750742742294965315636631298889111884042177924947024 (by decide) state_613.1 state_613.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_615 : a 511512375371371147482657818315649444555942980467743518344 = 1023024750742742294965315636631298889111884042177924947022 ∧ Prefix 511512375371371147482657818315649444555942980467743518344 := by
  apply advance_unit_stretch 511512375371371147482657818315649444555942980467743518342 1023024750742742294965315636631298889111884042177924947024 2 (by decide) state_614.1 state_614.2 (by decide)
  · have hu : ∀ z : Fin 2, Nat.gcd (1023024750742742294965315636631298889111884042177924947024-(z:ℕ)) 3069074252228226884895946909893896667335654045291336930733 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_616 : a 511512375371371147482657818315649444555942980467743518345 = 1023024750742742294965315636631298889111884042177924947019 ∧ Prefix 511512375371371147482657818315649444555942980467743518345 := by
  exact advance_once 511512375371371147482657818315649444555942980467743518344 1023024750742742294965315636631298889111884042177924947022 1023024750742742294965315636631298889111884042177924947019 (by decide) state_615.1 state_615.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_617 : a 511512375371371147482657818315649444555942980467743518356 = 1023024750742742294965315636631298889111884042177924947008 ∧ Prefix 511512375371371147482657818315649444555942980467743518356 := by
  apply advance_unit_stretch 511512375371371147482657818315649444555942980467743518345 1023024750742742294965315636631298889111884042177924947019 11 (by decide) state_616.1 state_616.2 (by decide)
  · have hu : ∀ z : Fin 11, Nat.gcd (1023024750742742294965315636631298889111884042177924947019-(z:ℕ)) 3069074252228226884895946909893896667335654045291336930729 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_618 : a 511512375371371147482657818315649444555942980467743518357 = 1023024750742742294965315636631298889111884042177924946919 ∧ Prefix 511512375371371147482657818315649444555942980467743518357 := by
  exact advance_once 511512375371371147482657818315649444555942980467743518356 1023024750742742294965315636631298889111884042177924947008 1023024750742742294965315636631298889111884042177924946919 (by decide) state_617.1 state_617.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_619 : a 511512375371371147482657818315649444555942980467743518359 = 1023024750742742294965315636631298889111884042177924946917 ∧ Prefix 511512375371371147482657818315649444555942980467743518359 := by
  apply advance_unit_stretch 511512375371371147482657818315649444555942980467743518357 1023024750742742294965315636631298889111884042177924946919 2 (by decide) state_618.1 state_618.2 (by decide)
  · have hu : ∀ z : Fin 2, Nat.gcd (1023024750742742294965315636631298889111884042177924946919-(z:ℕ)) 3069074252228226884895946909893896667335654045291336930553 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_620 : a 511512375371371147482657818315649444555942980467743518360 = 1023024750742742294965315636631298889111884042177924946914 ∧ Prefix 511512375371371147482657818315649444555942980467743518360 := by
  exact advance_once 511512375371371147482657818315649444555942980467743518359 1023024750742742294965315636631298889111884042177924946917 1023024750742742294965315636631298889111884042177924946914 (by decide) state_619.1 state_619.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_621 : a 511512375371371147482657818315649444555942980467743519250 = 1023024750742742294965315636631298889111884042177924946024 ∧ Prefix 511512375371371147482657818315649444555942980467743519250 := by
  apply advance_unit_stretch 511512375371371147482657818315649444555942980467743518360 1023024750742742294965315636631298889111884042177924946914 890 (by decide) state_620.1 state_620.2 (by decide)
  · have hu : ∀ z : Fin 890, Nat.gcd (1023024750742742294965315636631298889111884042177924946914-(z:ℕ)) 3069074252228226884895946909893896667335654045291336930549 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_622 : a 511512375371371147482657818315649444555942980467743519251 = 1023024750742742294965315636631298889111884042177924938895 ∧ Prefix 511512375371371147482657818315649444555942980467743519251 := by
  exact advance_once 511512375371371147482657818315649444555942980467743519250 1023024750742742294965315636631298889111884042177924946024 1023024750742742294965315636631298889111884042177924938895 (by decide) state_621.1 state_621.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_623 : a 511512375371371147482657818315649444555942980467743519261 = 1023024750742742294965315636631298889111884042177924938885 ∧ Prefix 511512375371371147482657818315649444555942980467743519261 := by
  apply advance_unit_stretch 511512375371371147482657818315649444555942980467743519251 1023024750742742294965315636631298889111884042177924938895 10 (by decide) state_622.1 state_622.2 (by decide)
  · have hu : ∀ z : Fin 10, Nat.gcd (1023024750742742294965315636631298889111884042177924938895-(z:ℕ)) 3069074252228226884895946909893896667335654045291336916293 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_624 : a 511512375371371147482657818315649444555942980467743519262 = 1023024750742742294965315636631298889111884042177924938872 ∧ Prefix 511512375371371147482657818315649444555942980467743519262 := by
  exact advance_once 511512375371371147482657818315649444555942980467743519261 1023024750742742294965315636631298889111884042177924938885 1023024750742742294965315636631298889111884042177924938872 (by decide) state_623.1 state_623.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_625 : a 511512375371371147482657818315649444555942980467743519269 = 1023024750742742294965315636631298889111884042177924938865 ∧ Prefix 511512375371371147482657818315649444555942980467743519269 := by
  apply advance_unit_stretch 511512375371371147482657818315649444555942980467743519262 1023024750742742294965315636631298889111884042177924938872 7 (by decide) state_624.1 state_624.2 (by decide)
  · have hu : ∀ z : Fin 7, Nat.gcd (1023024750742742294965315636631298889111884042177924938872-(z:ℕ)) 3069074252228226884895946909893896667335654045291336916269 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_626 : a 511512375371371147482657818315649444555942980467743519270 = 1023024750742742294965315636631298889111884042177924938804 ∧ Prefix 511512375371371147482657818315649444555942980467743519270 := by
  exact advance_once 511512375371371147482657818315649444555942980467743519269 1023024750742742294965315636631298889111884042177924938865 1023024750742742294965315636631298889111884042177924938804 (by decide) state_625.1 state_625.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_627 : a 511512375371371147482657818315649444555942980467744777457 = 1023024750742742294965315636631298889111884042177923680617 ∧ Prefix 511512375371371147482657818315649444555942980467744777457 := by
  apply advance_stretch 511512375371371147482657818315649444555942980467743519270 1023024750742742294965315636631298889111884042177924938804 1258187 (by decide) state_626.1 state_626.2 (by decide)
  · intro q hq hd
    change q ∣ 3069074252228226884895946909893896667335654045291336916149 at hd
    have he : 3069074252228226884895946909893896667335654045291336916149 = 1698233^1 * 6404921^1 * 79472823000875272453^1 * 3550403413147459195314881^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_1698233 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_6404921 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_79472823000875272453 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3550403413147459195314881 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_628 : a 511512375371371147482657818315649444555942980467744777458 = 1023024750742742294965315636631298889111884042177921982384 ∧ Prefix 511512375371371147482657818315649444555942980467744777458 := by
  exact advance_once 511512375371371147482657818315649444555942980467744777457 1023024750742742294965315636631298889111884042177923680617 1023024750742742294965315636631298889111884042177921982384 (by decide) state_627.1 state_627.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_629 : a 511512375371371147482657818315649444555942980467744777459 = 1023024750742742294965315636631298889111884042177921982383 ∧ Prefix 511512375371371147482657818315649444555942980467744777459 := by
  apply advance_unit_stretch 511512375371371147482657818315649444555942980467744777458 1023024750742742294965315636631298889111884042177921982384 1 (by decide) state_628.1 state_628.2 (by decide)
  · have hu : ∀ z : Fin 1, Nat.gcd (1023024750742742294965315636631298889111884042177921982384-(z:ℕ)) 3069074252228226884895946909893896667335654045291333519685 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_630 : a 511512375371371147482657818315649444555942980467744777460 = 1023024750742742294965315636631298889111884042177921982380 ∧ Prefix 511512375371371147482657818315649444555942980467744777460 := by
  exact advance_once 511512375371371147482657818315649444555942980467744777459 1023024750742742294965315636631298889111884042177921982383 1023024750742742294965315636631298889111884042177921982380 (by decide) state_629.1 state_629.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_631 : a 511512375371371147482657818315649444555942980467744777463 = 1023024750742742294965315636631298889111884042177921982377 ∧ Prefix 511512375371371147482657818315649444555942980467744777463 := by
  apply advance_unit_stretch 511512375371371147482657818315649444555942980467744777460 1023024750742742294965315636631298889111884042177921982380 3 (by decide) state_630.1 state_630.2 (by decide)
  · have hu : ∀ z : Fin 3, Nat.gcd (1023024750742742294965315636631298889111884042177921982380-(z:ℕ)) 3069074252228226884895946909893896667335654045291333519681 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_632 : a 511512375371371147482657818315649444555942980467744777464 = 1023024750742742294965315636631298889111884042177921982360 ∧ Prefix 511512375371371147482657818315649444555942980467744777464 := by
  exact advance_once 511512375371371147482657818315649444555942980467744777463 1023024750742742294965315636631298889111884042177921982377 1023024750742742294965315636631298889111884042177921982360 (by decide) state_631.1 state_631.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_633 : a 511512375371371147482657818315649444555942980467744777465 = 1023024750742742294965315636631298889111884042177921982359 ∧ Prefix 511512375371371147482657818315649444555942980467744777465 := by
  apply advance_unit_stretch 511512375371371147482657818315649444555942980467744777464 1023024750742742294965315636631298889111884042177921982360 1 (by decide) state_632.1 state_632.2 (by decide)
  · have hu : ∀ z : Fin 1, Nat.gcd (1023024750742742294965315636631298889111884042177921982360-(z:ℕ)) 3069074252228226884895946909893896667335654045291333519649 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_634 : a 511512375371371147482657818315649444555942980467744777466 = 1023024750742742294965315636631298889111884042177921982356 ∧ Prefix 511512375371371147482657818315649444555942980467744777466 := by
  exact advance_once 511512375371371147482657818315649444555942980467744777465 1023024750742742294965315636631298889111884042177921982359 1023024750742742294965315636631298889111884042177921982356 (by decide) state_633.1 state_633.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_635 : a 511512375371371147482657818315649444555942980467744777467 = 1023024750742742294965315636631298889111884042177921982355 ∧ Prefix 511512375371371147482657818315649444555942980467744777467 := by
  apply advance_unit_stretch 511512375371371147482657818315649444555942980467744777466 1023024750742742294965315636631298889111884042177921982356 1 (by decide) state_634.1 state_634.2 (by decide)
  · have hu : ∀ z : Fin 1, Nat.gcd (1023024750742742294965315636631298889111884042177921982356-(z:ℕ)) 3069074252228226884895946909893896667335654045291333519645 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_636 : a 511512375371371147482657818315649444555942980467744777468 = 1023024750742742294965315636631298889111884042177921982350 ∧ Prefix 511512375371371147482657818315649444555942980467744777468 := by
  exact advance_once 511512375371371147482657818315649444555942980467744777467 1023024750742742294965315636631298889111884042177921982355 1023024750742742294965315636631298889111884042177921982350 (by decide) state_635.1 state_635.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_637 : a 511512375371371147482657818315649444555942980467744777469 = 1023024750742742294965315636631298889111884042177921982347 ∧ Prefix 511512375371371147482657818315649444555942980467744777469 := by
  exact advance_once 511512375371371147482657818315649444555942980467744777468 1023024750742742294965315636631298889111884042177921982350 1023024750742742294965315636631298889111884042177921982347 (by decide) state_636.1 state_636.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_638 : a 511512375371371147482657818315649444555942980467744777539 = 1023024750742742294965315636631298889111884042177921982277 ∧ Prefix 511512375371371147482657818315649444555942980467744777539 := by
  apply advance_unit_stretch 511512375371371147482657818315649444555942980467744777469 1023024750742742294965315636631298889111884042177921982347 70 (by decide) state_637.1 state_637.2 (by decide)
  · have hu : ∀ z : Fin 70, Nat.gcd (1023024750742742294965315636631298889111884042177921982347-(z:ℕ)) 3069074252228226884895946909893896667335654045291333519633 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_639 : a 511512375371371147482657818315649444555942980467744777540 = 1023024750742742294965315636631298889111884042177921982180 ∧ Prefix 511512375371371147482657818315649444555942980467744777540 := by
  exact advance_once 511512375371371147482657818315649444555942980467744777539 1023024750742742294965315636631298889111884042177921982277 1023024750742742294965315636631298889111884042177921982180 (by decide) state_638.1 state_638.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_640 : a 511512375371371147482657818315649444555942980467744790533 = 1023024750742742294965315636631298889111884042177921969187 ∧ Prefix 511512375371371147482657818315649444555942980467744790533 := by
  apply advance_unit_stretch 511512375371371147482657818315649444555942980467744777540 1023024750742742294965315636631298889111884042177921982180 12993 (by decide) state_639.1 state_639.2 (by decide)
  · have hu : ∀ z : Fin 12993, Nat.gcd (1023024750742742294965315636631298889111884042177921982180-(z:ℕ)) 3069074252228226884895946909893896667335654045291333519441 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_641 : a 511512375371371147482657818315649444555942980467744790534 = 1023024750742742294965315636631298889111884042177921956024 ∧ Prefix 511512375371371147482657818315649444555942980467744790534 := by
  exact advance_once 511512375371371147482657818315649444555942980467744790533 1023024750742742294965315636631298889111884042177921969187 1023024750742742294965315636631298889111884042177921956024 (by decide) state_640.1 state_640.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_642 : a 511512375371371147482657818315649444555942980467744790536 = 1023024750742742294965315636631298889111884042177921956022 ∧ Prefix 511512375371371147482657818315649444555942980467744790536 := by
  apply advance_unit_stretch 511512375371371147482657818315649444555942980467744790534 1023024750742742294965315636631298889111884042177921956024 2 (by decide) state_641.1 state_641.2 (by decide)
  · have hu : ∀ z : Fin 2, Nat.gcd (1023024750742742294965315636631298889111884042177921956024-(z:ℕ)) 3069074252228226884895946909893896667335654045291333493117 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_643 : a 511512375371371147482657818315649444555942980467744790537 = 1023024750742742294965315636631298889111884042177921956019 ∧ Prefix 511512375371371147482657818315649444555942980467744790537 := by
  exact advance_once 511512375371371147482657818315649444555942980467744790536 1023024750742742294965315636631298889111884042177921956022 1023024750742742294965315636631298889111884042177921956019 (by decide) state_642.1 state_642.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_644 : a 511512375371371147482657818315649444555942980467744791447 = 1023024750742742294965315636631298889111884042177921955109 ∧ Prefix 511512375371371147482657818315649444555942980467744791447 := by
  apply advance_unit_stretch 511512375371371147482657818315649444555942980467744790537 1023024750742742294965315636631298889111884042177921956019 910 (by decide) state_643.1 state_643.2 (by decide)
  · have hu : ∀ z : Fin 910, Nat.gcd (1023024750742742294965315636631298889111884042177921956019-(z:ℕ)) 3069074252228226884895946909893896667335654045291333493113 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_645 : a 511512375371371147482657818315649444555942980467744791448 = 1023024750742742294965315636631298889111884042177921953656 ∧ Prefix 511512375371371147482657818315649444555942980467744791448 := by
  exact advance_once 511512375371371147482657818315649444555942980467744791447 1023024750742742294965315636631298889111884042177921955109 1023024750742742294965315636631298889111884042177921953656 (by decide) state_644.1 state_644.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_646 : a 511512375371371147482657818315649444555942980467744791531 = 1023024750742742294965315636631298889111884042177921953573 ∧ Prefix 511512375371371147482657818315649444555942980467744791531 := by
  apply advance_unit_stretch 511512375371371147482657818315649444555942980467744791448 1023024750742742294965315636631298889111884042177921953656 83 (by decide) state_645.1 state_645.2 (by decide)
  · have hu : ∀ z : Fin 83, Nat.gcd (1023024750742742294965315636631298889111884042177921953656-(z:ℕ)) 3069074252228226884895946909893896667335654045291333490209 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_647 : a 511512375371371147482657818315649444555942980467744791532 = 1023024750742742294965315636631298889111884042177921953470 ∧ Prefix 511512375371371147482657818315649444555942980467744791532 := by
  exact advance_once 511512375371371147482657818315649444555942980467744791531 1023024750742742294965315636631298889111884042177921953573 1023024750742742294965315636631298889111884042177921953470 (by decide) state_646.1 state_646.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_648 : a 511512375371371147482657818315649444555942980467744791533 = 1023024750742742294965315636631298889111884042177921953465 ∧ Prefix 511512375371371147482657818315649444555942980467744791533 := by
  exact advance_once 511512375371371147482657818315649444555942980467744791532 1023024750742742294965315636631298889111884042177921953470 1023024750742742294965315636631298889111884042177921953465 (by decide) state_647.1 state_647.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_649 : a 511512375371371147482657818315649444555942980467744791535 = 1023024750742742294965315636631298889111884042177921953463 ∧ Prefix 511512375371371147482657818315649444555942980467744791535 := by
  apply advance_unit_stretch 511512375371371147482657818315649444555942980467744791533 1023024750742742294965315636631298889111884042177921953465 2 (by decide) state_648.1 state_648.2 (by decide)
  · have hu : ∀ z : Fin 2, Nat.gcd (1023024750742742294965315636631298889111884042177921953465-(z:ℕ)) 3069074252228226884895946909893896667335654045291333489997 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_650 : a 511512375371371147482657818315649444555942980467744791536 = 1023024750742742294965315636631298889111884042177921953460 ∧ Prefix 511512375371371147482657818315649444555942980467744791536 := by
  exact advance_once 511512375371371147482657818315649444555942980467744791535 1023024750742742294965315636631298889111884042177921953463 1023024750742742294965315636631298889111884042177921953460 (by decide) state_649.1 state_649.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_651 : a 511512375371371147482657818315649444555942980467744791541 = 1023024750742742294965315636631298889111884042177921953455 ∧ Prefix 511512375371371147482657818315649444555942980467744791541 := by
  apply advance_unit_stretch 511512375371371147482657818315649444555942980467744791536 1023024750742742294965315636631298889111884042177921953460 5 (by decide) state_650.1 state_650.2 (by decide)
  · have hu : ∀ z : Fin 5, Nat.gcd (1023024750742742294965315636631298889111884042177921953460-(z:ℕ)) 3069074252228226884895946909893896667335654045291333489993 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_652 : a 511512375371371147482657818315649444555942980467744791542 = 1023024750742742294965315636631298889111884042177921953444 ∧ Prefix 511512375371371147482657818315649444555942980467744791542 := by
  exact advance_once 511512375371371147482657818315649444555942980467744791541 1023024750742742294965315636631298889111884042177921953455 1023024750742742294965315636631298889111884042177921953444 (by decide) state_651.1 state_651.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_653 : a 511512375371371147482657818315649444555942980467744791543 = 1023024750742742294965315636631298889111884042177921953443 ∧ Prefix 511512375371371147482657818315649444555942980467744791543 := by
  apply advance_unit_stretch 511512375371371147482657818315649444555942980467744791542 1023024750742742294965315636631298889111884042177921953444 1 (by decide) state_652.1 state_652.2 (by decide)
  · have hu : ∀ z : Fin 1, Nat.gcd (1023024750742742294965315636631298889111884042177921953444-(z:ℕ)) 3069074252228226884895946909893896667335654045291333489973 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_654 : a 511512375371371147482657818315649444555942980467744791544 = 1023024750742742294965315636631298889111884042177921953436 ∧ Prefix 511512375371371147482657818315649444555942980467744791544 := by
  exact advance_once 511512375371371147482657818315649444555942980467744791543 1023024750742742294965315636631298889111884042177921953443 1023024750742742294965315636631298889111884042177921953436 (by decide) state_653.1 state_653.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_655 : a 511512375371371147482657818315649444555942980467744791545 = 1023024750742742294965315636631298889111884042177921953433 ∧ Prefix 511512375371371147482657818315649444555942980467744791545 := by
  exact advance_once 511512375371371147482657818315649444555942980467744791544 1023024750742742294965315636631298889111884042177921953436 1023024750742742294965315636631298889111884042177921953433 (by decide) state_654.1 state_654.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_656 : a 511512375371371147482657818315649447210270488856869854133 = 1023024750742742294965315636631298886457556533788796890845 ∧ Prefix 511512375371371147482657818315649447210270488856869854133 := by
  apply advance_stretch 511512375371371147482657818315649444555942980467744791545 1023024750742742294965315636631298889111884042177921953433 2654327508389125062588 (by decide) state_655.1 state_655.2 (by decide)
  · intro q hq hd
    change q ∣ 3069074252228226884895946909893896667335654045291333489957 at hd
    have he : 3069074252228226884895946909893896667335654045291333489957 = 3981492221962471408711^1 * 770835174635977285381733301497851187^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_3981492221962471408711 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_770835174635977285381733301497851187 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_657 : a 511512375371371147482657818315649447210270488856869854134 = 1023024750742742294965315636631298882476064311826325482134 ∧ Prefix 511512375371371147482657818315649447210270488856869854134 := by
  exact advance_once 511512375371371147482657818315649447210270488856869854133 1023024750742742294965315636631298886457556533788796890845 1023024750742742294965315636631298882476064311826325482134 (by decide) state_656.1 state_656.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_658 : a 511512375371371147482657818315649447210270488856869854143 = 1023024750742742294965315636631298882476064311826325482125 ∧ Prefix 511512375371371147482657818315649447210270488856869854143 := by
  apply advance_unit_stretch 511512375371371147482657818315649447210270488856869854134 1023024750742742294965315636631298882476064311826325482134 9 (by decide) state_657.1 state_657.2 (by decide)
  · have hu : ∀ z : Fin 9, Nat.gcd (1023024750742742294965315636631298882476064311826325482134-(z:ℕ)) 3069074252228226884895946909893896659372669601366390672537 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_659 : a 511512375371371147482657818315649447210270488856869854144 = 1023024750742742294965315636631298882476064311826325482112 ∧ Prefix 511512375371371147482657818315649447210270488856869854144 := by
  exact advance_once 511512375371371147482657818315649447210270488856869854143 1023024750742742294965315636631298882476064311826325482125 1023024750742742294965315636631298882476064311826325482112 (by decide) state_658.1 state_658.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_660 : a 511512375371371147482657818315649447210270488856869854180 = 1023024750742742294965315636631298882476064311826325482076 ∧ Prefix 511512375371371147482657818315649447210270488856869854180 := by
  apply advance_unit_stretch 511512375371371147482657818315649447210270488856869854144 1023024750742742294965315636631298882476064311826325482112 36 (by decide) state_659.1 state_659.2 (by decide)
  · have hu : ∀ z : Fin 36, Nat.gcd (1023024750742742294965315636631298882476064311826325482112-(z:ℕ)) 3069074252228226884895946909893896659372669601366390672513 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_661 : a 511512375371371147482657818315649447210270488856869854181 = 1023024750742742294965315636631298882476064311826325482029 ∧ Prefix 511512375371371147482657818315649447210270488856869854181 := by
  exact advance_once 511512375371371147482657818315649447210270488856869854180 1023024750742742294965315636631298882476064311826325482076 1023024750742742294965315636631298882476064311826325482029 (by decide) state_660.1 state_660.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_662 : a 511512375371371147482657818315649447210270488856869854183 = 1023024750742742294965315636631298882476064311826325482027 ∧ Prefix 511512375371371147482657818315649447210270488856869854183 := by
  apply advance_unit_stretch 511512375371371147482657818315649447210270488856869854181 1023024750742742294965315636631298882476064311826325482029 2 (by decide) state_661.1 state_661.2 (by decide)
  · have hu : ∀ z : Fin 2, Nat.gcd (1023024750742742294965315636631298882476064311826325482029-(z:ℕ)) 3069074252228226884895946909893896659372669601366390672421 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_663 : a 511512375371371147482657818315649447210270488856869854184 = 1023024750742742294965315636631298882476064311826325482024 ∧ Prefix 511512375371371147482657818315649447210270488856869854184 := by
  exact advance_once 511512375371371147482657818315649447210270488856869854183 1023024750742742294965315636631298882476064311826325482027 1023024750742742294965315636631298882476064311826325482024 (by decide) state_662.1 state_662.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_664 : a 511512375371371147482657818315649447210270488856869854451 = 1023024750742742294965315636631298882476064311826325481757 ∧ Prefix 511512375371371147482657818315649447210270488856869854451 := by
  apply advance_unit_stretch 511512375371371147482657818315649447210270488856869854184 1023024750742742294965315636631298882476064311826325482024 267 (by decide) state_663.1 state_663.2 (by decide)
  · have hu : ∀ z : Fin 267, Nat.gcd (1023024750742742294965315636631298882476064311826325482024-(z:ℕ)) 3069074252228226884895946909893896659372669601366390672417 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_665 : a 511512375371371147482657818315649447210270488856869854452 = 1023024750742742294965315636631298882476064311826325481444 ∧ Prefix 511512375371371147482657818315649447210270488856869854452 := by
  exact advance_once 511512375371371147482657818315649447210270488856869854451 1023024750742742294965315636631298882476064311826325481757 1023024750742742294965315636631298882476064311826325481444 (by decide) state_664.1 state_664.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_666 : a 511512375371371147482657818315649447210270488856869854474 = 1023024750742742294965315636631298882476064311826325481422 ∧ Prefix 511512375371371147482657818315649447210270488856869854474 := by
  apply advance_unit_stretch 511512375371371147482657818315649447210270488856869854452 1023024750742742294965315636631298882476064311826325481444 22 (by decide) state_665.1 state_665.2 (by decide)
  · have hu : ∀ z : Fin 22, Nat.gcd (1023024750742742294965315636631298882476064311826325481444-(z:ℕ)) 3069074252228226884895946909893896659372669601366390671793 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_667 : a 511512375371371147482657818315649447210270488856869854475 = 1023024750742742294965315636631298882476064311826325481379 ∧ Prefix 511512375371371147482657818315649447210270488856869854475 := by
  exact advance_once 511512375371371147482657818315649447210270488856869854474 1023024750742742294965315636631298882476064311826325481422 1023024750742742294965315636631298882476064311826325481379 (by decide) state_666.1 state_666.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_668 : a 511512375371371147482657818315649447210270488856869854872 = 1023024750742742294965315636631298882476064311826325480982 ∧ Prefix 511512375371371147482657818315649447210270488856869854872 := by
  apply advance_unit_stretch 511512375371371147482657818315649447210270488856869854475 1023024750742742294965315636631298882476064311826325481379 397 (by decide) state_667.1 state_667.2 (by decide)
  · have hu : ∀ z : Fin 397, Nat.gcd (1023024750742742294965315636631298882476064311826325481379-(z:ℕ)) 3069074252228226884895946909893896659372669601366390671709 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_669 : a 511512375371371147482657818315649447210270488856869854873 = 1023024750742742294965315636631298882476064311826325480299 ∧ Prefix 511512375371371147482657818315649447210270488856869854873 := by
  exact advance_once 511512375371371147482657818315649447210270488856869854872 1023024750742742294965315636631298882476064311826325480982 1023024750742742294965315636631298882476064311826325480299 (by decide) state_668.1 state_668.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_670 : a 511512375371371147482657818315649447210270488856869854874 = 1023024750742742294965315636631298882476064311826325480296 ∧ Prefix 511512375371371147482657818315649447210270488856869854874 := by
  exact advance_once 511512375371371147482657818315649447210270488856869854873 1023024750742742294965315636631298882476064311826325480299 1023024750742742294965315636631298882476064311826325480296 (by decide) state_669.1 state_669.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_671 : a 511512375371371147482657818315649447210270488856869854875 = 1023024750742742294965315636631298882476064311826325480279 ∧ Prefix 511512375371371147482657818315649447210270488856869854875 := by
  exact advance_once 511512375371371147482657818315649447210270488856869854874 1023024750742742294965315636631298882476064311826325480296 1023024750742742294965315636631298882476064311826325480279 (by decide) state_670.1 state_670.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_672 : a 511512375371371147482657818315649447210270488856869854876 = 1023024750742742294965315636631298882476064311826325480278 ∧ Prefix 511512375371371147482657818315649447210270488856869854876 := by
  apply advance_unit_stretch 511512375371371147482657818315649447210270488856869854875 1023024750742742294965315636631298882476064311826325480279 1 (by decide) state_671.1 state_671.2 (by decide)
  · have hu : ∀ z : Fin 1, Nat.gcd (1023024750742742294965315636631298882476064311826325480279-(z:ℕ)) 3069074252228226884895946909893896659372669601366390670309 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_673 : a 511512375371371147482657818315649447210270488856869854877 = 1023024750742742294965315636631298882476064311826325480275 ∧ Prefix 511512375371371147482657818315649447210270488856869854877 := by
  exact advance_once 511512375371371147482657818315649447210270488856869854876 1023024750742742294965315636631298882476064311826325480278 1023024750742742294965315636631298882476064311826325480275 (by decide) state_672.1 state_672.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_674 : a 511512375371371147482657818315649447210270488856869854878 = 1023024750742742294965315636631298882476064311826325480270 ∧ Prefix 511512375371371147482657818315649447210270488856869854878 := by
  exact advance_once 511512375371371147482657818315649447210270488856869854877 1023024750742742294965315636631298882476064311826325480275 1023024750742742294965315636631298882476064311826325480270 (by decide) state_673.1 state_673.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_675 : a 511512375371371147482657818315649447210270488856869854879 = 1023024750742742294965315636631298882476064311826325480269 ∧ Prefix 511512375371371147482657818315649447210270488856869854879 := by
  apply advance_unit_stretch 511512375371371147482657818315649447210270488856869854878 1023024750742742294965315636631298882476064311826325480270 1 (by decide) state_674.1 state_674.2 (by decide)
  · have hu : ∀ z : Fin 1, Nat.gcd (1023024750742742294965315636631298882476064311826325480270-(z:ℕ)) 3069074252228226884895946909893896659372669601366390670297 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_676 : a 511512375371371147482657818315649447210270488856869854880 = 1023024750742742294965315636631298882476064311826325480266 ∧ Prefix 511512375371371147482657818315649447210270488856869854880 := by
  exact advance_once 511512375371371147482657818315649447210270488856869854879 1023024750742742294965315636631298882476064311826325480269 1023024750742742294965315636631298882476064311826325480266 (by decide) state_675.1 state_675.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_677 : a 511512375371371147482657818315649447210270488856869854892 = 1023024750742742294965315636631298882476064311826325480254 ∧ Prefix 511512375371371147482657818315649447210270488856869854892 := by
  apply advance_unit_stretch 511512375371371147482657818315649447210270488856869854880 1023024750742742294965315636631298882476064311826325480266 12 (by decide) state_676.1 state_676.2 (by decide)
  · have hu : ∀ z : Fin 12, Nat.gcd (1023024750742742294965315636631298882476064311826325480266-(z:ℕ)) 3069074252228226884895946909893896659372669601366390670293 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_678 : a 511512375371371147482657818315649447210270488856869854893 = 1023024750742742294965315636631298882476064311826325480193 ∧ Prefix 511512375371371147482657818315649447210270488856869854893 := by
  exact advance_once 511512375371371147482657818315649447210270488856869854892 1023024750742742294965315636631298882476064311826325480254 1023024750742742294965315636631298882476064311826325480193 (by decide) state_677.1 state_677.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_679 : a 511512375371371147482657818315649447210270488856869854898 = 1023024750742742294965315636631298882476064311826325480188 ∧ Prefix 511512375371371147482657818315649447210270488856869854898 := by
  apply advance_unit_stretch 511512375371371147482657818315649447210270488856869854893 1023024750742742294965315636631298882476064311826325480193 5 (by decide) state_678.1 state_678.2 (by decide)
  · have hu : ∀ z : Fin 5, Nat.gcd (1023024750742742294965315636631298882476064311826325480193-(z:ℕ)) 3069074252228226884895946909893896659372669601366390670173 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_680 : a 511512375371371147482657818315649447210270488856869854899 = 1023024750742742294965315636631298882476064311826325480181 ∧ Prefix 511512375371371147482657818315649447210270488856869854899 := by
  exact advance_once 511512375371371147482657818315649447210270488856869854898 1023024750742742294965315636631298882476064311826325480188 1023024750742742294965315636631298882476064311826325480181 (by decide) state_679.1 state_679.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_681 : a 511512375371371147482657818315649447210270488856869873699 = 1023024750742742294965315636631298882476064311826325461381 ∧ Prefix 511512375371371147482657818315649447210270488856869873699 := by
  apply advance_stretch 511512375371371147482657818315649447210270488856869854899 1023024750742742294965315636631298882476064311826325480181 18800 (by decide) state_680.1 state_680.2 (by decide)
  · intro q hq hd
    change q ∣ 3069074252228226884895946909893896659372669601366390670161 at hd
    have he : 3069074252228226884895946909893896659372669601366390670161 = 27407^1 * 111981400818339361655633484507384852751949122536811423^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_27407 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_111981400818339361655633484507384852751949122536811423 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_682 : a 511512375371371147482657818315649447210270488856869873700 = 1023024750742742294965315636631298882476064311826325433974 ∧ Prefix 511512375371371147482657818315649447210270488856869873700 := by
  exact advance_once 511512375371371147482657818315649447210270488856869873699 1023024750742742294965315636631298882476064311826325461381 1023024750742742294965315636631298882476064311826325433974 (by decide) state_681.1 state_681.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_683 : a 511512375371371147482657818315649447210270488856869873701 = 1023024750742742294965315636631298882476064311826325433967 ∧ Prefix 511512375371371147482657818315649447210270488856869873701 := by
  exact advance_once 511512375371371147482657818315649447210270488856869873700 1023024750742742294965315636631298882476064311826325433974 1023024750742742294965315636631298882476064311826325433967 (by decide) state_682.1 state_682.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_684 : a 511512375371371147482657818315649447210270488856869873702 = 1023024750742742294965315636631298882476064311826325433964 ∧ Prefix 511512375371371147482657818315649447210270488856869873702 := by
  exact advance_once 511512375371371147482657818315649447210270488856869873701 1023024750742742294965315636631298882476064311826325433967 1023024750742742294965315636631298882476064311826325433964 (by decide) state_683.1 state_683.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_685 : a 511512375371371147482657818315649447210270488856869873704 = 1023024750742742294965315636631298882476064311826325433962 ∧ Prefix 511512375371371147482657818315649447210270488856869873704 := by
  apply advance_unit_stretch 511512375371371147482657818315649447210270488856869873702 1023024750742742294965315636631298882476064311826325433964 2 (by decide) state_684.1 state_684.2 (by decide)
  · have hu : ∀ z : Fin 2, Nat.gcd (1023024750742742294965315636631298882476064311826325433964-(z:ℕ)) 3069074252228226884895946909893896659372669601366390615333 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_686 : a 511512375371371147482657818315649447210270488856869873705 = 1023024750742742294965315636631298882476064311826325433859 ∧ Prefix 511512375371371147482657818315649447210270488856869873705 := by
  exact advance_once 511512375371371147482657818315649447210270488856869873704 1023024750742742294965315636631298882476064311826325433962 1023024750742742294965315636631298882476064311826325433859 (by decide) state_685.1 state_685.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_687 : a 511512375371371147482657818315649447210270488856869873708 = 1023024750742742294965315636631298882476064311826325433856 ∧ Prefix 511512375371371147482657818315649447210270488856869873708 := by
  apply advance_unit_stretch 511512375371371147482657818315649447210270488856869873705 1023024750742742294965315636631298882476064311826325433859 3 (by decide) state_686.1 state_686.2 (by decide)
  · have hu : ∀ z : Fin 3, Nat.gcd (1023024750742742294965315636631298882476064311826325433859-(z:ℕ)) 3069074252228226884895946909893896659372669601366390615129 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_688 : a 511512375371371147482657818315649447210270488856869873709 = 1023024750742742294965315636631298882476064311826325433843 ∧ Prefix 511512375371371147482657818315649447210270488856869873709 := by
  exact advance_once 511512375371371147482657818315649447210270488856869873708 1023024750742742294965315636631298882476064311826325433856 1023024750742742294965315636631298882476064311826325433843 (by decide) state_687.1 state_687.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_689 : a 511512375371371147482657818315649447210270488856869873712 = 1023024750742742294965315636631298882476064311826325433840 ∧ Prefix 511512375371371147482657818315649447210270488856869873712 := by
  apply advance_unit_stretch 511512375371371147482657818315649447210270488856869873709 1023024750742742294965315636631298882476064311826325433843 3 (by decide) state_688.1 state_688.2 (by decide)
  · have hu : ∀ z : Fin 3, Nat.gcd (1023024750742742294965315636631298882476064311826325433843-(z:ℕ)) 3069074252228226884895946909893896659372669601366390615105 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_690 : a 511512375371371147482657818315649447210270488856869873713 = 1023024750742742294965315636631298882476064311826325433835 ∧ Prefix 511512375371371147482657818315649447210270488856869873713 := by
  exact advance_once 511512375371371147482657818315649447210270488856869873712 1023024750742742294965315636631298882476064311826325433840 1023024750742742294965315636631298882476064311826325433835 (by decide) state_689.1 state_689.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_691 : a 511512375371371147482657818315649447210270488856869873714 = 1023024750742742294965315636631298882476064311826325433832 ∧ Prefix 511512375371371147482657818315649447210270488856869873714 := by
  exact advance_once 511512375371371147482657818315649447210270488856869873713 1023024750742742294965315636631298882476064311826325433835 1023024750742742294965315636631298882476064311826325433832 (by decide) state_690.1 state_690.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_692 : a 511512375371371147482657818315649447210270488856869873864 = 1023024750742742294965315636631298882476064311826325433682 ∧ Prefix 511512375371371147482657818315649447210270488856869873864 := by
  apply advance_unit_stretch 511512375371371147482657818315649447210270488856869873714 1023024750742742294965315636631298882476064311826325433832 150 (by decide) state_691.1 state_691.2 (by decide)
  · have hu : ∀ z : Fin 150, Nat.gcd (1023024750742742294965315636631298882476064311826325433832-(z:ℕ)) 3069074252228226884895946909893896659372669601366390615093 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_693 : a 511512375371371147482657818315649447210270488856869873865 = 1023024750742742294965315636631298882476064311826325433519 ∧ Prefix 511512375371371147482657818315649447210270488856869873865 := by
  exact advance_once 511512375371371147482657818315649447210270488856869873864 1023024750742742294965315636631298882476064311826325433682 1023024750742742294965315636631298882476064311826325433519 (by decide) state_692.1 state_692.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_694 : a 511512375371371147482657818315649447210270488856869877068 = 1023024750742742294965315636631298882476064311826325430316 ∧ Prefix 511512375371371147482657818315649447210270488856869877068 := by
  apply advance_unit_stretch 511512375371371147482657818315649447210270488856869873865 1023024750742742294965315636631298882476064311826325433519 3203 (by decide) state_693.1 state_693.2 (by decide)
  · have hu : ∀ z : Fin 3203, Nat.gcd (1023024750742742294965315636631298882476064311826325433519-(z:ℕ)) 3069074252228226884895946909893896659372669601366390614769 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_695 : a 511512375371371147482657818315649447210270488856869877069 = 1023024750742742294965315636631298882476064311826325352629 ∧ Prefix 511512375371371147482657818315649447210270488856869877069 := by
  exact advance_once 511512375371371147482657818315649447210270488856869877068 1023024750742742294965315636631298882476064311826325430316 1023024750742742294965315636631298882476064311826325352629 (by decide) state_694.1 state_694.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_696 : a 511512375371371147482657818315649447210270488856869877070 = 1023024750742742294965315636631298882476064311826325352628 ∧ Prefix 511512375371371147482657818315649447210270488856869877070 := by
  apply advance_unit_stretch 511512375371371147482657818315649447210270488856869877069 1023024750742742294965315636631298882476064311826325352629 1 (by decide) state_695.1 state_695.2 (by decide)
  · have hu : ∀ z : Fin 1, Nat.gcd (1023024750742742294965315636631298882476064311826325352629-(z:ℕ)) 3069074252228226884895946909893896659372669601366390459397 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_697 : a 511512375371371147482657818315649447210270488856869877071 = 1023024750742742294965315636631298882476064311826325352625 ∧ Prefix 511512375371371147482657818315649447210270488856869877071 := by
  exact advance_once 511512375371371147482657818315649447210270488856869877070 1023024750742742294965315636631298882476064311826325352628 1023024750742742294965315636631298882476064311826325352625 (by decide) state_696.1 state_696.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_698 : a 511512375371371147482657818315649447210270488856870892513 = 1023024750742742294965315636631298882476064311826324337183 ∧ Prefix 511512375371371147482657818315649447210270488856870892513 := by
  apply advance_stretch 511512375371371147482657818315649447210270488856869877071 1023024750742742294965315636631298882476064311826325352625 1015442 (by decide) state_697.1 state_697.2 (by decide)
  · intro q hq hd
    change q ∣ 3069074252228226884895946909893896659372669601366390459393 at hd
    have he : 3069074252228226884895946909893896659372669601366390459393 = 2113603^1 * 18080747^1 * 4113658410867358109^1 * 19522677665697233410873397^1 := by norm_num
    rw [he] at hd
    simp only [hq.dvd_mul, or_assoc] at hd
    rcases hd with hd | hd | hd | hd
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_2113603 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_18080747 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_4113658410867358109 hd
      subst q
      decide
    · have heq := Nat.prime_eq_prime_of_dvd_pow hq prime_19522677665697233410873397 hd
      subst q
      decide
  · intro h
    norm_num at h

theorem state_699 : a 511512375371371147482657818315649447210270488856870892514 = 1023024750742742294965315636631298882476064311826322223580 ∧ Prefix 511512375371371147482657818315649447210270488856870892514 := by
  exact advance_once 511512375371371147482657818315649447210270488856870892513 1023024750742742294965315636631298882476064311826324337183 1023024750742742294965315636631298882476064311826322223580 (by decide) state_698.1 state_698.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_700 : a 511512375371371147482657818315649447210270488856870892572 = 1023024750742742294965315636631298882476064311826322223522 ∧ Prefix 511512375371371147482657818315649447210270488856870892572 := by
  apply advance_unit_stretch 511512375371371147482657818315649447210270488856870892514 1023024750742742294965315636631298882476064311826322223580 58 (by decide) state_699.1 state_699.2 (by decide)
  · have hu : ∀ z : Fin 58, Nat.gcd (1023024750742742294965315636631298882476064311826322223580-(z:ℕ)) 3069074252228226884895946909893896659372669601366386232189 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_701 : a 511512375371371147482657818315649447210270488856870892573 = 1023024750742742294965315636631298882476064311826322223425 ∧ Prefix 511512375371371147482657818315649447210270488856870892573 := by
  exact advance_once 511512375371371147482657818315649447210270488856870892572 1023024750742742294965315636631298882476064311826322223522 1023024750742742294965315636631298882476064311826322223425 (by decide) state_700.1 state_700.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_702 : a 511512375371371147482657818315649447210270488856870892583 = 1023024750742742294965315636631298882476064311826322223415 ∧ Prefix 511512375371371147482657818315649447210270488856870892583 := by
  apply advance_unit_stretch 511512375371371147482657818315649447210270488856870892573 1023024750742742294965315636631298882476064311826322223425 10 (by decide) state_701.1 state_701.2 (by decide)
  · have hu : ∀ z : Fin 10, Nat.gcd (1023024750742742294965315636631298882476064311826322223425-(z:ℕ)) 3069074252228226884895946909893896659372669601366386231997 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_703 : a 511512375371371147482657818315649447210270488856870892584 = 1023024750742742294965315636631298882476064311826322223402 ∧ Prefix 511512375371371147482657818315649447210270488856870892584 := by
  exact advance_once 511512375371371147482657818315649447210270488856870892583 1023024750742742294965315636631298882476064311826322223415 1023024750742742294965315636631298882476064311826322223402 (by decide) state_702.1 state_702.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_704 : a 511512375371371147482657818315649447210270488856870893166 = 1023024750742742294965315636631298882476064311826322222820 ∧ Prefix 511512375371371147482657818315649447210270488856870893166 := by
  apply advance_unit_stretch 511512375371371147482657818315649447210270488856870892584 1023024750742742294965315636631298882476064311826322223402 582 (by decide) state_703.1 state_703.2 (by decide)
  · have hu : ∀ z : Fin 582, Nat.gcd (1023024750742742294965315636631298882476064311826322223402-(z:ℕ)) 3069074252228226884895946909893896659372669601366386231973 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_705 : a 511512375371371147482657818315649447210270488856870893167 = 1023024750742742294965315636631298882476064311826322222129 ∧ Prefix 511512375371371147482657818315649447210270488856870893167 := by
  exact advance_once 511512375371371147482657818315649447210270488856870893166 1023024750742742294965315636631298882476064311826322222820 1023024750742742294965315636631298882476064311826322222129 (by decide) state_704.1 state_704.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_706 : a 511512375371371147482657818315649447210270488856870893168 = 1023024750742742294965315636631298882476064311826322222128 ∧ Prefix 511512375371371147482657818315649447210270488856870893168 := by
  apply advance_unit_stretch 511512375371371147482657818315649447210270488856870893167 1023024750742742294965315636631298882476064311826322222129 1 (by decide) state_705.1 state_705.2 (by decide)
  · have hu : ∀ z : Fin 1, Nat.gcd (1023024750742742294965315636631298882476064311826322222129-(z:ℕ)) 3069074252228226884895946909893896659372669601366386230593 = 1 := by decide +kernel
    intro z hz
    exact hu ⟨z,hz⟩
  · intro h
    norm_num at h

theorem state_707 : a 511512375371371147482657818315649447210270488856870893169 = 1023024750742742294965315636631298882476064311826322222115 ∧ Prefix 511512375371371147482657818315649447210270488856870893169 := by
  exact advance_once 511512375371371147482657818315649447210270488856870893168 1023024750742742294965315636631298882476064311826322222128 1023024750742742294965315636631298882476064311826322222115 (by decide) state_706.1 state_706.2
    (by norm_num) (by intro h; norm_num at h)

theorem state_708 : a 1534537126114113442447973454946948329686334800683193115284 = 0 ∧ Prefix 1534537126114113442447973454946948329686334800683193115284 := by
  apply advance_stretch 511512375371371147482657818315649447210270488856870893169 1023024750742742294965315636631298882476064311826322222115 1023024750742742294965315636631298882476064311826322222115 (by decide) state_707.1 state_707.2 (by decide)
  · intro q hq hd
    change q ∣ 3069074252228226884895946909893896659372669601366386230569 at hd
    have heq := (Nat.prime_dvd_prime_iff_eq hq prime_3069074252228226884895946909893896659372669601366386230569).mp hd
    subst q
    decide
  · intro _
    exact prime_3069074252228226884895946909893896659372669601366386230569

theorem verified_prefix : ∀ n : ℕ, 1 ≤ n → n ≤ 1534537126114113442447973454946948329686334800683193115284 → a n = 0 → (2*n+1).Prime := state_708.2

theorem final_zero : a 1534537126114113442447973454946948329686334800683193115284 = 0 := state_708.1
end CertifiedExtension

#print axioms CertifiedExtension.verified_prefix
#print axioms CertifiedExtension.final_zero


namespace Investigation
theorem verified_jump_chain_bound_89 (s j x C : ℕ) (hs : 1 ≤ s) (hz : a s = 0)
    (hc : JumpChain (2*s+1) j x C) (hj : j ≤ 89) :
    ¬ (3*x+C).Prime → (3*x+C).minFac ≤ x := by
  apply jump_chain_safe_of_prefix s j x C 1534537126114113442447973454946948329686334800683193115284 hs hz hc
  · calc
      3000*(2^j)^2 ≤ 3000*(2^89)^2 := by gcongr <;> omega
      _ ≤ 1534537126114113442447973454946948329686334800683193115284 := by norm_num
  · exact CertifiedExtension.verified_prefix

theorem main_iff_remaining_jump_chains_89 :
    (∀ n : ℕ, 1 ≤ n → a n = 0 → (2*n+1).Prime) ↔
    (∀ s j x C : ℕ, 1 ≤ s → a s = 0 → JumpChain (2*s+1) j x C →
      89 < j → ¬ (3*x+C).Prime → (3*x+C).minFac ≤ x) := by
  rw [main_iff_jump_chains]
  constructor
  · intro h s j x C hs hz hc _
    exact h s j x C hs hz hc
  · intro h s j x C hs hz hc
    by_cases hj : j ≤ 89
    · exact verified_jump_chain_bound_89 s j x C hs hz hc hj
    · exact h s j x C hs hz hc (by omega)
end Investigation
#print axioms Investigation.verified_jump_chain_bound_89
#print axioms Investigation.main_iff_remaining_jump_chains_89
