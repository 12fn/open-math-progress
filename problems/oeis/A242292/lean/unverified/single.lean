import count2
import perfect

namespace PrimeCollision
open Finset OMA.S_oeis_a242292

theorem separated_power {a n y v L q : ℕ} (hl : 2 ≤ L) (hnL : n ≤ 2^L)
    (hy : 2 ≤ y) (hq : q.Prime) (hqp : q ∣ y) (hq2 : ¬ q ∣ 2)
    (h : 2^n-n = 2^a*y^v) :
    v < 2^40*L^2 := by
  have ha : a ≤ n := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.le_mul_of_pos_right (2^a) (by positivity : 0 < y^v)).trans
      (h.symm.trans_le (Nat.sub_le _ _)))
  have he : 2^a*2^(n-a) = 2^n := by rw [← pow_add,Nat.add_sub_of_le ha]
  have hu : y^v ≤ 2^(n-a) := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^a)
    rw [he,← h]
    exact Nat.sub_le _ _
  have hb : 2^(n-a) - y^v ≤ n := by
    apply (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^a)).trans
    rw [Nat.mul_sub,he,← h,Nat.sub_sub_self Nat.lt_two_pow_self.le]
  exact RealGrid.near_power hl ((Nat.sub_le n a).trans hnL) hy hq hqp hq2 hu (hb.trans hnL)

theorem two_odd_decomposition {z p : ℕ} (hz : z ≠ 0) (he : z.primeFactors.erase 2 = {p}) :
    z = 2^(z.factorization 2)*p^(oddCount z) := by
  unfold oddCount
  rw [he,sum_singleton]
  have h := Nat.prod_primeFactors_pow_factorization hz
  by_cases h2 : 2 ∈ z.primeFactors
  · rw [← mul_prod_erase _ _ h2,he,prod_singleton] at h
    exact h
  · have h0 : z.factorization 2 = 0 := by
      by_contra hn
      exact h2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
        (Nat.prime_two.dvd_iff_one_le_factorization hz).mpr (by omega),hz⟩)
    rw [erase_eq_of_notMem h2] at he
    rw [he,prod_singleton] at h
    rwa [h0,pow_zero,one_mul]

theorem one_odd_count {n L : ℕ} (hl : 2 ≤ L) (hnL : n ≤ 2^L)
    (hc : ((2^n-n).primeFactors.erase 2).card ≤ 1) :
    oddCount (2^n-n) ≤ 2^40*L^2 := by
  rcases Nat.eq_zero_or_pos ((2^n-n).primeFactors.erase 2).card with he|he
  · simp [oddCount,card_eq_zero.mp he]
  obtain ⟨p,hp⟩ := card_eq_one.mp (show ((2^n-n).primeFactors.erase 2).card = 1 by omega)
  have hmem : p ∈ (2^n-n).primeFactors.erase 2 := hp.symm ▸ mem_singleton_self _
  obtain ⟨hp2,hp'⟩ := mem_erase.mp hmem
  have hpr := Nat.prime_of_mem_primeFactors hp'
  have hh : ¬ p ∣ 2 := fun hd => hp2 ((Nat.prime_two.dvd_iff_eq hpr.ne_one).mp hd).symm
  exact (separated_power hl hnL hpr.two_le hpr (dvd_refl p) hh
    (two_odd_decomposition (Nat.sub_pos_of_lt Nat.lt_two_pow_self).ne' hp)).le



theorem fifth_log {l : ℕ} (hl : 128 ≤ l) : 2^85 * (l+1)^5 < 2^l := by
  induction l,hl using Nat.le_induction with
  | base => decide
  | succ l hl ih =>
    have h := Nat.pow_le_pow_left (by omega : 128*(l+1+1) ≤ 129*(l+1)) 5
    rw [mul_pow 128,mul_pow 129] at h
    have h2 := (h.trans (Nat.mul_le_mul_right _ (by decide : 129^5 ≤ 128^5*2)))
    apply Nat.lt_of_mul_lt_mul_left (a := 128^5)
    rw [pow_succ 2 l]
    nlinarith only [Nat.mul_le_mul_left (2^85) h2,ih]

theorem count_large {L : ℕ} (hl : 2 ≤ L) :
    (16*(2^40*L^2)^2+4)*L + 4*(2^40*L^2)+4 ≤ 2^85*L^5 := by
  have hh := Nat.pow_le_pow_right (by omega : 0 < L) (by decide : 2 ≤ 5)
  have h1 : L ≤ L^2 := Nat.le_self_pow (by decide) _
  nlinarith only [h1,hh,hl]

theorem primitive_of_one_odd (hc : okRelations = true) {n : ℕ}
    (hn : 2^128 ≤ n) (h : ((2^n-n).primeFactors.erase 2).card ≤ 1) :
    ∃ p : ℕ, Prim n p := by
  have hn' : 0 < n := lt_of_lt_of_le (by decide) hn
  let L := Nat.log 2 n+1
  have hlog := Nat.le_log_of_pow_le (by decide : 1 < 2) hn
  have hl : 2 ≤ L := by unfold L; omega
  have hnL : n ≤ 2^L := (Nat.lt_pow_succ_log_self (by decide) _).le
  by_contra hbad
  have hu := growing_bound hc hn' hnL (by positivity) (one_odd_count hl hnL h) hbad
  exact ((hu.trans (count_large hl)).trans_lt (fifth_log hlog)).not_ge (Nat.pow_log_le_self _ hn'.ne')

#print axioms primitive_of_one_odd
end PrimeCollision

