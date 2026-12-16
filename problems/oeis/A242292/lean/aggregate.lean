import oneclass
namespace PrimeCollision
open Finset
def smallPrimes (m B : ℕ) : Finset ℕ := m.primeFactors.filter (· ≤ B)
def smallPart (m B : ℕ) : ℕ := ∏ p ∈ smallPrimes m B, p ^ m.factorization p
theorem pi_bound (m : ℕ) : m * (2*4^m).primeCounting ≤ 5*4^m := by
  let S := (2*4^m).primesLE
  let big := S.filter fun p => ¬p < 2^m
  have hl : m * big.card ≤ 4 * 4^m := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    calc
      _ = ∏ _p ∈ big, 2^m := by rw [prod_const,pow_mul]
      _ ≤ ∏ p ∈ big, p := prod_le_prod' fun p hp => le_of_not_gt (mem_filter.mp hp).2
      _ ≤ ∏ p ∈ S, p := prod_le_prod_of_subset_of_one_le' (filter_subset _ _)
        (fun p hp _ => (Nat.prime_of_mem_primesLE hp).one_lt.le)
      _ ≤ 4^(2*4^m) := primorial_le_four_pow _
      _ = _ := by rw [show (4:ℕ)^(2*4^m) = (2^2)^(2*4^m) by rfl, ← pow_mul]; ring
  have hs : (S.filter fun p => p < 2^m).card ≤ 2^m := by
    conv_rhs => rw [← card_range (2^m)]
    exact card_le_card fun p hp => mem_range.mpr (mem_filter.mp hp).2
  have hsmall : m * (S.filter fun p => p < 2^m).card ≤ 4^m := by
    apply (Nat.mul_le_mul Nat.lt_two_pow_self.le hs).trans
    rw [← mul_pow]; exact le_rfl
  rw [← Nat.primesLE_card_eq_primeCounting,
    ← card_filter_add_card_filter_not (s := S) (fun p => p < 2^m), mul_add]
  exact (Nat.add_le_add hsmall hl).trans (by omega)
theorem two_part {n : ℕ} (hn : 0 < n) :
    2^(2^n-n).factorization 2 ≤ n := by
  have h1 := Nat.ordProj_dvd (2^n-n) 2
  have h2 := Nat.le_of_dvd (Nat.sub_pos_of_lt Nat.lt_two_pow_self) h1
  have h3 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (h2.trans (Nat.sub_le _ _))
  have h4 := Nat.dvd_sub (Nat.pow_dvd_pow 2 h3) h1
  rw [Nat.sub_sub_self Nat.lt_two_pow_self.le] at h4
  exact Nat.le_of_dvd hn h4


theorem eighth_power_log {m : ℕ} (hm : 128 ≤ m) : (4*m)^8 ≤ 2^m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have hu := Nat.pow_le_pow_left (show 128*(4*(m+1)) ≤ 129*(4*m) by omega) 8
    rw [mul_pow 128,mul_pow 129] at hu
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 128^8)
    refine hu.trans ((Nat.mul_le_mul (by decide : 129^8 ≤ 128^8*2) ih).trans_eq ?_)
    rw [mul_assoc,pow_succ' 2 m]

theorem cube_low {m p : ℕ} (hm : 128 ≤ m) (hp : p^8 < 2^(4*m)) :
    p^3*(4*m)^4 ≤ 4^m := by
  have hp' : p^2 ≤ 2^m := by
    apply le_of_not_gt
    intro h
    have h' := Nat.pow_lt_pow_left h (by decide : (4:ℕ) ≠ 0)
    rw [← pow_mul,← pow_mul,mul_comm m] at h'
    exact h'.not_ge hp.le
  apply le_of_not_gt
  intro h
  apply (Nat.pow_lt_pow_left h (by decide : (2:ℕ) ≠ 0)).not_ge
  rw [mul_pow,← pow_mul,← pow_mul,show 3*2 = 2*3 by rfl,pow_mul p 2]
  apply (Nat.mul_le_mul (Nat.pow_le_pow_left hp' 3) (eighth_power_log hm)).trans_eq
  rw [← pow_mul,← pow_add,show (4:ℕ) = 2^2 by rfl,← pow_mul,← pow_mul]
  congr 1
  ring

theorem low_bound {n p m : ℕ} (hm : 128 ≤ m) (hl : 4^m ≤ n) (hu : n ≤ 4^(2*m))
    (hp : p.Prime) (hpm : p ≤ 4^m) :
    p^(2^n-n).factorization p ≤ 2^(1300000000000*4^m) := by
  have hn : 0 < n := hp.pos.trans_le (hpm.trans hl)
  have h1 : 0 < 4*m := by omega
  have h2 : n ≤ 2^(4*m) := hu.trans_eq (by
    rw [show (4:ℕ) = 2^2 by rfl,← pow_mul]; congr 1; ring)
  have h3 : 4*m ≤ 4^m := by
    have he := eighth_power_log hm
    exact (Nat.le_self_pow (by decide : (8:ℕ) ≠ 0) _).trans
      (he.trans (Nat.pow_le_pow_left (by decide) _))
  rcases eq_or_ne p 2 with rfl|hp2
  · exact (two_part hn).trans (h2.trans (Nat.pow_le_pow_right (by decide)
      (h3.trans (Nat.le_mul_of_pos_left _ (by decide)))))
  by_cases h : p^8 < 2^(4*m)
  · apply (ZeroGrid.odd_prime_bound hn h1 h2 hp hp2 (hpm.trans hl)
      (Nat.ordProj_dvd _ _)).le.trans
    apply Nat.pow_le_pow_right (by decide)
    rw [mul_assoc]
    exact Nat.mul_le_mul (by decide)
      ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.sub_le _ _) 3)).trans (cube_low hm h))
  have hc := hp.coprime_iff_not_dvd.mpr (fun hd =>
    hp2 ((Nat.prime_two.dvd_iff_eq hp.ne_one).mp hd).symm)
  have he := (Nat.ModEq.pow_card_sub_one_eq_one hp hc.symm).symm
  have hd := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide))).mp he
  apply (ZeroGrid.linear_period hn h1 h2 hp hp2 (hpm.trans hl) hd (Nat.sub_pos_of_lt hp.one_lt)
    (by decide : 0 < 8) (le_of_not_gt h) (Nat.ordProj_dvd _ _)).trans
  apply Nat.pow_le_pow_right (by decide)
  norm_num
  omega



theorem low_mass {n m : ℕ} (hm : 128 ≤ m) (hl : 4^m ≤ n) (hu : n ≤ 4^(2*m)) :
    (smallPart (2^n-n) (4^m))^m ≤ 2^(6500000000000*(4^m)^2) := by
  let S := smallPrimes (2^n-n) (4^m)
  have hsub : S ⊆ (2*4^m).primesLE := by
    intro p hp
    obtain ⟨hp,hpm⟩ := mem_filter.mp hp
    exact Nat.mem_primesLE.mpr ⟨by omega,Nat.prime_of_mem_primeFactors hp⟩
  have hc : m*S.card ≤ 5*4^m := by
    have he := card_le_card hsub
    rw [Nat.primesLE_card_eq_primeCounting] at he
    exact (Nat.mul_le_mul_left _ he).trans (pi_bound m)
  unfold smallPart
  calc
    _ ≤ (∏ _p ∈ S, 2^(1300000000000*4^m))^m := by
      apply Nat.pow_le_pow_left
      apply prod_le_prod'
      intro p hp
      exact low_bound hm hl hu (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1) (mem_filter.mp hp).2
    _ = 2^((1300000000000*4^m)*(m*S.card)) := by rw [prod_const,← pow_mul,← pow_mul]; congr 1; ring
    _ ≤ _ := Nat.pow_le_pow_right (by decide)
      ((Nat.mul_le_mul_left _ hc).trans_eq (by ring))

theorem low_eighth {n m : ℕ} (hm : 2^50 ≤ m) (hl : 4^(2*m-2) < n) (hu : n ≤ 4^(2*m)) :
    (smallPart (2^n-n) (4^m))^8 < 2^n := by
  have hm' : 128 ≤ m := by omega
  have hl' : 4^m ≤ n := (Nat.pow_le_pow_right (by decide : 0 < 4) (by omega : m ≤ 2*m-2)).trans hl.le
  have hbig : (4^m)^2 < n*16 := by
    rw [← pow_mul,mul_comm m,← Nat.sub_add_cancel (by omega : 2 ≤ 2*m),pow_add]
    exact Nat.mul_lt_mul_of_pos_right hl (by decide)
  apply lt_of_not_ge
  intro h
  have h1 := Nat.pow_le_pow_left h m
  rw [← pow_mul,← pow_mul,mul_comm 8,pow_mul _ m] at h1
  have h2 := h1.trans (Nat.pow_le_pow_left (low_mass hm' hl' hu) _)
  rw [← pow_mul] at h2
  have h3 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h2
  have h4 := Nat.mul_le_mul_left n hm
  norm_num at h4
  nlinarith only [h3,h4,hbig]



theorem large_factor {n m : ℕ} (hm : 2^50 ≤ m) (hl : 4^(2*m-2) < n) (hu : n ≤ 4^(2*m)) :
    ∃ p : ℕ, p.Prime ∧ p ∣ 2^n-n ∧ n < p^2 := by
  by_contra! h
  have hn : 2 ≤ n := by have := Nat.one_le_pow (2*m-2) 4 (by decide); omega
  have h1 : smallPrimes (2^n-n) (4^m) = (2^n-n).primeFactors := by
    apply filter_true_of_mem
    intro p hp
    have hle := (h p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)).trans hu
    rw [mul_comm 2 m,pow_mul] at hle
    exact le_of_not_gt (fun he => (Nat.pow_lt_pow_left he (by decide : (2:ℕ) ≠ 0)).not_ge hle)
  have he := low_eighth hm hl hu
  unfold smallPart at he
  rw [h1,← Nat.prod_primeFactors_pow_factorization (Nat.sub_pos_of_lt Nat.lt_two_pow_self).ne'] at he
  have h2 : 2^(n-1) ≤ 2^n-n := by
    have h3 : n ≤ 2^(n-1) := by simpa [Nat.sub_add_cancel (by omega : 1 ≤ n)] using
      (show n-1+1 ≤ 2^(n-1) from Nat.lt_two_pow_self)
    have h4 : 2^n = 2^(n-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
    omega
  apply he.not_ge
  refine le_trans ?_ (Nat.pow_le_pow_left h2 8)
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

#print axioms low_eighth
#print axioms large_factor



