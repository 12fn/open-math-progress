
theorem part_eq (B z : ℕ) (hz : z ≠ 0) : smallPart z B = qPart B.primesLE z := by
  have hs : smallPrimes z B ⊆ B.primesLE := by
    intro p hp
    obtain ⟨hf,hb⟩ := mem_filter.mp hp
    exact Nat.mem_primesLE.mpr ⟨hb,Nat.prime_of_mem_primeFactors hf⟩
  apply prod_subset hs
  intro p h h'
  have ha := Nat.mem_primesLE.mp h
  have hd : ¬p ∣ z := fun hdiv => h' (mem_filter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨ha.2,hdiv,hz⟩,ha.1⟩)
  rw [Nat.factorization_eq_zero_of_not_dvd hd,pow_zero]

def medium (m n B : ℕ) : Finset ℕ :=
  ((2^n-n).primeFactors.filter fun p => 2*4^m < p ∧ p ≤ B)

theorem split_part {m n B : ℕ} (hB : 2*4^m ≤ B) :
    smallPart (2^n-n) B =
    qPart (medium m n B) (2^n-n) * qPart (2*4^m).primesLE (2^n-n) := by
  have hn := (Nat.sub_pos_of_lt (Nat.lt_two_pow_self (n := n))).ne'
  have hs : smallPrimes (2^n-n) (2*4^m) ⊆ smallPrimes (2^n-n) B := by
    intro p h
    obtain ⟨hf,h⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨hf,h.trans hB⟩
  have he : medium m n B = smallPrimes (2^n-n) B \ smallPrimes (2^n-n) (2*4^m) := by
    ext p
    simp only [medium, smallPrimes, mem_filter, mem_sdiff]
    rw [lt_iff_not_ge]
    tauto
  rw [← part_eq _ _ hn,he]
  exact (prod_sdiff (f := fun p => p^(2^n-n).factorization p) hs).symm

theorem medium_necessary (hc : okRelations = true)
    {m n D T : ℕ} (hm : 0 < m) (hx : 4^m ≤ n ∧ n < 2*4^m)
    (hlight : n ∉ heavy m) (hN : n ≤ T*D) (hD : 3 ≤ D) (hT : T ≤ n)
    (hnp : ¬∃ p, Prim n p) :
    2^(4^(m-1)-1) ≤ qPart (medium m n (2^D*n^T)) (2^n-n) ∧
    ∀ p ∈ medium m n (2^D*n^T), ∃ k : ℕ, 0 < k ∧ k < n ∧ p ∣ 2^k-k := by
  have hn : 0 < n := (by positivity : 0 < 4^m).trans_le hx.1
  have ht := Nat.pos_of_mul_pos_right (hn.trans_le hN)
  have hB : 2*4^m ≤ 2^D*n^T :=
    Nat.mul_le_mul (Nat.le_self_pow (by omega) _) (hx.1.trans (Nat.le_self_pow ht.ne' n))
  have hmass := uniform_part hc hn hN hD hT hnp
  rw [split_part hB] at hmass
  have hlt : qPart (2*4^m).primesLE (2^n-n) < 2^(4^(m-1)) :=
    lt_of_not_ge fun h => hlight (mem_filter.mpr ⟨mem_Ico.mpr hx,h⟩)
  constructor
  · by_contra! hmid
    have hlow : 2*n ≤ 2^n := by
      clear * - n
      induction n with
      | zero => decide
      | succ n ih =>
        rw [pow_succ]
        cases n with
        | zero => decide
        | succ n => omega
    have hx' : 4^(m-1)*4 ≤ n := by
      rw [← pow_succ,Nat.sub_add_cancel hm]; exact hx.1
    have hpow : 2^(n/2)*(2^(4^(m-1)-1)*2^(4^(m-1))) * 2 ≤ 2^n := by
      rw [← pow_add, ← pow_add, ← pow_succ]
      exact Nat.pow_le_pow_right (by decide) (by have : 0 < 4^(m-1) := pow_pos (by decide) _; omega)
    have h1 := Nat.mul_lt_mul_of_pos_left
      (Nat.mul_lt_mul_of_lt_of_le hmid hlt.le (by positivity)) (by positivity : 0 < 2^(n/2))
    omega
  · intro p hp
    have h := (mem_filter.mp hp).1
    by_contra! hbad
    exact hnp ⟨p,Nat.prime_of_mem_primeFactors h,Nat.dvd_of_mem_primeFactors h,hbad⟩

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

theorem heavy_sparse {m : ℕ} (hm : 0 < m) : m * (heavy m).card ≤ 6480*4^m := by
  apply (Nat.mul_le_mul_left m (heavy_card hm)).trans
  rw [mul_left_comm]
  exact (Nat.mul_le_mul_left _ (pi_bound m)).trans (by omega)
