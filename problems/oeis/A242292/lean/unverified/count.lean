
def oddCount (m : ℕ) := ∑ p ∈ m.primeFactors.erase 2, m.factorization p

theorem two_part {n : ℕ} (hn : 0 < n) :
    2^(2^n-n).factorization 2 ≤ n := by
  have h1 := Nat.ordProj_dvd (2^n-n) 2
  have h2 := Nat.le_of_dvd (Nat.sub_pos_of_lt Nat.lt_two_pow_self) h1
  have h3 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (h2.trans (Nat.sub_le _ _))
  have h4 := Nat.dvd_sub (Nat.pow_dvd_pow 2 h3) h1
  rw [Nat.sub_sub_self Nat.lt_two_pow_self.le] at h4
  exact Nat.le_of_dvd hn h4

theorem odd_part_bound {n B r : ℕ} (hn : 0 < n) (hB : 0 < B)
    (hr : oddCount (2^n-n) ≤ r) :
    smallPart (2^n-n) B ≤ n*B^r := by
  let z := 2^n-n
  let S := smallPrimes z B
  let f (p : ℕ) := p ^ z.factorization p
  have hf : 0 < f 2 := by unfold f; positivity
  have hsep : smallPart z B ≤ f 2 * ∏ p ∈ S.erase 2, f p := by
    by_cases h2 : 2 ∈ S
    · exact le_of_eq (mul_prod_erase _ _ h2).symm
    · rw [erase_eq_of_notMem h2]
      exact Nat.le_mul_of_pos_left _ hf
  have hs : S.erase 2 ⊆ z.primeFactors.erase 2 := erase_subset_erase _ (filter_subset _ _)
  apply hsep.trans
  apply Nat.mul_le_mul (two_part hn)
  calc
    _ ≤ ∏ p ∈ S.erase 2, B ^ z.factorization p := by
      apply prod_le_prod'
      intro p hp
      exact Nat.pow_le_pow_left (mem_filter.mp (mem_erase.mp hp).2).2 _
    _ = B^(∑ p ∈ S.erase 2, z.factorization p) := prod_pow_eq_pow_sum _ _ _
    _ ≤ _ := Nat.pow_le_pow_right hB ((sum_le_sum_of_subset hs).trans hr)

theorem prefix_relation_bound (hc : okRelations = true)
    {n D T : ℕ} (hn : 0 < n) (hn24 : n ≤ 2^24)
    (hN : n ≤ T*D) (hD : 3 ≤ D) (hT : T ≤ n)
    (h : ¬ ∃ p : ℕ, Prim n p) :
    2^n-n ≤ smallPart (2^n-n) (2^D*n^T) := by
  have hq := cover_part (m := 2^n-n) (B := 2^D*n^T)
    (Nat.sub_pos_of_lt Nat.lt_two_pow_self) (by decide : 0 < 1)
  rw [one_mul] at hq
  apply hq
  intro p v hp hpB hpn _
  exfalso
  obtain ⟨k,hk,hkn,hpk⟩ : ∃ k : ℕ, 0 < k ∧ k < n ∧ p ∣ 2^k-k := by
    by_contra! hh
    exact h ⟨p,hp,hpn,hh⟩
  obtain ⟨hpow,hrel,_⟩ := large_prime_structure hk hkn hpk hpn hN hD hp hT hpB
  apply hpow
  refine ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd hn.ne' ?_⟩
  intro q hprime hd
  by_contra he
  exact no_small_relation hc hrel hprime
    (fun hd' => he ((Nat.prime_two.dvd_iff_eq hprime.ne_one).mp hd').symm) hd hn24


theorem count_consequence {n L T D A r : ℕ} (hn : 0 < n) (hl : n ≤ 2^L)
    (hr : oddCount (2^n-n) ≤ r)
    (hbound : 2^n-n ≤ 2^A * smallPart (2^n-n) (2^D*n^T)) :
    n ≤ A + (L + (D+L*T)*r) + 1 := by
  have h2 : 2*n ≤ 2^n := by
    clear * - n
    induction n with
    | zero => decide
    | succ n ih =>
      rw [pow_succ]
      cases n with
      | zero => decide
      | succ n => omega
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  calc
    _ ≤ (2^n-n)*2 := by omega
    _ ≤ 2^A * smallPart (2^n-n) (2^D*n^T) * 2 := Nat.mul_le_mul_right _ hbound
    _ ≤ 2^A * (n * (2^D*n^T)^r) * 2 := Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (odd_part_bound hn (by positivity) hr))
    _ ≤ 2^A * (2^L * (2^D*(2^L)^T)^r) * 2 := by gcongr
    _ = _ := by rw [← pow_mul, ← pow_add, ← pow_mul, ← pow_add, ← pow_add, ← pow_succ]

theorem affine_log {n u v j : ℕ}
    (hb : u*(j+1)+v < 2^j) (hn : 2^j ≤ n) :
    u*(Nat.log 2 n+1)+v < n := by
  have hh : ∀ d : ℕ, j ≤ d → u*(d+1)+v < 2^d := by
    intro d hd
    induction d, hd using Nat.le_induction with
    | base => exact hb
    | succ d hd ih =>
      rw [pow_succ]
      have h1 := Nat.le_mul_of_pos_right u (by omega : 0 < d+1)
      rw [Nat.mul_succ u (d+1)]
      omega
  exact (hh _ (Nat.le_log_of_pow_le (by decide) hn)).trans_le
    (Nat.pow_log_le_self _ ((by positivity : 0 < 2^j).trans_le hn).ne')

theorem odd_factors_32 (hc : okRelations = true)
    {n : ℕ} (hn : 65536 < n) (h : ¬ ∃ p : ℕ, Prim n p) :
    32 ≤ oddCount (2^n-n) := by
  by_contra! hr
  have hr31 : oddCount (2^n-n) ≤ 31 := by omega
  have hn0 : 0 < n := by omega
  have hl : n ≤ 2^(Nat.log 2 n+1) := (Nat.lt_pow_succ_log_self (by decide) _).le
  by_cases hsmall : n ≤ 2^24
  · have hb := prefix_relation_bound hc hn0 hsmall
      (by omega : n ≤ 62 * (n/62+1)) (by omega) (by omega) h
    have h1 := count_consequence (A := 0) hn0 hl hr31 (by simpa using hb)
    have h2 := affine_log (u := 3846) (v := 64) (j := 16) (by decide)
      (show 2^16 ≤ n by omega)
    omega
  · have hb := uniform_part hc hn0
      (by omega : n ≤ 124 * (n/124+1)) (by omega) (by omega) h
    have h1 := count_consequence hn0 hl hr31 hb
    have h2 := affine_log (u := 15380) (v := 128) (j := 24) (by decide)
      (show 2^24 ≤ n by omega)
    omega



theorem div_choice {n T : ℕ} (ht : 0 < T) (h : 3*T ≤ n) :
    n ≤ T*(n/T+1) ∧ 3 ≤ n/T+1 ∧ T ≤ n ∧ T*(n/T+1) ≤ n+T := by
  have hu := Nat.lt_mul_div_succ n ht
  have hd := (Nat.le_div_iff_mul_le ht).mpr h
  have h1 := Nat.mul_div_le n T
  rw [Nat.mul_succ] at hu ⊢
  omega

theorem growing_bound (hc : okRelations = true) {n L r : ℕ} (hn : 0 < n)
    (hl : n ≤ 2^L) (hr : 0 < r) (hcount : oddCount (2^n-n) ≤ r)
    (h : ¬∃ p : ℕ, Prim n p) :
    n ≤ (16*r^2+4)*L + 4*r+4 := by
  have hL : n ≤ 1 ∨ 0 < L := by
    rcases Nat.eq_zero_or_pos L with he|he
    · simpa [he] using hl
    · exact Or.inr he
  rcases hL with h1|h1
  · omega
  by_cases hsmall : 3*(4*r) ≤ n
  · obtain ⟨hN,hD,hT,hT'⟩ := div_choice (by omega) hsmall
    have hbound := uniform_part hc hn hN hD hT h
    have h2 := count_consequence hn hl hcount hbound
    linarith only [h2,hT',show 2*(n/2) ≤ n by omega]
  · have hh := Nat.le_mul_of_pos_right (16*r^2+4) h1
    nlinarith only [hh,hsmall,hr]

theorem growing_prefix (hc : okRelations = true) {n L r : ℕ} (hn : 0 < n)
    (hl : n ≤ 2^L) (hr : 0 < r) (hcount : oddCount (2^n-n) ≤ r)
    (hsmall : n ≤ 2^24) (h : ¬∃ p : ℕ, Prim n p) :
    n ≤ (4*r^2+2)*L + 2*r+2 := by
  rcases Nat.eq_zero_or_pos L with rfl|hL
  · simp at hl; omega
  by_cases hs : 3*(2*r) ≤ n
  · obtain ⟨hN,hD,hT,hT'⟩ := div_choice (by omega) hs
    have hbound := prefix_relation_bound hc hn hsmall hN hD hT h
    have h2 := count_consequence (A := 0) hn hl hcount (by simpa using hbound)
    linarith only [h2,hT']
  · have hh := Nat.le_mul_of_pos_right (4*r^2+2) hL
    nlinarith only [hh,hs,hr]


