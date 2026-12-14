import OMAStatements.S_oeis_a365339

namespace A365339Barrier

open OMA.S_oeis_a365339

/-- A new index whose totient reaches the old cutoff extends a longest subsequence. -/
theorem append_above_cutoff {a b : ℕ} (hab : a < b) (hφ : a ≤ b.totient) :
    g a < g b := by
  classical
  let sizes (n : ℕ) : Set ℕ := {k | ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 n ∧
    MonotoneOn Nat.totient (A : Set ℕ) ∧ A.card = k}
  have bound (n : ℕ) : BddAbove (sizes n) := by
    refine ⟨(Finset.Icc 1 n).card, ?_⟩
    rintro _ ⟨A, hA, _, rfl⟩
    exact Finset.card_le_card hA
  have hempty : 0 ∈ sizes a := by
    exact ⟨∅, by simp, fun _ hx => False.elim (Finset.notMem_empty _ hx), by simp⟩
  obtain ⟨A, hA, hm, hcard⟩ := Nat.sSup_mem ⟨0, hempty⟩ (bound a)
  have mem_bounds {x} (hx : x ∈ A) := Finset.mem_Icc.mp (hA hx)
  have hn : b ∉ A := fun hb => (Nat.not_le_of_gt hab) (mem_bounds hb).2
  have hsub : insert b A ⊆ Finset.Icc 1 b := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    · exact Finset.mem_Icc.mpr ⟨(mem_bounds hx).1, (mem_bounds hx).2.trans hab.le⟩
  have hmono : MonotoneOn Nat.totient (↑(insert b A) : Set ℕ) := by
    intro x hx y hy hxy
    rcases Finset.mem_insert.mp hx with hxb | hxa
    · rcases Finset.mem_insert.mp hy with hyb | hya
      · simp [hxb, hyb]
      · exact False.elim ((Nat.not_le_of_gt hab) (hxb ▸ hxy.trans (mem_bounds hya).2))
    · rcases Finset.mem_insert.mp hy with hyb | hya
      · rw [hyb]
        exact (Nat.totient_le x).trans ((mem_bounds hxa).2.trans hφ)
      · exact hm hxa hya hxy
  have hlen : (insert b A).card ≤ g b :=
    le_csSup (bound b) ⟨insert b A, hsub, hmono, rfl⟩
  change A.card = g a at hcard
  rw [Finset.card_insert_of_notMem hn, hcard] at hlen
  exact hlen

/-- The exact formula forces a prime in the interval associated to a prime square. -/
theorem prime_below_large_prime_square
    (h : ∀ n : ℕ, 31957 ≤ n → g n = Nat.primeCounting n + 64)
    {p : ℕ} (hp : p.Prime) (hlarge : 181 ≤ p) :
    ∃ q : ℕ, q.Prime ∧ p * (p - 1) < q ∧ q < p ^ 2 := by
  have hseed : 31957 ≤ p * (p - 1) := calc
    31957 ≤ 181 * 180 := by decide
    _ ≤ p * (p - 1) := Nat.mul_le_mul hlarge (by omega)
  have hlt : p * (p - 1) < p ^ 2 := by
    rw [pow_two]
    exact Nat.mul_lt_mul_of_pos_left (by omega) hp.pos
  have hφ : p * (p - 1) = (p ^ 2).totient := by
    simpa using (Nat.totient_prime_pow_succ hp 1).symm
  have hg := append_above_cutoff hlt hφ.le
  rw [h _ hseed, h _ (hseed.trans hlt.le)] at hg
  have hc : (Nat.primesLE (p * (p - 1))).card < (Nat.primesLE (p ^ 2)).card := by
    simp only [Nat.primesLE_card_eq_primeCounting]
    omega
  obtain ⟨q, hq, hout⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  obtain ⟨hqb, hqprime⟩ := Nat.mem_primesLE.mp hq
  have hne : q ≠ p ^ 2 := by
    rintro rfl
    exact Nat.Prime.not_prime_pow (by decide : 2 ≤ 2) hqprime
  exact ⟨q, hqprime, lt_of_not_ge (fun hqa => hout (Nat.mem_primesLE.mpr ⟨hqa, hqprime⟩)),
    lt_of_le_of_ne hqb hne⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem small_offsets (p : ℕ) (hsmall : p < 181) (hp : p.Prime) :
    ∃ j : ℕ, 0 < j ∧ j < p ∧ (p * (p - 1) + j).Prime := by
  interval_cases p <;> first | exact absurd hp (by decide) | skip
  · exact ⟨1, by decide, by decide, by norm_num1⟩
  · exact ⟨1, by decide, by decide, by norm_num1⟩
  · exact ⟨3, by decide, by decide, by norm_num1⟩
  · exact ⟨1, by decide, by decide, by norm_num1⟩
  · exact ⟨3, by decide, by decide, by norm_num1⟩
  · exact ⟨1, by decide, by decide, by norm_num1⟩
  · exact ⟨5, by decide, by decide, by norm_num1⟩
  · exact ⟨5, by decide, by decide, by norm_num1⟩
  · exact ⟨3, by decide, by decide, by norm_num1⟩
  · exact ⟨9, by decide, by decide, by norm_num1⟩
  · exact ⟨7, by decide, by decide, by norm_num1⟩
  · exact ⟨29, by decide, by decide, by norm_num1⟩
  · exact ⟨17, by decide, by decide, by norm_num1⟩
  · exact ⟨5, by decide, by decide, by norm_num1⟩
  · exact ⟨17, by decide, by decide, by norm_num1⟩
  · exact ⟨11, by decide, by decide, by norm_num1⟩
  · exact ⟨11, by decide, by decide, by norm_num1⟩
  · exact ⟨11, by decide, by decide, by norm_num1⟩
  · exact ⟨1, by decide, by decide, by norm_num1⟩
  · exact ⟨3, by decide, by decide, by norm_num1⟩
  · exact ⟨5, by decide, by decide, by norm_num1⟩
  · exact ⟨1, by decide, by decide, by norm_num1⟩
  · exact ⟨17, by decide, by decide, by norm_num1⟩
  · exact ⟨9, by decide, by decide, by norm_num1⟩
  · exact ⟨7, by decide, by decide, by norm_num1⟩
  · exact ⟨3, by decide, by decide, by norm_num1⟩
  · exact ⟨7, by decide, by decide, by norm_num1⟩
  · exact ⟨9, by decide, by decide, by norm_num1⟩
  · exact ⟨5, by decide, by decide, by norm_num1⟩
  · exact ⟨3, by decide, by decide, by norm_num1⟩
  · exact ⟨5, by decide, by decide, by norm_num1⟩
  · exact ⟨3, by decide, by decide, by norm_num1⟩
  · exact ⟨5, by decide, by decide, by norm_num1⟩
  · exact ⟨1, by decide, by decide, by norm_num1⟩
  · exact ⟨11, by decide, by decide, by norm_num1⟩
  · exact ⟨1, by decide, by decide, by norm_num1⟩
  · exact ⟨7, by decide, by decide, by norm_num1⟩
  · exact ⟨1, by decide, by decide, by norm_num1⟩
  · exact ⟨11, by decide, by decide, by norm_num1⟩
  · exact ⟨3, by decide, by decide, by norm_num1⟩
  · exact ⟨11, by decide, by decide, by norm_num1⟩

theorem upper_oppermann_at_primes_of_formula
    (h : type_of% @OMA.S_oeis_a365339.main) {p : ℕ} (hp : p.Prime) :
    ∃ q : ℕ, q.Prime ∧ p * (p - 1) < q ∧ q < p ^ 2 := by
  by_cases hlarge : 181 ≤ p
  · exact prime_below_large_prime_square h hp hlarge
  · obtain ⟨j, hjpos, hjlt, hq⟩ := small_offsets p (by omega) hp
    refine ⟨p * (p - 1) + j, hq, by omega, ?_⟩
    have hsucc : p - 1 + 1 = p := Nat.sub_add_cancel hp.pos
    calc
      p * (p - 1) + j < p * (p - 1) + p := by omega
      _ = p * (p - 1 + 1) := by ring
      _ = p ^ 2 := by rw [hsucc, pow_two]

/-- Legendre's conjecture for all prime upper-square indices. -/
theorem legendre_at_primes_of_formula (h : type_of% @OMA.S_oeis_a365339.main)
    {p : ℕ} (hp : p.Prime) : ∃ q : ℕ, q.Prime ∧ (p - 1) ^ 2 < q ∧ q < p ^ 2 := by
  obtain ⟨q, hq, hlo, hhi⟩ := upper_oppermann_at_primes_of_formula h hp
  refine ⟨q, hq, lt_of_le_of_lt ?_ hlo, hhi⟩
  rw [pow_two]
  exact Nat.mul_le_mul_right _ (Nat.sub_le p 1)

end A365339Barrier
