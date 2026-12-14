import Mathlib

/-! Salvage for OEIS A247253 (primes in the Yellowstone permutation). The definitions are copied
verbatim from the statement file so that this file checks on its own.

* `smaller_prime_seen`: when a prime `p` first divides a term, every smaller prime already divides
  an earlier term (the observation is recorded in the desk notes by @allgrit; the proof below was
  written independently). This orders the first appearances of primes as *factors*.
* `all_primes_occur_of_main`: the target implies that every prime is a term. -/

namespace OMA.S_oeis_a247253
noncomputable def next (L : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ L ∧ Nat.gcd m (L.getD 0 0) = 1 ∧ 1 < Nat.gcd m (L.getD 1 0)}
noncomputable def terms : ℕ → List ℕ
  | 0 => [3, 2, 1]
  | k + 1 => next (terms k) :: terms k
noncomputable def yellowstone (n : ℕ) : ℕ := (terms n).reverse.getD (n - 1) 0
noncomputable def idx (p : ℕ) : ℕ := sInf {i : ℕ | 1 ≤ i ∧ yellowstone i = p}
end OMA.S_oeis_a247253

namespace YellowstoneFactors
open OMA.S_oeis_a247253

theorem getD_mem_or_zero (L : List ℕ) (i : ℕ) : L.getD i 0 ∈ L ∨ L.getD i 0 = 0 := by
  by_cases h : i < L.length
  · left
    rw [List.getD_eq_getElem _ _ h]
    exact List.getElem_mem h
  · right
    exact List.getD_eq_default _ _ (by omega)

/-- If the prime `p` divides the next term but no earlier term, then every smaller prime `q`
divides some earlier term. -/
theorem smaller_prime_seen (L : List ℕ) (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hqp : q < p)
    (hpos : 0 < next L) (hdvd : p ∣ next L) (hnew : ∀ x ∈ L, ¬ p ∣ x) :
    ∃ x ∈ L, q ∣ x := by
  by_contra hcon
  push Not at hcon
  set S : Set ℕ := {m : ℕ | 0 < m ∧ m ∉ L ∧ Nat.gcd m (L.getD 0 0) = 1 ∧
    1 < Nat.gcd m (L.getD 1 0)} with hS
  have hne : S.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have : next L = 0 := by unfold next; rw [← hS, h]; exact Nat.sInf_empty
    omega
  have hmem : next L ∈ S := Nat.sInf_mem hne
  obtain ⟨b, hb⟩ := hdvd
  obtain ⟨-, -, hc0, hc1⟩ := hmem
  rw [hb] at hc0 hc1
  have hbpos : 0 < b := by
    rcases Nat.eq_zero_or_pos b with h | h
    · rw [h, mul_zero] at hb; omega
    · exact h
  have hqb : q * b ∈ S := by
    refine ⟨Nat.mul_pos hq.pos hbpos, ?_, ?_, ?_⟩
    · intro h
      exact hcon _ h (dvd_mul_right q b)
    · rcases getD_mem_or_zero L 0 with h | h
      · have h1 : Nat.Coprime q (L.getD 0 0) := (Nat.Prime.coprime_iff_not_dvd hq).mpr (hcon _ h)
        have h2 : Nat.Coprime b (L.getD 0 0) := Nat.Coprime.coprime_mul_left hc0
        exact Nat.Coprime.mul_left h1 h2
      · rw [h, Nat.gcd_zero_right] at hc0
        have := hp.two_le
        nlinarith
    · rcases getD_mem_or_zero L 1 with h | h
      · have h1 : Nat.Coprime p (L.getD 1 0) := (Nat.Prime.coprime_iff_not_dvd hp).mpr (hnew _ h)
        rw [Nat.Coprime.gcd_mul_left_cancel b h1] at hc1
        have hd : Nat.gcd b (L.getD 1 0) ∣ Nat.gcd (q * b) (L.getD 1 0) :=
          Nat.gcd_dvd_gcd_of_dvd_left _ (dvd_mul_left b q)
        have hpos' : 0 < Nat.gcd (q * b) (L.getD 1 0) :=
          Nat.gcd_pos_of_pos_left _ (Nat.mul_pos hq.pos hbpos)
        exact lt_of_lt_of_le hc1 (Nat.le_of_dvd hpos' hd)
      · rw [h, Nat.gcd_zero_right]
        have := hq.two_le
        nlinarith
  have hle : next L ≤ q * b := Nat.sInf_le hqb
  rw [hb] at hle
  have : q * b < p * b := Nat.mul_lt_mul_of_pos_right hqp hbpos
  omega

/-- The target implies that every prime occurs as a term (at a positive index). -/
theorem all_primes_occur_of_main
    (main : ∀ n : ℕ, 1 ≤ n → idx (Nat.nth Nat.Prime (n - 1)) < idx (Nat.nth Nat.Prime n))
    (n : ℕ) (hn : 1 ≤ n) : ∃ i, 1 ≤ i ∧ yellowstone i = Nat.nth Nat.Prime n := by
  have h := main n hn
  have hpos : 0 < idx (Nat.nth Nat.Prime n) := by omega
  by_contra hcon
  have : {i : ℕ | 1 ≤ i ∧ yellowstone i = Nat.nth Nat.Prime n} = ∅ := by
    ext i
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hi
    exact hcon ⟨i, hi⟩
  unfold idx at hpos
  rw [this, Nat.sInf_empty] at hpos
  omega

end YellowstoneFactors
