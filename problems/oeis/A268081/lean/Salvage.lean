import Mathlib

/-!
# OEIS A268081: a(n) = 2 infinitely often

Source: https://oeis.org/A268081

Credit: @max-otc

Claim: a(n) = 2 for infinitely many n, where a(n) is the least positive integer k such that 3^n-1 and k^n-1 are relatively prime (offset 1).
Conventions: n ≥ 1. The natural-number subtraction is safe because 3^n ≥ 1 and k^n ≥ 1 for k ≥ 1.
The claim is the conjecture referenced from A086892, as quoted in the comments of A268081.
-/

namespace OMA.S_oeis_a268081

/-- `a n` is the least positive integer `k` with `gcd (3^n - 1) (k^n - 1) = 1`. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ Nat.gcd (3 ^ n - 1) (k ^ n - 1) = 1}

lemma gcd_eq_one_of_a_eq_two {n : ℕ} (h : a n = 2) :
    Nat.gcd (2 ^ n - 1) (3 ^ n - 1) = 1 := by
  let S := {k : ℕ | 0 < k ∧ Nat.gcd (3 ^ n - 1) (k ^ n - 1) = 1}
  change sInf S = 2 at h
  have hs : S.Nonempty := by
    by_contra he
    rw [Set.not_nonempty_iff_eq_empty.mp he, Nat.sInf_empty] at h
    contradiction
  have hm := Nat.sInf_mem hs
  rw [h] at hm
  rw [Nat.gcd_comm]
  exact hm.2

lemma a_eq_two_of_gcd_eq_one {n : ℕ} (hn : 1 ≤ n)
    (h : Nat.gcd (2 ^ n - 1) (3 ^ n - 1) = 1) : a n = 2 := by
  let S := {k : ℕ | 0 < k ∧ Nat.gcd (3 ^ n - 1) (k ^ n - 1) = 1}
  have h2 : 2 ∈ S := ⟨by decide, (Nat.gcd_comm _ _).trans h⟩
  change sInf S = 2
  apply le_antisymm (Nat.sInf_le h2)
  obtain ⟨hpos, hg⟩ := Nat.sInf_mem (show S.Nonempty from ⟨2, h2⟩)
  by_contra hlt
  have he : sInf S = 1 := by omega
  rw [he, one_pow, Nat.sub_self, Nat.gcd_zero_right] at hg
  have hp : 3 ^ 1 ≤ (3 : ℕ) ^ n := Nat.pow_le_pow_right (by decide) hn
  norm_num at hp
  omega

theorem a268081_set_eq_a086892 :
    {n : ℕ | 1 ≤ n ∧ a n = 2} =
      {n : ℕ | 1 ≤ n ∧ Nat.gcd (2 ^ n - 1) (3 ^ n - 1) = 1} := by
  ext n
  exact ⟨fun h => ⟨h.1, gcd_eq_one_of_a_eq_two h.2⟩,
    fun h => ⟨h.1, a_eq_two_of_gcd_eq_one h.1 h.2⟩⟩

theorem a268081_iff_ailon_rudnick_two_three :
    Set.Infinite {n : ℕ | 1 ≤ n ∧ a n = 2} ↔
      Set.Infinite {n : ℕ | 1 ≤ n ∧ Nat.gcd (2 ^ n - 1) (3 ^ n - 1) = 1} := by
  rw [a268081_set_eq_a086892]

end OMA.S_oeis_a268081

#print axioms OMA.S_oeis_a268081.a268081_iff_ailon_rudnick_two_three
