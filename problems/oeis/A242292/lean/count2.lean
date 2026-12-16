import agg2
namespace PrimeCollision
open Finset OMA.S_oeis_a242292
def oddCount (m : ℕ) := ∑ p ∈ m.primeFactors.erase 2, m.factorization p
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

end PrimeCollision

