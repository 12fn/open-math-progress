import Mathlib

/-!
# OEIS A225538: reverse-and-add-one process, least n with no palindrome

Source: https://oeis.org/A225538
Credit: @max-otc

Claim (Peter J. C. Moses): the least n with a(n) = 0 are 1895, 1985, 2894, 2984, 3893, 3983.
Stated as: for every n ≤ 3983, a(n) = 0 holds iff n is one of these six numbers.
Conventions: offset 0; n_1 = f(n), n_m = f(n_{m-1}) with f(k) = k+1 + rev(k+1); a(n) is the least m ≥ 1
with n_m a palindrome in base 10, or 0 if there is none.
-/

namespace OMA.S_oeis_a225538

/-- Decimal reversal of a natural number. -/
def rev (k : ℕ) : ℕ := Nat.ofDigits 10 (Nat.digits 10 k).reverse

/-- One step: k ↦ (k+1) + rev(k+1). -/
def step (k : ℕ) : ℕ := (k + 1) + rev (k + 1)

/-- Base-10 palindrome predicate. -/
def IsPal (k : ℕ) : Prop := (Nat.digits 10 k).reverse = Nat.digits 10 k

/-- A225538: least m ≥ 1 with step^[m] n a palindrome, or 0 if none exists. -/
noncomputable def a (n : ℕ) : ℕ := by
  classical
  exact if h : ∃ m, 1 ≤ m ∧ IsPal (step^[m] n) then Nat.find h else 0

end OMA.S_oeis_a225538

open OMA.S_oeis_a225538


namespace HistogramInvestigation

def pairHistogram (u : Nat) : Multiset Nat :=
  ((Nat.digits 10 u).zipWith (· + ·) (Nat.digits 10 u).reverse : List Nat)

theorem same_pair_histogram : pairHistogram 8878 = pairHistogram 7798 := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem swapped_first_pal : IsPal (step^[15] 7797) := by
  unfold IsPal
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem swapped_no_earlier : ∀ k : Fin 14, ¬ IsPal (step^[k.val+1] 7797) := by
  unfold IsPal
  decide +kernel

theorem swapped_value : a 7797 = 15 := by
  classical
  have h : ∃ m, 1 ≤ m ∧ IsPal (step^[m] 7797) :=
    ⟨15, by omega, swapped_first_pal⟩
  rw [a, dif_pos h, Nat.find_eq_iff]
  refine ⟨⟨by omega, swapped_first_pal⟩, ?_⟩
  intro m hm hpal
  have hp := swapped_no_earlier ⟨m-1, by omega⟩
  simp only [Nat.sub_add_cancel (by omega : 1 ≤ m)] at hp
  exact hp hpal.2

theorem no_pair_histogram_certificate :
    ¬ ∃ P : Multiset Nat → Prop, P (pairHistogram 8878) ∧
      ∀ n, P (pairHistogram (n+1)) → a n = 0 := by
  rintro ⟨P, hP, hz⟩
  rw [same_pair_histogram] at hP
  have hzero : a 7797 = 0 := hz 7797 hP
  have hvalue := swapped_value
  omega

#print axioms same_pair_histogram
#print axioms swapped_value
#print axioms no_pair_histogram_certificate
end HistogramInvestigation
