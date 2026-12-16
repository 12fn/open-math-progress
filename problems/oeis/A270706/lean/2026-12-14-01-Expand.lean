import OddTest
namespace A270706.Grid
open Finset Real Filter
open Sift (hi lo tax)
noncomputable section
set_option exponentiation.threshold 5000

open scoped Classical
def stepTerm (z : ℂ) (i : ℕ) := (z-1)*(-1)^i

lemma local_telescoping (z : ℂ) (e : ℕ) :
    1 + ∑ i ∈ range e, stepTerm z i = if e%2=1 then z else 1 := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [sum_range_succ,←add_assoc,ih,stepTerm]
    rcases Nat.even_or_odd e with h|h
    · rw [Even.neg_one_pow h]
      have := Nat.even_iff.mp h
      rw [if_neg (by omega),if_pos (by omega)];ring
    · rw [Odd.neg_one_pow h]
      have := Nat.odd_iff.mp h
      rw [if_pos (by omega),if_neg (by omega)];ring

lemma odd_product (z : ℂ) (m : ℕ) :
    (∏ p ∈ distinct m, (1 + ∑ i ∈ range (m.factorization p), stepTerm z i)) =
      z^(offending m).card := by
  simp only [local_telescoping,←prod_filter,prod_const,offending]

#print axioms odd_product

end
end A270706.Grid
