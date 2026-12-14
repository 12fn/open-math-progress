import Final3
open OMA.S_oeis_a239428 A239428 A239428.Point
#check Batch.through_pow23
#check Point.near_total
#check Point.remaining
#print axioms Point.via_variation
#print axioms Point.remaining
example (h : ∀ n > 8389969, Previous n → Tests n → Fork n → Charges n → 1 < a n) :
    (∀ n : ℕ, 9 < n → 0 < a n) ∧
    (∀ n : ℕ, 1 ≤ n → (a n = 1 ↔ n ∈ ([8, 10, 11, 26, 33, 50, 52] : List ℕ))) := by
  apply A239428.Point.remaining
  intro n hn hp ht hf hc
  exact h n hn hp ht hf hc
