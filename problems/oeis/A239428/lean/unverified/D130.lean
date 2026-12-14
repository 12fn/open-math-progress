import D129
namespace A239428.Point
open OMA.S_oeis_a239428 Finset Lag Scale Explicit Triangle
open Triple (order)
open scoped Classical
variable {n i D h : ℕ}

structure Charges (n : ℕ) : Prop where
  quota_drop : Numerous n (quota n)
  simultaneous : ∀ D, allowed n D →
    (active n (order n+1) D).Nonempty ∧
    (∀ i ∈ active n (order n+1) D, Surge n i D) ∧
    (required n (order n+1) D)^2 ≤
      ((active n (order n+1) D).card:ℝ) * ∑ i ∈ active n (order n+1) D, costAt n i

theorem charges (hn : 8389969 < n) (ha : a n ≤ 1) : Charges n :=
  ⟨many hn ha,fun _ => charging ha⟩

theorem remaining
    (h : ∀ n > 8389969, Previous n → Tests n → Fork n → Charges n → 1 < a n) :
    (∀ n : ℕ, 9 < n → 0 < a n) ∧
    (∀ n : ℕ, 1 ≤ n → (a n = 1 ↔ n ∈ ([8, 10, 11, 26, 33, 50, 52] : List ℕ))) := by
  apply criterion
  intro n hn hp ht hf
  by_contra! ha
  exact ha.not_gt (h n hn hp ht hf (charges hn ha))

end A239428.Point
