import Pattern

namespace Princes

/-!
A lost C has index x + j with j = 0 or 1. Write m = N + K - 3x,
s = (x + j + 1) mod 2 and ε = 2K - n. Its upper and lower lines have
distances m - 2j - s and m - 2j - 1 + s - ε from the right corners.

Place the replacements on the opposite boundary rows at offsets
2 - 2j and 2 - 2j + ε from the left. The two amounts subtracted from D
are then m + 2 - 4j - s and m + 1 - 4j + s. These are consecutive in either
order, and different j give disjoint pairs. The lost B occurs only
at m = 2, where subtracting 2 is still available.
-/

inductive Repair (N n K x m D : ℤ) : ℤ → ℤ → ℤ → Prop
  | ur (j : ℤ) (hj : 0 ≤ j) :
      Repair N n K x m D (D - (m + 2 - 4 * j - (x + j + 1) % 2)) (n - 1) (2 - 2 * j)
  | lr (j : ℤ) (hj : 0 ≤ j) :
      Repair N n K x m D (D - (m + 1 - 4 * j + (x + j + 1) % 2)) 0 (2 - 2 * j + (2 * K - n))
  | ul (hm : m = 2) : Repair N n K x m D (D - 2) (n - 1) (N - 3)

private lemma repair_compatible (N n K x m D : ℤ) (hn : 2 ≤ n) (hN : 6 ≤ N) :
    Compatible (Repair N n K x m D) := by
  intro l a b l' a' b' h h'
  cases h <;> cases h' <;> omega

/-- Reserve the large labels and the two boundary rows for corner repairs. -/
def Patched (N n K x m D l a b : ℤ) : Prop :=
  (Pattern K x l a b ∧ l < D - (m + 2)) ∨ Repair N n K x m D l a b

lemma patched_compatible (N n K x m D : ℤ) (hk : 8 ≤ K) (hn : 2 * K - 1 ≤ n)
    (hN : n ≤ N) : Compatible (Patched N n K x m D) := by
  have disjoint : ∀ {l a b l' a' b'}, Pattern K x l a b → l < D - (m + 2) →
      Repair N n K x m D l' a' b' → l ≠ l' ∧ a ≠ a' := by
    intro l a b l' a' b' hp hl hr
    cases hp <;> cases hr <;> omega
  intro l a b l' a' b' h h'
  rcases h with ⟨hp, hl⟩ | hr <;> rcases h' with ⟨hp', hl'⟩ | hr'
  · exact pattern_compatible K x hp hp'
  · obtain ⟨h₁, h₂⟩ := disjoint hp hl hr'
    omega
  · obtain ⟨h₁, h₂⟩ := disjoint hp' hl' hr
    omega
  · exact repair_compatible N n K x m D (by omega) (by omega) hr hr'

set_option maxHeartbeats 1000000 in
/-- For a nearly square grid, replace only the witnesses outside the board.
The distance equation itself bounds the possible missing indices. -/
lemma narrow (N n K x m D : ℤ) (hk : 8 ≤ K) (hn : 2 * K - 1 ≤ n) (hn' : n ≤ 2 * K)
    (hN : n ≤ N) (hN' : N ≤ 2 * K + 3) (hx : 2 * x + 1 ≤ N) (hx' : N ≤ 2 * x + 2)
    (hm : m = N + K - 3 * x) (hd : D = N + n - 2) :
    Covers N n (Patched N n K x m D) := by
  intro r c hr hr' hc hc'
  obtain ⟨l, a, b, hp, he⟩ := plane K x r c
  rw [abs_eq_max_neg, abs_eq_max_neg] at he
  by_cases fits : 0 ≤ b ∧ b < N
  · refine ⟨l, a, b, .inl ⟨hp, ?_⟩, ?_⟩
    · cases hp <;> omega
    · rw [abs_eq_max_neg, abs_eq_max_neg]
      cases hp <;> omega
  cases hp with
  | A i hi => omega
  | B i hi =>
    -- Only the upper left corner can see this missing label.
    have hm' : m = 2 := by omega
    refine ⟨_, _, _, .inr (.ul hm'), ?_⟩
    rw [abs_eq_max_neg, abs_eq_max_neg]
    omega
  | C i hi =>
    let j := i - x
    have hj : 0 ≤ j := by omega
    have hs : (x + j + 1) % 2 = (i + 1) % 2 := by rw [show x + j = i by omega]
    by_cases upper : r < K
    · refine ⟨_, _, _, .inr (.ur j hj), ?_⟩
      rw [hs, abs_eq_max_neg, abs_eq_max_neg]
      omega
    · refine ⟨_, _, _, .inr (.lr j hj), ?_⟩
      rw [hs, abs_eq_max_neg, abs_eq_max_neg]
      omega

theorem large {N n : ℕ} (hn : n ≤ N) (hk : 8 ≤ (n + 1) / 2) (hN : N ≤ 2 * ((n + 1) / 2) + 3) :
    Solvable N n := by
  let K := ((n : ℤ) + 1) / 2
  let x := ((N : ℤ) - 1) / 2
  let m := (N : ℤ) + K - 3 * x
  let D := (N : ℤ) + n - 2
  apply realize (patched_compatible N n K x m D (by omega) (by omega) (by omega))
  apply narrow <;> omega

end Princes
