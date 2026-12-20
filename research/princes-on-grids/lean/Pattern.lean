import Grid

namespace Princes

/-- The three families in the infinite pattern. The remainder in C is 1
for even indices, placing the label in the upper middle row. -/
inductive Pattern (K x : ℤ) : ℤ → ℤ → ℤ → Prop
  | A (i : ℤ) (hi : 0 ≤ i) : Pattern K x (3 * i + 1) (K - 1) (x + i)
  | B (i : ℤ) (hi : 0 ≤ i) : Pattern K x (3 * i + 2) K (x + i + 1)
  | C (i : ℤ) (hi : 1 ≤ i) : Pattern K x (3 * i) (K - (i + 1) % 2) (x - 1 - i)

lemma pattern_compatible (K x : ℤ) : Compatible (Pattern K x) := by
  intro l a b l' a' b' h h'
  cases h <;> cases h' <;> omega

-- If 4y ≤ p, the left line q = p - 2y has nonnegative index
-- and its centre lies weakly to the right of the cell.
private lemma upper (K x h y : ℤ) (hh : 0 ≤ h) :
    ∃ l a b, Pattern K x l a b ∧ |a - (K - 1 - h)| + |b - (x + y)| = l := by
  let p := h + y
  let q := h - y
  by_cases left : 4 * y ≤ p
  · by_cases odd : q % 2 = 1
    · refine ⟨_, _, _, .A (q / 2) (by omega), ?_⟩
      rw [abs_eq_max_neg, abs_eq_max_neg]
      omega
    · refine ⟨_, _, _, .B (q / 2) (by omega), ?_⟩
      rw [abs_eq_max_neg, abs_eq_max_neg]
      omega
  -- Otherwise y is positive and the right line is determined by p modulo four.
  have : p % 4 = 0 ∨ p % 4 = 1 ∨ p % 4 = 2 ∨ p % 4 = 3 := by omega
  rcases this with h₀ | h₁ | h₂ | h₃
  · refine ⟨_, _, _, .C (2 * (p / 4) + 1) (by omega), ?_⟩
    rw [abs_eq_max_neg, abs_eq_max_neg]
    omega
  · refine ⟨_, _, _, .A (p / 4) (by omega), ?_⟩
    rw [abs_eq_max_neg, abs_eq_max_neg]
    omega
  · refine ⟨_, _, _, .B (p / 4) (by omega), ?_⟩
    rw [abs_eq_max_neg, abs_eq_max_neg]
    omega
  · refine ⟨_, _, _, .C (2 * (p / 4) + 2) (by omega), ?_⟩
    rw [abs_eq_max_neg, abs_eq_max_neg]
    omega

private lemma lower (K x h y : ℤ) (hh : 0 ≤ h) :
    ∃ l a b, Pattern K x l a b ∧ |a - (K + h)| + |b - (x + y)| = l := by
  let p := h + y
  let q := h - y
  by_cases left : 4 * y ≤ p
  · by_cases odd : q % 2 = 1
    · refine ⟨_, _, _, .B (q / 2) (by omega), ?_⟩
      rw [abs_eq_max_neg, abs_eq_max_neg]
      omega
    · refine ⟨_, _, _, .A (q / 2) (by omega), ?_⟩
      rw [abs_eq_max_neg, abs_eq_max_neg]
      omega
  have : p % 4 = 0 ∨ p % 4 = 1 ∨ p % 4 = 2 ∨ p % 4 = 3 := by omega
  rcases this with h₀ | h₁ | h₂ | h₃
  · refine ⟨_, _, _, .A (p / 4) (by omega), ?_⟩
    rw [abs_eq_max_neg, abs_eq_max_neg]
    omega
  · refine ⟨_, _, _, .C (2 * (p / 4) + 1) (by omega), ?_⟩
    rw [abs_eq_max_neg, abs_eq_max_neg]
    omega
  · refine ⟨_, _, _, .C (2 * (p / 4) + 2) (by omega), ?_⟩
    rw [abs_eq_max_neg, abs_eq_max_neg]
    omega
  · refine ⟨_, _, _, .B (p / 4) (by omega), ?_⟩
    rw [abs_eq_max_neg, abs_eq_max_neg]
    omega

/-- Every point of the integer plane lies on a prescribed distance circle. -/
lemma plane (K x r c : ℤ) :
    ∃ l a b, Pattern K x l a b ∧ |a - r| + |b - c| = l := by
  by_cases h : r < K
  · have H := upper K x (K - 1 - r) (c - x) (by omega)
    rwa [show K - 1 - (K - 1 - r) = r by omega, show x + (c - x) = c by omega] at H
  · have H := lower K x (r - K) (c - x) (by omega)
    rwa [show K + (r - K) = r by omega, show x + (c - x) = c by omega] at H

/-- In a wide grid, even the farthest cell from a centre cannot be
at the prescribed distance if that centre is outside the board. -/
lemma wide (N n K x : ℤ) (hn : 2 ≤ n) (hk : 2 * K - 1 ≤ n) (hk' : n ≤ 2 * K)
    (hN : 2 * K + 4 ≤ N) (hx : 2 * x ≤ N) (hx' : N ≤ 2 * x + 1) :
    Covers N n (Pattern K x) := by
  intro r c hr hr' hc hc'
  obtain ⟨l, a, b, hp, he⟩ := plane K x r c
  refine ⟨l, a, b, hp, ?_⟩
  rw [abs_eq_max_neg, abs_eq_max_neg] at he ⊢
  cases hp <;> omega

end Princes
