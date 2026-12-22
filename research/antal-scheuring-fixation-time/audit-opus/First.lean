import Moran
/-! Referee extension: the FIRST Antal–Scheuring conjecture (region a > c, b < d) from `Fast.moran`.
Needs the author's Moran.lean and dependencies on LEAN_PATH. -/
namespace Fast
noncomputable section

/-- Payoff fitnesses, Antal–Scheuring Eq. (2). -/
def payA (n : ℕ) (a b : ℝ) (i : ℕ) : ℝ := a * ((i : ℝ) - 1) + b * ((n : ℝ) - i)
def payB (n : ℕ) (c d : ℝ) (i : ℕ) : ℝ := c * (i : ℝ) + d * ((n : ℝ) - i - 1)

theorem first {n : ℕ} (hn : 2 ≤ n) {a b c d : ℝ} (hb : 0 < b) (hc : 0 < c)
    (ac : c < a) (bd : b < d) :
    tfix n (payA n a b) (payB n c d) ≤ (n : ℝ) * (n - 1 : ℝ) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have pf : Positive n (payA n a b) := by
    intro i h1 h2
    have h1' : (1 : ℝ) ≤ i := by exact_mod_cast h1
    have h2' : (i : ℝ) < n := by exact_mod_cast h2
    have := mul_nonneg (hc.trans ac).le (sub_nonneg.mpr h1')
    have := mul_pos hb (sub_pos.mpr h2')
    unfold payA; linarith
  have pg : Positive n (payB n c d) := by
    intro i h1 h2
    have h1' : (0 : ℝ) < i := by exact_mod_cast h1
    have h2' : (i : ℝ) + 1 ≤ n := by exact_mod_cast h2
    have := mul_nonneg (hb.trans bd).le (show (0 : ℝ) ≤ (n : ℝ) - i - 1 by linarith)
    have := mul_pos hc h1'
    unfold payB; linarith
  apply moran hn pf pg
  intro i j hi hij hj
  rw [div_le_div_iff₀ (pf j (hi.trans hij) hj) (pf i hi (hij.trans_lt hj))]
  have hij' : (0 : ℝ) ≤ (j : ℝ) - i := sub_nonneg.mpr (by exact_mod_cast hij)
  have e1 : 0 ≤ a * d - b * c := by nlinarith
  have e2 : 0 ≤ b * d + a * c - 2 * b * c := by
    nlinarith [mul_pos hb (sub_pos.mpr bd), mul_pos hc (sub_pos.mpr ac), sq_nonneg (b - c)]
  have det : 0 ≤ ((n : ℝ) - 2) * (a * d - b * c) + (b * d + a * c - 2 * b * c) :=
    add_nonneg (mul_nonneg (by linarith) e1) e2
  have key := mul_nonneg hij' det
  unfold payA payB
  linarith [show payB n c d i * payA n a b j - payB n c d j * payA n a b i =
    ((j : ℝ) - i) * (((n : ℝ) - 2) * (a * d - b * c) + (b * d + a * c - 2 * b * c)) by
      unfold payA payB; ring]

#print axioms first
