import OMAReductions.R_oeis_a338024_R1
import Core
import Sequence
import BaseGlue

namespace Lower
theorem eq_predicted (f : ℕ → ℤ)
    (init : ∀ n < 12, f n =
      ([0, 1, 6, 15, 28, 57, 98, 179, 304, 521, 894, 1519] : List ℤ).getD n 0)
    (rec : ∀ n > 11, f n = f (n-1) + f (n-2) + f (n-3) - 2*f (n-5))
    (n : ℕ) : f n = (predicted n : ℤ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 12
    · exact (init n hn).trans (predicted_base n hn).symm
    rw [rec n (by omega), predicted_tail n (by omega), ih (n-1) (by omega),
      ih (n-2) (by omega), ih (n-3) (by omega), ih (n-5) (by omega)]
end Lower
