import Grid5
namespace RieselBatch

theorem window_pair {k n B w g h i}
    (a : Window k n B w g h (i*2))
    (b : Window k n B w g h (i*2+1)) : Window k n B w g (h+1) i := by
  have monotone (j : ℕ) : clipped w h j ≤ clipped w h (j+1) :=
    min_le_min_left _ (Nat.mul_le_mul_right _ (Nat.le_succ j))
  have split : clipped w h (i*2+1+1) - clipped w h (i*2) =
      (clipped w h (i*2+1) - clipped w h (i*2)) +
      (clipped w h (i*2+1+1) - clipped w h (i*2+1)) := by
    have := monotone (i*2)
    have := monotone (i*2+1)
    omega
  have down (j : ℕ) : clipped w (h+1) j = clipped w h (j*2) := by
    unfold clipped
    rw [pow_succ, mul_comm (2^h), mul_assoc]
  unfold Window at *
  rw [down, down, show (i+1)*2=i*2+1+1 by omega, split, add_mul, fast_add, a, b]

end RieselBatch
#print axioms RieselBatch.window_pair
