import Window5
namespace RieselBatch

def GridReach (k n B j w : ℕ) (g : Grid) : Prop :=
  Reach k n (j+w*B) (scaled k n (gridAt g w))

theorem window_push {k n B j w g y} (h : ℕ)
    (r : Reach k n j (scaled k n y))
    (e : w ≤ 2^h ∧ gridAt g 0 = y)
    (t : Window k n B w g h 0) : GridReach k n B j w g := by
  obtain ⟨x,hx⟩ := r
  refine ⟨x, ?_⟩
  rw [fast_add, hx, ← e.2]
  simpa only [Window, clipped, zero_mul, min_zero, zero_add, one_mul,
    min_eq_left e.1, Nat.sub_zero] using t

theorem window_start {k n B w g} (h : ℕ)
    (e : w ≤ 2^h) (t : Window k n B w g h 0) : GridReach k n B 0 w g :=
  window_push h reach_start ⟨e,rfl⟩ t

end RieselBatch
#print axioms RieselBatch.window_push
#print axioms RieselBatch.window_start
