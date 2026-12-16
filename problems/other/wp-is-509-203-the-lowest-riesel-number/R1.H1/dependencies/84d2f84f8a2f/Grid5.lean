import FullSpin
namespace RieselBatch

abbrev Grid := List (List ℕ)

def gridAt (g : Grid) (i : ℕ) : ℕ :=
  atIndex (g[i/32]?.getD []) (i%32)

def gridPoints (k n B w initial : ℕ) : Grid :=
  (spinMarkers k n B w initial).toChunks 32

def clipped (w h i : ℕ) := min w (i * 2^h)

def Window (k n B w : ℕ) (g : Grid) (h i : ℕ) : Prop :=
  fast k n (scaled k n (gridAt g (clipped w h i)))
    ((clipped w h (i+1) - clipped w h i)*B) =
      scaled k n (gridAt g (clipped w h (i+1)))

theorem window_base {k n B w g i}
    (e : 3 ≤ k ∧ spin k n (gridAt g (min w i)) ((min w (i+1) - min w i)*B) =
      gridAt g (min w (i+1))) : Window k n B w g 0 i := by
  simp only [Window, clipped, pow_zero, mul_one]
  rw [spin_eq _ _ _ _ e.1, e.2]

end RieselBatch
#print axioms RieselBatch.window_base
