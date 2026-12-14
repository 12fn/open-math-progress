import Mathlib
namespace Benchmark

def cubeRoot (k : ℕ) : ℕ := Nat.nthRoot 3 (k^2-1) + 1
def squareRoot (k : ℕ) : ℕ := Nat.nthRoot 2 (k^3-1) + 1
def testP (k : ℕ) : Prop := 1 ≤ k ∧ cubeRoot k ^ 3 - k^2 = squareRoot k ^ 2 - k^3
instance (k : ℕ) : Decidable (testP k) := inferInstanceAs (Decidable (_ ∧ _))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
example : ∀ k : Fin 100, testP (k.val+531400) ↔ k.val+531400 = 531441 := by
  decide +kernel
end Benchmark
