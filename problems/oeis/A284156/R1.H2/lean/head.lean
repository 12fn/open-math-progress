import Mathlib
namespace EvenAliquot

open Filter Finset

noncomputable def meanAt (f : ℕ → ℝ) (x : ℕ) : ℝ := (∑ i ∈ range x, f i) / x

