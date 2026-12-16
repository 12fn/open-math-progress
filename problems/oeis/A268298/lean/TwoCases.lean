import Half
open Finset OMA.S_oeis_a268298
namespace A268298

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
lemma dyadic_pair :
    (¬(2:ℤ)^5 ∣ (2:ℤ)^2 * interior 2 1 3 25 + boundary 2 7 3 25) ∧
    (¬(2:ℤ)^4 ∣ (2:ℤ)^1 * interior 2 1 3 125 + boundary 2 5 3 125) := by
  simp only [interior,boundary,inner,G,B,F,choose_short]
  decide +kernel

theorem dyadic_pair_ne : a 3200 ≠ 1 ∧ a 4000 ≠ 1 := by
  constructor
  · intro he
    exact dyadic_pair.1 (boundary_obstruction (k:=0) (L:=25) (h:=1) (i:=2) Nat.prime_two
      (by decide) (by decide) (by decide) he)
  · intro he
    exact dyadic_pair.2 (boundary_obstruction (k:=0) (L:=125) (h:=1) (i:=1) Nat.prime_two
      (by decide) (by decide) (by decide) he)
#print axioms dyadic_pair_ne
