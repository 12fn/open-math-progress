import AnyFinish
open Finset OMA.S_oeis_a268298
namespace A268298

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 10000 in
lemma square_small_test : ∀ g : Fin 500, 1 < g.val → g.val%2=1 → g.val%3≠0 →
    coefficient (g.val^2) (2*g.val) ≠ 1 := by decide +kernel
#print axioms square_small_test
