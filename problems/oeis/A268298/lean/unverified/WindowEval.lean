import UniformFamilies
open Finset OMA.S_oeis_a268298
namespace A268298

def windowTest (p r : ℕ) : Bool :=
  let M := p^r
  let t := 3^(Nat.log 3 M)
  decide (2*M < 3*t → ¬(p ∣ t+t/p ∨ p^(r/2) ∣ t-1))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 12000000 in
lemma check_3591 : ∀ i : Fin 1093, 256 ≤ 6*i.val+5 →
    windowTest (6*i.val+5) 3591 = true := by decide +kernel
#print axioms check_3591
