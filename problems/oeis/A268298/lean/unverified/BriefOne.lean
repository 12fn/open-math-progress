import BriefBand
open Finset OMA.S_oeis_a268298
namespace A268298

def briefOne (p r : ℕ) : Bool :=
  let M := p^r
  let t := 3^(Nat.log 3 M)
  let z := t%p
  let j := (t/p+z)/p
  decide (2*M<3*t → p ∣ t+t/p ∨ p^(r/2) ∣ t-1 →
    ¬p^(r/2-1) ∣ t-1 ∧
    ¬ (p:ℤ) ∣ (j:ℤ)-z*partialH p z+↑(t/p^3)-(if t ≤ p^3 then 1 else 0))

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
lemma brief_one_check : ∀ i : Fin 69, 3 ≤ i.val →
    ∀ j : Fin 7, 1 ≤ j.val → (6*j.val+1).Prime →
    briefOne (6*j.val+1) (2*i.val+1)=true := by decide +kernel
