import BriefBand
open Finset OMA.S_oeis_a268298
namespace A268298

def briefTest (p r : ℕ) : Bool :=
  let M := p^r
  let t := 3^(Nat.log 3 M)
  decide (2*M<3*t → briefBand p t M → ¬ (p ∣ t+t/p ∨ p^(r/2) ∣ t-1))

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
lemma brief_big_check : ∀ i : Fin 7, 0 < i.val →
    ∀ j : Fin 5, 1 ≤ j.val →
    let p := 6*j.val+5
    briefTest p (3^i.val*47)=true ∧ briefTest p (3^i.val*133)=true ∧
    (i.val ≤ 2 → briefTest p (3^i.val*51)=true) := by decide +kernel

set_option maxHeartbeats 5000000 in
lemma brief_small_check : ∀ i : Fin 69, 3 ≤ i.val →
    ∀ j : Fin 5, 1 ≤ j.val → briefTest (6*j.val+5) (2*i.val+1)=true := by decide +kernel
