import RelOrder
open Finset OMA.S_oeis_a268298
namespace A268298


def relRow (p q : ℕ) : ℕ := if (p%9=5 ↔ q%9=4) then 3 else 0

set_option maxHeartbeats 4000000 in
lemma rel_table : ∀ i : Fin 27, i.val%3=2 → ∀ j : Fin 27, j.val%9=4 ∨ j.val%9=7 →
    ∀ u : Fin 27, u.val%9 ≠ relRow i.val j.val → ∃ m : Fin 3,
    let p := i.val
    let q := j.val
    let X := 2*q*(q-1)*(p*q+1)
    let Y := p*(p-1)^2*(p-2)*(p*q+1)
    let Z := 2*(p-1)*(q-1)*u.val
    3^m.val ∣ X ∧ 3^m.val ∣ Y ∧ 3^m.val ∣ Z ∧ ¬3^(m.val+1) ∣ X+Y+Z := by
  decide +kernel

