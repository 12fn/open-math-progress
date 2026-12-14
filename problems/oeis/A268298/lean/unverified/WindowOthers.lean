import WindowEval
open Finset OMA.S_oeis_a268298
namespace A268298

set_option maxRecDepth 12000 in
set_option maxHeartbeats 30000000 in
lemma check_other_windows : ∀ i : Fin 1093, 256 ≤ 6*i.val+5 →
    let p := 6*i.val+5
    windowTest p 133 = true ∧ windowTest p 141 = true ∧ windowTest p 399 = true ∧
    windowTest p 423 = true ∧ windowTest p 1197 = true := by decide +kernel
#print axioms check_other_windows
