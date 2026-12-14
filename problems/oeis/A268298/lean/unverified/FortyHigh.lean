import FortyFinish
open Finset OMA.S_oeis_a268298
namespace A268298

def largeWindowTest (p r : ℕ) : Bool :=
  let M := p^r
  decide (5*p^(r-1) ≤ 2*(M+1-3^(Nat.log 3 M)))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
lemma large_check_16 : ∀ i : Fin 729,
    largeWindowTest (19683*i.val+275) 16 = true ∧
    largeWindowTest (19683*i.val+13826) 16 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 90000000 in
lemma large_check_423 : ∀ u : Fin 27, ∀ i : Fin 729,
    let v := u.val*729+i.val
    largeWindowTest (729*v+155) 423 = true ∧
    largeWindowTest (729*v+359) 423 = true := by decide +kernel
#print axioms large_check_16
#print axioms large_check_423
