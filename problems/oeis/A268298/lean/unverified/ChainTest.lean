import ChainPrime
open Finset OMA.S_oeis_a268298
namespace A268298

def fastPart (P w r : ℕ) : ℤ :=
  (fastSum P w r : ℤ) - 2*fastMag P w + if w=1 then 1 else 0

def primeDyadTest (p r : ℕ) : Bool :=
  let P := 3*(p*2^r)
  if 5 ≤ p ∧ p%2=1 ∧ 24*p ≤ 2^r ∧ P < 524288 then
    fastPart P (3*p) r - fastPart P 1 r + (fastPart P 3 r - fastPart P p r) != 0
  else true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma prime_dyad_test : ∀ p : Fin 86, ∀ r : Fin 16, primeDyadTest p r = true := by
  decide +kernel
#print axioms prime_dyad_test
