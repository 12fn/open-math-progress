import PQTable
open Finset OMA.S_oeis_a268298
namespace A268298

def pqRest (q p : ℕ) : Bool :=
  p%2 == 0 || p%3 == 0 || (q==47 && p==643) ||
    ((3*q^2 >= p || 8*q^2 <= p || (pqHigh q).natAbs%p != 0) &&
     (3*p >= q^2 || 8*p <= q^2 || (pqLow p q).natAbs%p != 0))

def pqShort (q i : ℕ) : Bool :=
  let x := q*i
  pqRest q (x+1) && pqRest q (x+4) && pqRest q (x+(q-1)) &&
    pqRest q (x+q/3) && pqRest q (x+(q/3+1)) && pqRest q (x+2*q/3) && pqRest q (x+(2*q/3+1))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 18000000 in
lemma pq_shorts : ∀ j : Fin 100, 7 ≤ j.val → j.val.Prime →
    ∀ i : Fin 800, pqShort j.val i.val=true := by decide +kernel
