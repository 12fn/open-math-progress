import PQTable
open Finset OMA.S_oeis_a268298
namespace A268298


set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
lemma pq_rows_0 : ∀ i : Fin 64,
    pqTestRow (6*(0+i.val)+1) ∧ pqTestRow (6*(0+i.val)+5) := by decide +kernel
#print axioms pq_rows_0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
lemma pq_rows_64 : ∀ i : Fin 64,
    pqTestRow (6*(64+i.val)+1) ∧ pqTestRow (6*(64+i.val)+5) := by decide +kernel
#print axioms pq_rows_64

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
lemma pq_rows_128 : ∀ i : Fin 64,
    pqTestRow (6*(128+i.val)+1) ∧ pqTestRow (6*(128+i.val)+5) := by decide +kernel
#print axioms pq_rows_128

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
lemma pq_rows_192 : ∀ i : Fin 320,
    pqTestRow (6*(192+i.val)+1) ∧ pqTestRow (6*(192+i.val)+5) := by decide +kernel
#print axioms pq_rows_192

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
lemma pq_rows_512 : ∀ i : Fin 320,
    pqTestRow (6*(512+i.val)+1) ∧ pqTestRow (6*(512+i.val)+5) := by decide +kernel
#print axioms pq_rows_512

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
lemma pq_rows_832 : ∀ i : Fin 320,
    pqTestRow (6*(832+i.val)+1) ∧ pqTestRow (6*(832+i.val)+5) := by decide +kernel
#print axioms pq_rows_832
