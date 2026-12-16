import Part0
import Part1
import Part2
import Part3
open OMA.R_wp_is_509_203_the_lowest_riesel_number_R1
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem combined : Covers gaps 0 254601 :=
  (join (join (join (join block0 block16384) (join block32768 block49152)) (join (join block65536 block81920) (join block98304 block114688))) (join (join (join block131072 block147456) (join block163840 block180224)) (join (join block196608 block212992) (join block229376 block245760))))
theorem table_equivalence : H1 ↔ ∀ k ∈ remaining, Success k := reduced combined
end RieselBatch

#print axioms RieselBatch.table_equivalence
