import GeoFinish
open Finset OMA.S_oeis_a268298
namespace A268298

def geoOddValue (p W r : ℕ) :=
  geoTable p W r (r-1) + (p^r-1)*shortGeom (p^(2*r)) (W/(2*r))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 12000000 in
lemma geom_test_17 : ∀ x : Fin 243, x.val%3=2 →
    geoOddValue (x.val+243) 12252240 17 % 243 ≠ 0 := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 12000000 in
lemma geom_test_47 : ∀ x : Fin 243, x.val%3=2 →
    geoOddValue (x.val+243) 442720643463713815200 47 % 243 ≠ 0 := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 12000000 in
lemma geom_test_51 : ∀ x : Fin 243, x.val%3=2 →
    geoOddValue (x.val+243) 3099044504245996706400 51 % 81 ≠ 0 := by decide +kernel
#print axioms geom_test_51
