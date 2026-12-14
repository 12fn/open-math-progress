import BoundFamily
open Finset OMA.S_oeis_a268298
namespace A268298

def quotientGeom (x n : ℕ) := ((x+243)^n-1)/(x+242)

def shortGeom (x n : ℕ) := quotientGeom (x%243) (n%486) % 243

set_option maxHeartbeats 2000000 in
lemma geom_unit_test : ∀ x : Fin 243, x.val%3 ≠ 0 →
    quotientGeom x.val 486 % 243 = 0 := by decide +kernel

def geoTable (p W r : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => geoTable p W r i + p^(r-(i+1))*shortGeom (p^(i+1)) (W/(i+1))

def geoValue (p W r : ℕ) : ℕ :=
  (p^r+1) * geoTable p W r (r-1) + (p-1)*shortGeom p W

set_option maxRecDepth 10000 in
set_option maxHeartbeats 12000000 in
lemma geom_test_23 : ∀ x : Fin 243, x.val%3=1 →
    geoValue (x.val+243) 232792560 23 % 243 ≠ 0 := by decide +kernel
#print axioms geom_test_23

set_option maxRecDepth 10000 in
set_option maxHeartbeats 12000000 in
lemma geom_test_46 : ∀ x : Fin 243, x.val%3=2 →
    geoValue (x.val+243) 9419588158802421600 46 % 243 ≠ 0 := by decide +kernel
#print axioms geom_test_46
