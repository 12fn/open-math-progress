import TopShort
open Finset OMA.S_oeis_a268298
namespace A268298


def testGeom (m x n : ℕ) :=
  let z := x%m+m
  (z^(n%(2*m))-1)/(z-1)%m

def longTable (m p W r : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => longTable m p W r i + p^(r-(i+1))*testGeom m (p^(i+1)) (W/(i+1))

def longValue (m p W r : ℕ) :=
  longTable m p W r (r-1) + (p^r-1)*testGeom m (p^(2*r)) (W/(2*r))

def longW133 : ℕ := 1749342047920660916901891145781670987072592322134428432000

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
lemma long_factor_133 : ∀ l : Fin 133, 0 < l.val → l.val ∣ longW133 := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 18000000 in
lemma long_test_133 : ∀ x : Fin 9, x.val%3=2 →
    longValue (3^(4+2)) x.val longW133 133 % 3^(4+2) ≠ 0 := by
  decide +kernel
#print axioms long_test_133
