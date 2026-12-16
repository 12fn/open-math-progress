import Mathlib
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
theorem test_direct : ∀ z : Fin 1013, Nat.gcd (37889805583064529443159838393986217177491626570553400442-(z:ℕ)) 113669416749193588329479515181958651532475298573295603301 = 1 := by decide +kernel
#print axioms test_direct
