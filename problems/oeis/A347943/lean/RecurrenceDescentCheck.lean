import salvage
open OMA.S_oeis_a347943
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def shiftedDifference (g : ℕ) : ℤ :=
  (if g ≤ 38 then (qArrayValue (38-g) : ℤ) else 0) +
  (if g ≤ 106 then (qArrayValue (106-g) : ℤ) else 0) -
  (if g ≤ 88 then (qArrayValue (88-g) : ℤ) else 0) -
  (if g ≤ 103 then (qArrayValue (103-g) : ℤ) else 0)

#reduce decide (qArrayValue 38 + qArrayValue 106 = 729124)
#reduce decide (qArrayValue 88 + qArrayValue 103 = 729124)
#reduce decide (∀ g : Fin 107, 0 < g.val → eArrayValue g.val ≠ 0 →
  0 < shiftedDifference g.val)
#reduce decide ((List.range 107).foldl
  (fun s g => s + eArrayValue g * shiftedDifference g) (0 : ℤ) = 0)

#reduce decide (∀ g : Fin 106, 0 < shiftedDifference (g.val+1))
#reduce (38*(qArrayValue 38 : ℤ) + 106*(qArrayValue 106 : ℤ) -
  88*(qArrayValue 88 : ℤ) - 103*(qArrayValue 103 : ℤ))
