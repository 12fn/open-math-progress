import Direction
import Basis
import Obstruction
namespace UPB
set_option maxHeartbeats 1000000

-- Changing weight 19 to 1 spoils cut 1234.
theorem weight_rejected :
    checkCut [1,2,3,4] [1,1,1,1,2,1,3,5,15,7,1] = false := by decide +kernel

-- Two symbols incorrectly share the same basis.
theorem basis_rejected :
    faithful ([(1,2,7),(4,2,7),(9,1,8)] :: good.tail) = false := by decide +kernel

-- Angle and scale of the second basis in column three changed.
def weakened : Axes :=
  bad.set 2 [(1,1000,31),(2,100000,3200),(5,1000,35)]

theorem cycle_rejected :
    ¬ violated (gram weakened [1,2,3,4]) (gram weakened [5,6,7]) 0 1 7 8 := by
  decide +kernel

-- Choosing the wrong anchor for the modular independence test.
theorem anchor_rejected : Direction.verify ([2,4,7],0) = false := by decide +kernel
end UPB
#print axioms UPB.weight_rejected
#print axioms UPB.basis_rejected
#print axioms UPB.cycle_rejected
#print axioms UPB.anchor_rejected
