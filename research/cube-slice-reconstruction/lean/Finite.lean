import Incidence
import Mathlib.Data.Fin.VecNotation

namespace Cube

abbrev U := Fin 12
abbrev I := Fin 11

-- Q is already indexed in graph correspondence with P.
def maskP : I → ℕ := ![341,1685,421,601,2409,681,2390,662,2470,2650,2730]
def maskQ : I → ℕ := ![1125,1429,2213,1110,2662,2198,1633,1689,2721,1618,2706]
abbrev RP (u : U) (i : I) := (maskP i).testBit u.val = true
abbrev RQ (u : U) (i : I) := (maskQ i).testBit u.val = true

def fp : Fin 11 → U := ![0,1,2,3,4,5,6,7,8,9,11]
def fq : Fin 10 → U := ![0,1,2,4,5,6,7,9,10,11]

set_option maxHeartbeats 4000000
set_option Elab.async false

theorem sepP : Separates RP := by unfold Separates; decide +kernel
theorem sepQ : Separates RQ := by unfold Separates; decide +kernel
theorem facP : FacetTest RP fp := by unfold FacetTest; decide +kernel
theorem facQ : FacetTest RQ fq := by unfold FacetTest; decide +kernel
theorem graphCheck : ∀ i j, PairTest RP i j ↔ PairTest RQ i j := by
  unfold PairTest
  decide +kernel

theorem common : SameGraph (Cells RP) (Cells RQ) :=
  sameCells sepP sepQ graphCheck

theorem distinct : ¬ Nonempty (Cells RP ≃o Cells RQ) :=
  differentFacets facP.index facQ.index (by decide +kernel)
end Cube
