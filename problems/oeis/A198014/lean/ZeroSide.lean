import CornerBoundarySimple
import ExampleProperties
namespace OMA.A198014Work
open OMA.S_oeis_a198014
set_option allowUnsafeReducibility true in
attribute [local reducible] patchOne deleteCornerMap
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem patchOne_two_outside : (2:Fin 40)∈outside patchOne := by
  rw [outsideOne]
  decide

noncomputable abbrev cutOne := deleteCornerMap isPatchOne patchOne_two_outside

theorem cutOne_three_degree_twos : degree cutOne cutOne.root=2 ∧
    degree cutOne (face cutOne cutOne.root)=2 ∧
    degree cutOne (face cutOne (face cutOne cutOne.root))=2 := by
  have hh (j : Fin 3) : degree cutOne ((face cutOne^j.val) cutOne.root)=2 := by
    have hw := deleteCornerMap_outer_walk isPatchOne patchOne_two_outside j.val (by omega)
    change degree (trimMap patchOne (cornerDeleted patchOne (2:Fin 40))
      (corner_deleted_flip (fun e => (patchOne_flip e).1) (2:Fin 40))
      ⟨(face patchOne^3) (2:Fin 40),corner_deleted_root_retained isPatchOne patchOne_two_outside⟩) _=2
    rw [trimMap_degree,hw,orbitOne]
    simp only [cornerDeleted,Finset.mem_toList]
    fin_cases j <;> unfold patchOne <;> decide
  exact ⟨hh 0,hh 1,hh 2⟩

theorem cutOne_not_strict_boundary_pattern :
    ¬ (∀ d∈outside cutOne, degree cutOne d=2 → degree cutOne (face cutOne d)=2 →
      degree cutOne (face cutOne (face cutOne d))≠2) := by
  intro hh
  exact hh cutOne.root (self_mem_orbit _ _) cutOne_three_degree_twos.1
    cutOne_three_degree_twos.2.1 cutOne_three_degree_twos.2.2

end OMA.A198014Work
