import Geometry
import Lift

/-! Pure rotational symmetry in the equal-mass Newtonian problem.
Ferrario, arXiv:math/0204198, Remark 3, and Montaldi, arXiv:1408.5854, §3.1. -/
namespace Half

/-- An enclosure in the max norm on the fourteen scalar coordinates of the representatives. -/
theorem located :
    ∃ x : V, dist x (liftV pInt) ≤ ρ ∧ x (0,true) = 0 ∧ Shape x ∧
      Function.Injective (pts x) ∧ (∑ i, pts x i) = 0 ∧ Newton (pts x) ∧
      (∀ f : Plane → Plane, Sym (pts x) f ↔ f = id ∨ f = Neg.neg) := by
  obtain ⟨x,hx,hF⟩ := solve witness
  have hs := shape witness hx
  have hy := gauge hF hs.pos
  exact ⟨x,hx,hy,hs,distinct hs,center x,physical hF hy,full hs hy⟩

/-- Fourteen distinct equal masses with full planar symmetry group {identity, half-turn}. -/
theorem fourteen :
    Fintype.card I = 14 ∧
    ∃ q : I → Plane, Function.Injective q ∧ (∑ i, q i) = 0 ∧ Newton q ∧
      (∀ f : Plane → Plane, Sym q f ↔ f = id ∨ f = Neg.neg) := by
  obtain ⟨x,_,_,_,h⟩ := located
  exact ⟨by simp [I,P],pts x,h⟩

#print axioms located
#print axioms fourteen
end Half
