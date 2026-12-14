import CountReduction
namespace OMA.A198014Work
open OMA.S_oeis_a198014

theorem finite_of_finite_involution_quotient {α : Type*} (f : α → α) (hf : Function.Involutive f)
    [Finite (Quotient (involutionSetoid f hf))] : Finite α := by
  classical
  let q := Quotient.mk (involutionSetoid f hf)
  have hall : (Set.univ : Set α).Finite := by
    apply Set.Finite.of_finite_fibers q (Set.toFinite _)
    intro c hc
    obtain ⟨a,ha,hac⟩ := hc
    subst c
    apply (Set.toFinite ({a,f a} : Set α)).subset
    intro b hb
    have hh : q b=q a := hb.2
    have hr := Quotient.exact hh
    rcases hr with hr | hr
    · exact Or.inl hr
    · exact Or.inr hr
  exact Set.finite_univ_iff.mp hall

theorem oriented_finite_iff (w : List ℕ) : Finite (OrientedClasses w) ↔ Finite (Classes w) := by
  constructor
  · intro h
    letI := h
    exact classes_finite_of_oriented w
  · intro h
    letI := h
    letI : Finite (Quotient (involutionSetoid (reflectClass w) (reflectClass_involutive w))) := Finite.of_equiv (Classes w) (classesEquivMirrorClasses w)
    exact finite_of_finite_involution_quotient (reflectClass w) (reflectClass_involutive w)

end OMA.A198014Work
