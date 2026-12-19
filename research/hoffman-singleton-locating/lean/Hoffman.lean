import Bounds

namespace Hoffman

-- Table 1, written as five point rows then five line rows. Indices start at zero.
def seven (v : V) : Fin 7 :=
  [2,1,0,4,0, 5,0,1,4,2, 2,1,0,6,4, 4,1,3,5,6, 6,0,6,0,2,
   0,5,5,3,1, 3,0,1,5,2, 6,6,4,1,5, 5,5,3,2,6, 4,0,1,3,3][v.val]'v.isLt

set_option maxHeartbeats 50000000 in
theorem upper : NL seven := by
  refine ⟨?_, ?_, ?_⟩
  · unfold Function.Surjective
    decide +kernel
  · change ∀ u v, adjacent u v = true → seven u ≠ seven v
    decide +kernel
  · change ∀ u v, seven u = seven v →
      (∀ i, (∃ w, adjacent u w = true ∧ seven w = i) ↔
            (∃ w, adjacent v w = true ∧ seven w = i)) → u = v
    decide +kernel

noncomputable def chiL : ℕ := sInf {k | ∃ f : V → Fin k, Locating f}
noncomputable def chiNL : ℕ := sInf {k | ∃ f : V → Fin k, NL f}

theorem same : chiL = chiNL := by
  unfold chiL chiNL
  simp only [equivalent]

theorem bounds : 6 ≤ chiNL ∧ chiNL ≤ 7 := by
  have h : 7 ∈ {k | ∃ f : V → Fin k, NL f} := ⟨seven, upper⟩
  obtain ⟨f, hf⟩ : ∃ f : V → Fin chiNL, NL f := Nat.sInf_mem ⟨7,h⟩
  exact ⟨lower hf, Nat.sInf_le h⟩

theorem exact_iff : (chiL = 7 ∧ chiNL = 7) ↔ ¬ ∃ f : V → Fin 6, NL f := by
  have h : 7 ∈ {k | ∃ f : V → Fin k, NL f} := ⟨seven, upper⟩
  have member : ∃ f : V → Fin chiNL, NL f := Nat.sInf_mem ⟨7,h⟩
  rw [same, and_self]
  constructor
  · intro eq six
    have le : chiNL ≤ 6 := Nat.sInf_le (s := {k | ∃ f : V → Fin k, NL f}) six
    omega
  · intro no
    have ne : chiNL ≠ 6 := fun eq => no (eq ▸ member)
    have := bounds
    omega

#print axioms upper
#print axioms same
#print axioms bounds
#print axioms exact_iff

end Hoffman
