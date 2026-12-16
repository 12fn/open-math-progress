import Mathlib
namespace A126326Gaps

def pattern (T : ℤ) (H : ℤ → Prop) (z : ℤ) : Prop :=
  0 ≤ z ∧ z ≤ T ∧ ¬ H z ∧ ¬ H (T-z)
def advance (T d : ℤ) (H : ℤ → Prop) (z : ℤ) : Prop :=
  H z ∨ (H (T-z) ∧ d < T-z)

theorem pattern_reflect (T : ℤ) (H : ℤ → Prop) (z : ℤ) :
    pattern T H (T-z) ↔ pattern T H z := by
  simp only [pattern,sub_sub_cancel]
  constructor <;> rintro ⟨h1,h2,h3,h4⟩ <;> refine ⟨by omega,by omega,h4,h3⟩

theorem advance_bound (T d : ℤ) (H : ℤ → Prop) (hd : 0≤d)
    (hH : ∀ z, H z → 0<z ∧ z<T-d) (z : ℤ) (hz : advance T d H z) :
    0<z ∧ z<T-d := by
  rcases hz with hz | ⟨hz,ht⟩
  · exact hH z hz
  · have h := hH (T-z) hz
    omega

theorem lower_update (T d : ℤ) (H : ℤ → Prop) (hd : 0≤d) (hdT : d<T)
    (hH : ∀ z, H z → 0<z ∧ z<T-d) (z : ℤ) (hz : z<T-d) :
    (pattern T H z ∨ pattern T H (z-(T-d))) ↔
      pattern (T+(T-d)) (advance T d H) z := by
  have hshift : ¬pattern T H (z-(T-d)) := by intro h; have := h.1; omega
  have hreflect : ¬advance T d H (T+(T-d)-z) := by
    intro h
    have hb := advance_bound T d H hd hH _ h
    omega
  have hguard : d<T-z := by omega
  constructor
  · rintro (h | h)
    · refine ⟨h.1,by have := h.2.1; omega,?_,hreflect⟩
      rintro (hh | ⟨hh,_⟩)
      · exact h.2.2.1 hh
      · exact h.2.2.2 hh
    · exact False.elim (hshift h)
  · intro h
    left
    refine ⟨h.1,by omega,?_,?_⟩
    · intro hh
      exact h.2.2.1 (Or.inl hh)
    · intro hh
      exact h.2.2.1 (Or.inr ⟨hh,hguard⟩)

theorem pattern_step (T d : ℤ) (H : ℤ → Prop) (hd : 0≤d) (hdT : d<T)
    (hH : ∀ z, H z → 0<z ∧ z<T-d)
    (hpairs : ∀ z, H z → ∀ w, H w → z+w≠d) (z : ℤ) :
    (pattern T H z ∨ pattern T H (z-(T-d))) ↔
      pattern (T+(T-d)) (advance T d H) z := by
  by_cases hlo : z<T-d
  · exact lower_update T d H hd hdT hH z hlo
  by_cases hhi : T<z
  · have hw : T+(T-d)-z<T-d := by omega
    have h := lower_update T d H hd hdT hH (T+(T-d)-z) hw
    have he1 : T+(T-d)-z=T-(z-(T-d)) := by ring
    have he2 : T+(T-d)-z-(T-d)=T-z := by ring
    rw [pattern_reflect (T+(T-d)) (advance T d H) z] at h
    rw [he2,he1,pattern_reflect,pattern_reflect] at h
    exact or_comm.trans h
  · have hz0 : 0≤z := by omega
    have hzt : z≤T := by omega
    have hzT : z≤T+(T-d) := by omega
    have hnot1 : ¬advance T d H z := by
      intro h
      have hb := advance_bound T d H hd hH z h
      omega
    have hnot2 : ¬advance T d H (T+(T-d)-z) := by
      intro h
      have hb := advance_bound T d H hd hH _ h
      omega
    have hright : pattern (T+(T-d)) (advance T d H) z := ⟨hz0,hzT,hnot1,hnot2⟩
    have hleft : pattern T H z ∨ pattern T H (z-(T-d)) := by
      by_cases ht : H (T-z)
      · right
        have hn : ¬H (z-(T-d)) := by
          intro h
          have hp := hpairs (T-z) ht (z-(T-d)) h
          have he : T-z+(z-(T-d))=d := by ring
          exact hp he
        refine ⟨by omega,by omega,hn,?_⟩
        intro h
        have hb := hH _ h
        omega
      · left
        refine ⟨hz0,hzt,?_,ht⟩
        intro h
        have hb := hH _ h
        omega
    exact iff_of_true hleft hright

end A126326Gaps
#print axioms A126326Gaps.pattern_step
