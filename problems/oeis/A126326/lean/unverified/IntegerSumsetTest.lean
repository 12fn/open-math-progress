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
namespace A126326Gaps

def geometry (e h d : ℤ) (H : ℤ → Prop) : Prop :=
  0<d ∧ 2*d<h ∧ h<e ∧ H h ∧ H d ∧
    ∀ z, H z → 0<z ∧ (z=h ∨ z=d ∨ 2*z<d)

theorem geometry_bound {e h d : ℤ} {H : ℤ → Prop} (hg : geometry e h d H)
    {z : ℤ} (hz : H z) : 0<z ∧ z≤h := by
  obtain ⟨hd,hdh,hhe,_,_,hH⟩ := hg
  obtain ⟨hp,hz | hz | hz⟩ := hH z hz <;> constructor <;> omega

theorem geometry_no_pair {e h d : ℤ} {H : ℤ → Prop} (hg : geometry e h d H)
    (z : ℤ) (hz : H z) (w : ℤ) (hw : H w) : z+w≠d := by
  obtain ⟨hd,hdh,hhe,_,_,hH⟩ := hg
  obtain ⟨hzp,hzh | hzd | hzs⟩ := hH z hz <;>
    obtain ⟨hwp,hwh | hwd | hws⟩ := hH w hw <;> omega

theorem geometry_advance {e h d : ℤ} {H : ℤ → Prop} (hg : geometry e h d H) :
    advance (2*e+h) d H = (fun z => H z ∨ z=2*e) := by
  funext z
  apply propext
  obtain ⟨hd,hdh,hhe,hh,_,hH⟩ := hg
  constructor
  · rintro (hz | ⟨hz,ht⟩)
    · exact Or.inl hz
    · right
      obtain ⟨hp,hz | hz | hz⟩ := hH _ hz <;> omega
  · rintro (hz | hz)
    · exact Or.inl hz
    · right
      have he : 2*e+h-z=h := by omega
      rw [he]
      exact ⟨hh,by omega⟩

theorem pair_geometry {e h d : ℤ} {H : ℤ → Prop} (hg : geometry e h d H) :
    geometry (2*e+2*h-d) (2*e) h (fun z => H z ∨ z=2*e) := by
  obtain ⟨hd,hdh,hhe,hh,hdH,hH⟩ := hg
  refine ⟨by omega,by omega,by omega,Or.inr rfl,Or.inl hh,?_⟩
  intro z hz
  rcases hz with hz | hz
  · obtain ⟨hp,hz | hz | hz⟩ := hH z hz
    · exact ⟨hp,Or.inr (Or.inl hz)⟩
    · exact ⟨hp,Or.inr (Or.inr (by omega))⟩
    · exact ⟨hp,Or.inr (Or.inr (by omega))⟩
  · exact ⟨by omega,Or.inl hz⟩

theorem pair_pattern {e h d : ℤ} {H : ℤ → Prop} (hg : geometry e h d H) (z : ℤ) :
    (pattern (2*e+h) H z ∨ pattern (2*e+h) H (z-(2*e+h-d))) ∨
      (pattern (2*e+h) H (z-(2*e+2*h-d)) ∨
        pattern (2*e+h) H (z-(2*e+2*h-d)-(2*e+h-d))) ↔
    pattern (2*(2*e+2*h-d)+2*e) (fun t => H t ∨ t=2*e) z := by
  have hd : 0<d := hg.1
  have hdh : 2*d<h := hg.2.1
  have hhe : h<e := hg.2.2.1
  have hbound : ∀ t, H t → 0<t ∧ t<2*e+h-d := by
    intro t ht
    have hb := geometry_bound hg ht
    omega
  have hfirst (t : ℤ) := pattern_step (2*e+h) d H (by omega) (by omega)
    hbound (geometry_no_pair hg) t
  simp only [geometry_advance hg] at hfirst
  rw [hfirst z,hfirst (z-(2*e+2*h-d))]
  have hsecondbound : ∀ t, (H t ∨ t=2*e) → 0<t ∧ t<(2*e+h+(2*e+h-d))-2*e := by
    intro t ht
    rcases ht with ht | ht
    · have hb := geometry_bound hg ht
      omega
    · omega
  have hsecondpair : ∀ t, (H t ∨ t=2*e) → ∀ w, (H w ∨ w=2*e) → t+w≠2*e := by
    intro t ht w hw
    rcases ht with ht | ht <;> rcases hw with hw | hw
    · have ht' := geometry_bound hg ht
      have hw' := geometry_bound hg hw
      omega
    · have ht' := geometry_bound hg ht
      omega
    · have hw' := geometry_bound hg hw
      omega
    · omega
  have hsecond := pattern_step (2*e+h+(2*e+h-d)) (2*e) (fun t => H t ∨ t=2*e)
    (by omega) (by omega) hsecondbound hsecondpair z
  have hadvance : advance (2*e+h+(2*e+h-d)) (2*e) (fun t => H t ∨ t=2*e) =
      (fun t => H t ∨ t=2*e) := by
    funext t
    apply propext
    constructor
    · rintro (ht | ⟨ht,hh⟩)
      · exact ht
      · rcases ht with ht | ht
        · have hb := geometry_bound hg ht
          omega
        · omega
    · exact Or.inl
  rw [hadvance] at hsecond
  convert hsecond using 1 <;> congr 2 <;> ring

end A126326Gaps
namespace A126326Gaps

def sumReach (S : Finset ℤ) (z : ℤ) : Prop := ∃ U ⊆ S, ∑ u ∈ U, u = z

theorem sumReach_insert (S : Finset ℤ) (x z : ℤ) (hx : x∉S) :
    sumReach (insert x S) z ↔ sumReach S z ∨ sumReach S (z-x) := by
  constructor
  · rintro ⟨U,hU,he⟩
    by_cases h : x∈U
    · right
      have hh := Finset.add_sum_erase U (fun t : ℤ => t) h
      rw [he] at hh
      exact ⟨U.erase x,Finset.subset_insert_iff.mp hU,by omega⟩
    · exact Or.inl ⟨U,(Finset.subset_insert_iff_of_notMem h).mp hU,he⟩
  · rintro (⟨U,hU,he⟩ | ⟨U,hU,he⟩)
    · exact ⟨U,hU.trans (Finset.subset_insert x S),he⟩
    · refine ⟨insert x U,Finset.insert_subset_insert x hU,?_⟩
      rw [Finset.sum_insert (fun h => hx (hU h)),he]
      omega

theorem sumReach_reflect (S : Finset ℤ) (z : ℤ) :
    sumReach S z ↔ sumReach S ((∑ u ∈ S,u)-z) := by
  have hforward (t : ℤ) : sumReach S t → sumReach S ((∑ u ∈ S,u)-t) := by
    rintro ⟨U,hU,he⟩
    refine ⟨S\U,Finset.sdiff_subset,?_⟩
    have h := Finset.sum_sdiff hU (f := fun t : ℤ => t)
    rw [he] at h
    omega
  constructor
  · exact hforward z
  · intro h
    have hh := hforward _ h
    simpa only [sub_sub_cancel] using hh

theorem sumReach_pair {e h d : ℤ} {H : ℤ → Prop} (hg : geometry e h d H)
    (S : Finset ℤ) (hbound : ∀ t∈S, t≤e)
    (hs : ∀ z, sumReach S z ↔ pattern (2*e+h) H z) (z : ℤ) :
    sumReach (insert (2*e+2*h-d) (insert (2*e+h-d) S)) z ↔
      pattern (2*(2*e+2*h-d)+2*e) (fun t => H t ∨ t=2*e) z := by
  have hd : 0<d := hg.1
  have hdh : 2*d<h := hg.2.1
  have hhe : h<e := hg.2.2.1
  have hx : 2*e+h-d∉S := by
    intro h
    have hb := hbound _ h
    omega
  have hy : 2*e+2*h-d∉insert (2*e+h-d) S := by
    intro h
    rcases Finset.mem_insert.mp h with h | h
    · omega
    · have hb := hbound _ h
      omega
  rw [sumReach_insert _ _ _ hy,sumReach_insert _ _ _ hx,sumReach_insert _ _ _ hx]
  simp only [hs]
  exact pair_pattern hg z

end A126326Gaps

#print axioms A126326Gaps.sumReach_pair
