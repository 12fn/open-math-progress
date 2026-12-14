-- Paired-gap observation: https://github.com/lefttosolve2/open-math-agents/pull/125829
-- Independent formalization of the additive update.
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
  have hsub : (2*e+h+(2*e+h-d))-2*e=2*e+2*h-d := by ring
  have htotal : (2*e+h+(2*e+h-d))+(2*e+2*h-d)=2*(2*e+2*h-d)+2*e := by ring
  simpa only [hsub,htotal] using hsecond

end A126326Gaps
