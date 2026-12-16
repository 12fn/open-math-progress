import Recurrence
namespace FourSquareRefinement.Spin

def Split (v : Point) : Prop :=
  ∃ u w : Point, u.Q=0 ∧ w.Q=0 ∧ u.polar w=0 ∧ u.comb w 1 1=v ∧
    0 < u.N ∧ u.N < v.N ∧ 0 < w.N ∧ w.N < v.N

def Terminal (v : Point) : Prop :=
  ∃ p : Point, p.Q=0 ∧ p.polar v=0 ∧ 0 < p.N ∧ p.N ≤ 12 ∧ 2*|p.dot v| ≤ p.N

lemma splitStep {v p : Point} (hv : v.Q=0) (hp : p.Q=0) (ho : p.polar v=0)
    (hpos : 0 < p.N) (hl : p.N < v.N) (hr : p.N < 2*|p.dot v|) : Split v := by
  obtain ⟨e,he,hd⟩ : ∃ e : ℤ, e^2=1 ∧ e*(p.dot v)=|p.dot v| := by
    rcases le_total 0 (p.dot v) with h|h
    · exact ⟨1,by decide,by rw [one_mul,abs_of_nonneg h]⟩
    · exact ⟨-1,by decide,by rw [neg_one_mul,abs_of_nonpos h]⟩
  let u := p.comb v e 0
  let w := p.comb v (-e) 1
  have hu : u.N=p.N := by simp [u,Point.norm_comb,he]
  have hw : w.N=p.N+v.N-2*|p.dot v| := by
    rw [show w=p.comb v (-e) 1 by rfl,Point.norm_comb,neg_sq,he,← hd]; ring
  have heq : u.comb w 1 1=v := by
    cases v; simp only [u,w,Point.comb]; congr 1 <;> ring
  have hq := Point.cone_comb hp hv ho e 0
  have ht := Point.cone_comb hp hv ho (-e) 1
  refine ⟨u,w,hq,ht,?_,heq,by omega,by omega,?_,by omega⟩
  · have hc := congrArg Point.Q heq
    rw [hv] at hc
    change u.Q=0 at hq
    change w.Q=0 at ht
    simp only [Point.comb,Point.Q,Point.polar] at hc hq ht ⊢
    linear_combination hc-hq-ht
  · by_contra! h
    have hz : w.x=0 ∧ w.y=0 ∧ w.z=0 ∧ w.w=0 := by
      unfold Point.N at h
      constructor
      · nlinarith [sq_nonneg w.y,sq_nonneg w.z,sq_nonneg w.w]
      refine ⟨?_,?_,?_⟩ <;> nlinarith [sq_nonneg w.x,sq_nonneg w.y,sq_nonneg w.z,sq_nonneg w.w]
    have he' : (u.comb w 1 1).N=u.N := by
      simp [Point.N,Point.comb,hz.1,hz.2.1,hz.2.2.1,hz.2.2.2]
    rw [heq] at he'
    omega

theorem splitOrTerminal {v : Point} {n : ℕ} (hv : v.Q=0) (hsf : Squarefree n)
    (hn : v.N=(n:ℤ)) (hl : 64 < v.N) : Split v ∨ Terminal v := by
  obtain ⟨p,q,a,b,D,h⟩ := planeBound hv (by omega)
  have h₁ := h.left
  have h₂ : p.N < v.N := by nlinarith [h.short]
  by_cases hr : p.N < 2*|p.dot v|
  · exact .inl (splitStep hv h.cp h.transverse.1 h₁ h₂ hr)
  have hb := h.nonzero hsf hn (by omega)
  by_cases h' : 2 ≤ |b|
  · obtain ⟨he,hd⟩ := h.rightDescent (le_of_not_gt hr) h'
    exact .inl (splitStep hv h.cq h.transverse.2 (h₁.trans_le h.ordered) he hd)
  have hb' : |b|=1 := by rw [← Int.natCast_natAbs] at h' ⊢; omega
  exact .inr ⟨p,h.cp,h.transverse.1,h₁,h.tiny (le_of_not_gt hr) hb' hl,le_of_not_gt hr⟩

end FourSquareRefinement.Spin
