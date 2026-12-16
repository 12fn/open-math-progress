import SmallD
namespace FourSquareRefinement.Spin

def Full (f : Spin) (D : ℤ) (p q : Point) :=
  f.Contains p ∧ f.Contains q ∧ p.N*q.N-(p.dot q)^2=D ∧
  ∀ v, f.Contains v → ∃ a b : ℤ, p.comb q a b=v

lemma fullExists (f : Spin) :
    ∃ p q : Point, ∃ D : ℤ, (4*D=f.K ∨ D=f.K) ∧ Full f D p q := by
  obtain ⟨h,j,hh,hj,he,hw⟩ := dualAdjusted f
  obtain ⟨q,hq⟩ := ofEven hj hw
  obtain ⟨u,_,rfl,hu,hw',he',_⟩ := fixedColumns hq hh hj he hw
  obtain ⟨p,hp⟩ := ofEven hu hw'
  refine ⟨p,q,_,?_,⟨_,hp⟩,⟨j,hq⟩,rfl,?_⟩
  · have hd := producingDet hp hq
    rcases he' with h|h
    · left; rw [h] at hd; simpa using hd
    · right; rw [h] at hd; linarith
  · rintro v ⟨g,hg⟩
    obtain ⟨u,a,rfl,_,_,_,hm⟩ := fixedColumns hg hh hj he hw
    exact ⟨_,_,hm p q hp hq⟩

variable {f : Spin} {D : ℤ} {p q : Point}

lemma Full.atPoint (h : Full f D p q) {v : Point} (hv : f.Contains v) :
    Basis f v D p q := ⟨h.1,h.2.1,h.2.2.1,h.2.2.2 v hv⟩

lemma Full.switch (h : Full f D p q) (k : ℤ) : Full f D (q.comb p 1 (-k)) p := by
  have hs := switched (h.atPoint h.1) k
  exact ⟨hs.1,hs.2.1,hs.2.2.1,fun _ hv => (switched (h.atPoint hv) k).2.2.2⟩

lemma Full.exchange (h : Full f D p q) : Full f D q p := by
  refine ⟨h.2.1,h.1,?_,?_⟩
  · rw [mul_comm,show q.dot p=p.dot q by unfold Point.dot; ring]; exact h.2.2.1
  · intro v hv
    obtain ⟨a,b,he⟩ := h.2.2.2 v hv
    refine ⟨b,a,?_⟩
    rw [← he]; simp only [Point.comb]; congr 1 <;> ring

end FourSquareRefinement.Spin
