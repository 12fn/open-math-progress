import MinimalSpin
namespace FourSquareRefinement.Spin

def adapt (f h : Spin) := if 2 ∣ f.W h then h else h.addMul h 2 0

lemma fixedColumns {f g h j : Spin} {v : Point} (hv : f.Produces g v)
    (hh : f.omegaPair h=0) (hj : f.omegaPair j=0) (he : h.omegaPair j=1)
    (hw : 2 ∣ f.W j) :
    ∃ u : Spin, ∃ a : ℤ, u=adapt f h ∧ f.omegaPair u=0 ∧ 2 ∣ f.W u ∧
      (u.omegaPair j=1 ∨ u.omegaPair j=2) ∧
      ∀ p q : Point, f.Produces u p → f.Produces j q → p.comb q a (h.omegaPair g) = v := by
  obtain ⟨hg,hx,hy,hz,hd,ht⟩ := hv
  have es : ∃ u : Spin, ∃ a : ℤ, u=adapt f h ∧ f.omegaPair u=0 ∧ 2 ∣ f.W u ∧
      (u.omegaPair j=1 ∨ u.omegaPair j=2) ∧
      a*(f.X u)=(g.omegaPair j)*(f.X h) ∧ a*(f.Y u)=(g.omegaPair j)*(f.Y h) ∧
      a*(f.Z u)=(g.omegaPair j)*(f.Z h) ∧ a*(f.W u)=(g.omegaPair j)*(f.W h) ∧
      a*(f.T u)=(g.omegaPair j)*(f.T h) := by
    by_cases hh' : 2 ∣ f.W h
    · exact ⟨h,g.omegaPair j,by simp [adapt,hh'],hh,hh',.inl he,rfl,rfl,rfl,rfl,rfl⟩
    have hm := spanW hg hh hj he
    have hd' : 2 ∣ g.omegaPair j := by
      have hp : 2 ∣ g.omegaPair j*(f.W h) := by
        rw [eq_sub_iff_add_eq.mpr hm.symm,hd]
        exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_right hw _)
      exact ((Int.prime_two.dvd_or_dvd hp).resolve_right hh')
    obtain ⟨a,ha⟩ := hd'
    refine ⟨h.addMul h 2 0,a,by simp [adapt,hh'],?_,⟨f.W h,?_⟩,.inr ?_,?_,?_,?_,?_,?_⟩
    · simp only [omegaPair,addMul] at *; linear_combination 2*hh
    · simp only [W,addMul]; ring
    · simp only [omegaPair,addMul] at *; linear_combination 2*he
    all_goals rw [ha]; simp only [X,Y,Z,W,T,addMul]; ring
  obtain ⟨u,a,had,hu,hd',hj',ex,ey,ez,ew,et⟩ := es
  refine ⟨u,a,had,hu,hd',hj',?_⟩
  intro p q hp hq
  obtain ⟨_,px,py,pz,pw,pt⟩ := hp
  obtain ⟨_,qx,qy,qz,qw,qt⟩ := hq
  have mx := spanX hg hh hj he
  have my := spanY hg hh hj he
  have mz := spanZ hg hh hj he
  have mw := spanW hg hh hj he
  have mt := spanT hg hh hj he
  rw [px] at ex
  rw [py] at ey
  rw [pz] at ez
  rw [pw] at ew
  rw [pt] at et
  rw [qx,hx] at mx
  rw [qy,hy] at my
  rw [qz,hz] at mz
  rw [qw,hd] at mw
  rw [qt,ht] at mt
  have e₁ : a*p.x+h.omegaPair g*q.x = v.x := by linear_combination ex-mx
  have e₂ : a*p.y+h.omegaPair g*q.y = v.y := by linear_combination ey-my
  have e₃ : a*p.z+h.omegaPair g*q.z = v.z := by linear_combination ez-mz
  have e₄ : a*p.w+h.omegaPair g*q.w = v.w := by linarith only [ew,mw]
  have e₅ : a*p.t+h.omegaPair g*q.t = v.t := by linear_combination et-mt
  unfold Point.comb
  rw [e₁,e₂,e₃,e₄,e₅]

lemma columnSpan {f g h j : Spin} {v : Point} (hv : f.Produces g v)
    (hh : f.omegaPair h=0) (hj : f.omegaPair j=0) (he : h.omegaPair j=1)
    (hw : 2 ∣ f.W j) :
    ∃ u : Spin, ∃ a : ℤ, f.omegaPair u=0 ∧ 2 ∣ f.W u ∧
      (u.omegaPair j=1 ∨ u.omegaPair j=2) ∧
      ∀ p q : Point, f.Produces u p → f.Produces j q → p.comb q a (h.omegaPair g) = v := by
  obtain ⟨u,a,_,hu,hd,he',ha⟩ := fixedColumns hv hh hj he hw
  exact ⟨u,a,hu,hd,he',ha⟩

lemma basis {f : Spin} {v : Point} (hv : f.Contains v) :
    ∃ p q : Point, ∃ a b : ℤ, f.Contains p ∧ f.Contains q ∧ p.comb q a b=v ∧
      (4*(p.N*q.N-(p.dot q)^2)=f.K ∨ p.N*q.N-(p.dot q)^2=f.K) := by
  obtain ⟨g,hg⟩ := hv
  obtain ⟨h,j,hh,hj,he,hw⟩ := dualAdjusted f
  obtain ⟨u,a,hu,hw',he',hm⟩ := columnSpan hg hh hj he hw
  obtain ⟨p,hp⟩ := ofEven hu hw'
  obtain ⟨q,hq⟩ := ofEven hj hw
  refine ⟨p,q,a,h.omegaPair g,⟨u,hp⟩,⟨j,hq⟩,hm p q hp hq,?_⟩
  have hd := producingDet hp hq
  rcases he' with h|h
  · left; rw [h] at hd; simpa using hd
  · right; rw [h] at hd; linarith

end FourSquareRefinement.Spin
