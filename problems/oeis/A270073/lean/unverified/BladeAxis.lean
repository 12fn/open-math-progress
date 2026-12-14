import BladeIff
namespace FourSquareRefinement.Blade

def axis (δ : ℤ) (f : Spin) : Grid :=
  ⟨f.a*f.c-δ*f.b*f.d,f.a*f.d+f.b*f.c,f.a^2+δ*f.b^2,f.c^2+δ*f.d^2⟩

lemma axisInc (δ : ℤ) (f : Spin) : Inc f (coords δ 0 0 (axis δ f)) := by
  simp only [Inc,coords,axis]
  exact ⟨by ring,by ring,by ring,by ring⟩

lemma axisNZ {f : Spin} (hf : 0<wt f) (b : Bool) :
    (axis (signs b) f).U≠0 ∨ (axis (signs b) f).V≠0 := by
  have h (x y : ℤ) (he : x^2+signs b*y^2=0) : x=0 ∧ y=0 := by
    by_cases hy : y=0
    · exact ⟨by rw [hy] at he; nlinarith,hy⟩
    cases b
    · exact (Pell.nonsquare (d:=6) (a:=x) (by decide +kernel) hy (by
        norm_num [signs] at he; linarith)).elim
    · norm_num [signs] at he
      nlinarith [sq_pos_of_ne_zero hy]
  by_contra! hn
  obtain ⟨ha,hb⟩ := h f.a f.b hn.1
  obtain ⟨hc,hd⟩ := h f.c f.d hn.2
  simp [wt,ha,hb,hc,hd] at hf

def times (q : Grid) (k : ℤ) : Grid := ⟨k*q.A,k*q.E,k*q.U,k*q.V⟩

lemma propU {δ : ℤ} {f : Spin} {q : Grid} (h : Inc f (coords δ 0 0 q)) :
    times q (axis δ f).U=times (axis δ f) q.U := by
  simp only [Inc,coords,sub_zero,zero_sub] at h
  obtain ⟨h1,h2,h3,h4⟩ := h
  simp only [times,axis,Grid.mk.injEq]
  refine ⟨?_,?_,mul_comm _ _,?_⟩
  · linear_combination -f.a*h1+δ*f.b*h2
  · linear_combination -f.b*h1-f.a*h2
  · linear_combination -f.a*h3-δ*f.b*h4-f.c*h1-δ*f.d*h2

lemma propV {δ : ℤ} {f : Spin} {q : Grid} (h : Inc f (coords δ 0 0 q)) :
    times q (axis δ f).V=times (axis δ f) q.V := by
  have hu := congrArg Grid.V (propU h)
  simp only [Inc,coords,sub_zero,zero_sub] at h
  obtain ⟨h1,h2,h3,h4⟩ := h
  simp only [times,axis,Grid.mk.injEq] at hu ⊢
  refine ⟨?_,?_,by linarith,mul_comm _ _⟩
  · linear_combination f.c*h3-δ*f.d*h4
  · linear_combination f.d*h3+f.c*h4

end FourSquareRefinement.Blade
