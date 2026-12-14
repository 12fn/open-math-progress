import LinearLimit
namespace FourSquareRefinement.Blade

def RNorm (c h : ℚ) := ∃ x y : ℚ, x^2+c*y^2=h
variable {c h a k : ℚ}

lemma RNorm.mul (ha : RNorm c a) (hh : RNorm c h) : RNorm c (a*h) := by
  obtain ⟨x,y,rfl⟩ := ha
  obtain ⟨u,v,rfl⟩ := hh
  exact ⟨x*u-c*y*v,x*v+y*u,by ring⟩

lemma RNorm.cancel (ha : RNorm c a) (hn : a≠0) : RNorm c (a*h) ↔ RNorm c h := by
  refine ⟨?_,ha.mul⟩
  intro hh
  obtain ⟨x,y,hxy⟩ := ha.mul hh
  refine ⟨x/a,y/a,?_⟩
  field_simp
  linear_combination hxy

lemma RNorm.swap (hh : RNorm c h) (hn : h≠0) : RNorm (-h) (-c) := by
  obtain ⟨x,y,rfl⟩ := hh
  by_cases hy : y=0
  · subst y
    simp only [ne_eq,zero_pow,OfNat.ofNat_ne_zero,not_false_eq_true,mul_zero,add_zero,
      pow_eq_zero_iff] at hn
    refine ⟨(1-c)/2,(1+c)/(2*x),?_⟩
    field_simp
    ring
  refine ⟨x/y,1/y,?_⟩
  field_simp
  ring

lemma RNorm.iffSwap (hc : c≠0) (hh : h≠0) : RNorm c h ↔ RNorm (-h) (-c) := by
  exact ⟨fun g => g.swap hh,fun g => by simpa using g.swap (neg_ne_zero.mpr hc)⟩

lemma RNorm.switch (hh : h≠0) (hc : c≠0) (hk : k≠0)
    (he : RNorm (c*k) h) : RNorm c h ↔ RNorm (-k) h := by
  rw [iffSwap hc hh, iffSwap (neg_ne_zero.mpr hk) hh, neg_neg]
  have hi := he.swap hh
  rw [← neg_mul] at hi
  constructor
  · intro h1
    exact (h1.cancel (neg_ne_zero.mpr hc)).mp hi
  intro h1
  rw [mul_comm] at hi
  exact (h1.cancel hk).mp hi

end FourSquareRefinement.Blade
