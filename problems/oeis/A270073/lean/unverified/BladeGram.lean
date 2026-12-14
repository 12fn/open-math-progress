import Blades
namespace FourSquareRefinement.Blade

def wt (f : Spin) := f.a^2+6*f.b^2+f.c^2+6*f.d^2
def dot (f g : Spin) := f.a*g.a+6*f.b*g.b+f.c*g.c+6*f.d*g.d
def area (s : Six) := 6*s.u^2+s.p^2+6*s.q^2+6*s.r^2+36*s.j^2+6*s.v^2

lemma gram (f g : Spin) : wt f * wt g - dot f g ^ 2 = area (wedge f g) := by
  simp only [wt,dot,area,wedge]
  ring

lemma gramPos {s : Six} (hs : 0 < area s) {f g : Spin} (h : wedge f g=s) :
    0 < wt f := by
  have hh := gram f g
  rw [h] at hh
  exact pos_of_mul_pos_left (show 0 < wt f * wt g by nlinarith) (by unfold wt; positivity)

lemma twist (f g : Spin) (k : ℤ) : wedge (f.addMul g k (-1)) f=wedge f g := by
  simp only [wedge,Spin.addMul]
  congr 1 <;> ring

lemma normTwist (f g : Spin) (k : ℤ) :
    wt f * wt (f.addMul g k (-1)) =
      (dot f g-wt f*k)^2+wt f * wt g-dot f g^2 := by
  simp only [wt,dot,Spin.addMul]
  ring

lemma reduce {s : Six} (hs : 0 < area s) (hr : rel s=0) :
    ∃ f g, wedge f g=s ∧ 0 < wt f ∧ 3*wt f^2 ≤ 4*area s := by
  classical
  have hex : ∃ n : ℕ, ∃ f g, wedge f g=s ∧ wt f=n := by
    obtain ⟨f,g,h⟩ := pair hr
    exact ⟨_,f,g,h,(Int.toNat_of_nonneg (gramPos hs h).le).symm⟩
  obtain ⟨f,g,h,he⟩ := Nat.find_spec hex
  have hp := gramPos hs h
  obtain ⟨k,hl,hu⟩ := center (wt f) (dot f g) hp
  let v := f.addMul g k (-1)
  have hv : wedge v f=s := (twist f g k).trans h
  have hv' : wt v=(wt v).toNat := (Int.toNat_of_nonneg (gramPos hs hv).le).symm
  have hmin : wt f ≤ wt v := by
    rw [he,hv']
    exact_mod_cast Nat.find_min' hex ⟨v,f,hv,hv'⟩
  refine ⟨f,g,h,hp,?_⟩
  have hm := mul_le_mul_of_nonneg_left hmin hp.le
  unfold v at hm
  rw [normTwist] at hm
  rw [← h,← gram]
  nlinarith only [hm,mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]

end FourSquareRefinement.Blade
