import RegOrigin
namespace FourSquareRefinement.Blade
variable {δ r s : ℤ} {f : Spin} {l : Grid}

lemma back (h : Inc f (coords δ (2*r) (2*s) l)) :
    2*P δ r s f=l.U*(axis δ f).A-(axis δ f).U*l.A ∧
    2*Q δ r s f=l.U*(axis δ f).E-(axis δ f).U*l.E ∧
    2*R δ r s f=(axis δ f).V*l.A-l.V*(axis δ f).A ∧
    2*S δ r s f=l.V*(axis δ f).E-(axis δ f).V*l.E := by
  simp only [Inc,coords] at h
  obtain ⟨h1,h2,h3,h4⟩ := h
  simp only [P,Q,R,S,axis]
  refine ⟨?_,?_,?_,?_⟩
  · linear_combination -f.a*h1+δ*f.b*h2
  · linear_combination -f.b*h1-f.a*h2
  · linear_combination -f.c*h3+δ*f.d*h4
  · linear_combination f.d*h3+f.c*h4

lemma backNorm {p : ℤ} (h : Inc f (coords δ (2*r) (2*s) l))
    (ha : p ∣ (axis δ f).A) (he : p ∣ (axis δ f).E)
    (hu : p ∣ (axis δ f).U) (hv : p ∣ (axis δ f).V) :
    p ∣ 2*(r^2+δ*s^2)*(f.a^2-δ*f.b^2) ∧
    p ∣ 2*(r^2+δ*s^2)*(f.c^2-δ*f.d^2) := by
  obtain ⟨h1,h2,h3,h4⟩ := back h
  constructor
  · rw [show 2*(r^2+δ*s^2)*(f.a^2-δ*f.b^2)=r*(2*P δ r s f)+δ*s*(2*Q δ r s f) by
      unfold P Q; ring,h1,h2]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_sub (dvd_mul_of_dvd_right ha _)
      (dvd_mul_of_dvd_left hu _)) _) (dvd_mul_of_dvd_right
      (dvd_sub (dvd_mul_of_dvd_right he _) (dvd_mul_of_dvd_left hu _)) _)
  rw [show 2*(r^2+δ*s^2)*(f.c^2-δ*f.d^2)=r*(2*R δ r s f)+δ*s*(2*S δ r s f) by
    unfold R S; ring,h3,h4]
  exact dvd_add (dvd_mul_of_dvd_right (dvd_sub (dvd_mul_of_dvd_left hv _)
    (dvd_mul_of_dvd_right ha _)) _) (dvd_mul_of_dvd_right
    (dvd_sub (dvd_mul_of_dvd_right he _) (dvd_mul_of_dvd_left hv _)) _)

end FourSquareRefinement.Blade
