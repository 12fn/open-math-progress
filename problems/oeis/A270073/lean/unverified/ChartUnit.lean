import ChartOrigin
namespace FourSquareRefinement.Blade
variable {b : Bool} {r s : ℤ} {f : Spin}

def UnitAxis (l : Grid) := ∃ x y z w : ℤ, x*l.A+y*l.E+z*l.U+w*l.V=1

lemma originZero : Origin b r s f 0 := by
  simpa [Origin] using (show ∃ p, On b 0 0 f p from ⟨_,onRaw (axisInc _ _)⟩)

lemma originFour (h : UnitAxis (axis (signs b) f)) : Origin b r s f 4 := by
  obtain ⟨x,y,z,w,h⟩ := h
  have hA : Origin b r s f (4*(axis (signs b) f).A) :=
    ⟨_,by rw [mul_assoc,mul_assoc]; exact (firstChart _ _ _ _).rawOn⟩
  have hE : Origin b r s f (4*(axis (signs b) f).E) :=
    ⟨_,by rw [mul_assoc,mul_assoc]; exact (secondChart _ _ _ _).rawOn⟩
  have hi := (((originZero.mix hA x).mix hE y).mix (originU _ _ _ _) (4*z)).mix
    (originV _ _ _ _) (4*w)
  convert hi using 1
  linear_combination -4*h

lemma originOdd {u : ℤ} (h : Origin b r s f u) (h4 : Origin b r s f 4) (hu : ¬2 ∣ u) :
    Origin b r s f 1 := by
  obtain ⟨m,hm⟩ : ∃ m, u=2*m+1 := ⟨u/2,by omega⟩
  have hi := (originZero.mix h4 (m^2)).mix h (1-2*m)
  convert hi using 1
  rw [hm]
  ring

lemma unitOdd (h : UnitAxis (axis (signs b) f)) :
    ¬2 ∣ (axis (signs b) f).U ∨ ¬2 ∣ (axis (signs b) f).V := by
  obtain ⟨x,y,z,w,h⟩ := h
  by_contra! hn
  have hd : 2 ∣ signs b := by cases b <;> simp [signs]
  have hsq (a c : ℤ) (hu : 2 ∣ a^2+signs b*c^2) : 2 ∣ a :=
    Int.prime_two.dvd_of_dvd_pow ((dvd_add_left (dvd_mul_of_dvd_left hd (c^2))).mp hu)
  have ha := hsq f.a f.b hn.1
  have hc := hsq f.c f.d hn.2
  have hA : 2 ∣ (axis (signs b) f).A := dvd_sub (dvd_mul_of_dvd_left ha _)
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _)
  have hE : 2 ∣ (axis (signs b) f).E := dvd_add (dvd_mul_of_dvd_left ha _)
    (dvd_mul_of_dvd_right hc _)
  have hi := dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right hA x)
    (dvd_mul_of_dvd_right hE y)) (dvd_mul_of_dvd_right hn.1 z)) (dvd_mul_of_dvd_right hn.2 w)
  rw [h] at hi
  omega

theorem origin (h : UnitAxis (axis (signs b) f)) (r s : ℤ) :
    ∃ p, On b r s f p := by
  suffices hi : Origin b r s f 1 by simpa [Origin] using hi
  rcases unitOdd h with hu|hv
  · exact originOdd (originU _ _ _ _) (originFour h) hu
  exact originOdd (originV _ _ _ _) (originFour h) hv

end FourSquareRefinement.Blade
