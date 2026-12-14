import ChartBack
namespace FourSquareRefinement.Blade

variable {b : Bool} {r s : ℤ} {f : Spin} {p : ℕ} {l : Grid}

lemma vanish (hp : p.Prime) (hl : 3 < p)
    (hn : ¬(p:ℤ) ∣ r^2+signs b*s^2) (x y : ℤ)
    (hu : (p:ℤ) ∣ x^2+signs b*y^2)
    (he : (p:ℤ) ∣ 2*(r^2+signs b*s^2)*(x^2-signs b*y^2)) :
    (p:ℤ) ∣ x ∧ (p:ℤ) ∣ y := by
  have hpr := Nat.prime_iff_prime_int.mp hp
  have h2 := notTwo hl
  have h6 : ¬(p:ℤ) ∣ 6 := by
    rw [show (6:ℤ)=2*3 by decide]
    intro h
    have := Int.le_of_dvd (by decide : (0:ℤ)<3) ((hpr.dvd_or_dvd h).resolve_left h2)
    omega
  have hd : ¬(p:ℤ) ∣ signs b := by cases b <;> simpa [signs] using h6
  have hv := (hpr.dvd_or_dvd he).resolve_left
    (fun h => hn ((hpr.dvd_or_dvd h).resolve_left h2))
  have hx := dvd_add hu hv
  rw [show x^2+signs b*y^2+(x^2-signs b*y^2)=2*x^2 by ring] at hx
  have hx' := (hpr.dvd_or_dvd hx).resolve_left h2
  exact ⟨hpr.dvd_of_dvd_pow hx',hpr.dvd_of_dvd_pow
    ((hpr.dvd_or_dvd ((dvd_add_right hx').mp hu)).resolve_left hd)⟩

lemma common (hp : p.Prime) (hl : 3 < p) (hf : Primitive f)
    (h : Inc f (coords (signs b) (2*r) (2*s) l))
    (ha : (p:ℤ) ∣ (axis (signs b) f).A) (he : (p:ℤ) ∣ (axis (signs b) f).E)
    (hu : (p:ℤ) ∣ (axis (signs b) f).U) (hv : (p:ℤ) ∣ (axis (signs b) f).V) :
    (p:ℤ) ∣ r^2+signs b*s^2 := by
  by_contra hn
  obtain ⟨h1,h2⟩ := backNorm h ha he hu hv
  obtain ⟨ha,hb⟩ := vanish hp hl hn f.a f.b hu h1
  obtain ⟨hc,hd⟩ := vanish hp hl hn f.c f.d hv h2
  exact noCommon hf hp ha hb hc hd

lemma commonBound (hf : 0 < wt f)
    (hu : (p:ℤ) ∣ (axis (signs b) f).U) (hv : (p:ℤ) ∣ (axis (signs b) f).V) :
    (p:ℤ) ≤ wt f := by
  rcases axisNZ hf b with h|h
  · apply le_trans (Int.le_of_dvd (abs_pos.mpr h) (show (p:ℤ) ∣ |(axis (signs b) f).U| by rcases abs_choice (axis (signs b) f).U with he|he <;> simp [he,hu]))
    cases b <;> simp only [axis,signs,wt,if_true,Bool.false_eq_true,if_false,abs_le] <;>
      constructor <;> nlinarith
  apply le_trans (Int.le_of_dvd (abs_pos.mpr h) (show (p:ℤ) ∣ |(axis (signs b) f).V| by rcases abs_choice (axis (signs b) f).V with he|he <;> simp [he,hv]))
  cases b <;> simp only [axis,signs,wt,if_true,Bool.false_eq_true,if_false,abs_le] <;>
    constructor <;> nlinarith

end FourSquareRefinement.Blade
