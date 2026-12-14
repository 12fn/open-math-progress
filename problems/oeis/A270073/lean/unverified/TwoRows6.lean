import TwoRow6
namespace FourSquareRefinement.TwoPivot
open Spin Sector River
variable {n : ℕ} {x y a b c d m z w u v : ℤ} {f g : Spin}

def Rows (x y : ℤ) (f : Spin) :=
  (2 ∣ f.a ∧ 2 ∣ f.d ∧ 2 ∣ y) ∨ (2 ∣ f.b ∧ 2 ∣ f.c ∧ 2 ∣ x) ∨
  (2 ∣ f.a+f.c ∧ 2 ∣ f.d+f.b ∧ 2 ∣ y-x)

lemma Data.rows (h : Data n x y f z w) : Rows x y f := by
  have hm := h.det
  have hh := no_four hm
  rw [abs_eq_max_neg] at hm
  have hr : row f.a f.b f.c f.d := row_of_det (show 2 ∣ pivot f by omega)
  obtain ⟨hl,he⟩ := h.mods
  unfold row at hr
  unfold Rows
  rcases (by omega : x%2=0 ∨ x%2=1) with hx|hx <;>
    rcases (by omega : y%2=0 ∨ y%2=1) with hy|hy <;>
    simp [hx,hy] at hl he <;> omega

def seed (x y : ℤ) (s : State) :=
  (s.A= -2*x ∧ s.B=0 ∧ 2*s.C=y) ∨
  (2*s.A= -x ∧ s.B=0 ∧ s.C=2*y) ∨
  (s.A= -2*x ∧ (s.B=x ∨ s.B= -x) ∧ 2*s.C=y-x)

lemma seed.ord {s : State} (hs : seed x y s) (hx : 0≤x) (hy : x≤y) : ordered s := by
  unfold seed at hs
  unfold ordered
  omega

lemma seed.discriminant {s : State} (hs : seed x y s) : disc s=x*y := by
  unfold disc
  rcases hs with ⟨ha,hb,hc⟩|⟨ha,hb,hc⟩|⟨ha,hb|hb,hc⟩
  · rw [ha,hb,← hc];ring
  · rw [hb,hc,show x= -2*s.A by omega];ring
  all_goals rw [ha,hb,show y=2*s.C+x by omega];ring

end FourSquareRefinement.TwoPivot
