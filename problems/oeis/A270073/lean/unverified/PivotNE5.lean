import Pivot5
namespace FourSquareRefinement.Sector
open Spin Point
variable {n : ℕ} {v u : Point} {f g : Spin} {x y z w t m : ℤ}

lemma relation {a b : ℤ} (hn : ¬IsSquare (x*y)) (h : a^2*x=b^2*y) :
    a=0 ∧ b=0 := by
  constructor
  · by_contra he
    apply hn
    apply (Circle.cancel_square he _).mp
    exact ⟨b*y,by rw [← mul_assoc,h]; ring⟩
  by_contra he
  apply hn
  apply (Circle.cancel_square he _).mp
  exact ⟨a*x,by rw [mul_comm x,← mul_assoc,← h]; ring⟩

lemma pivot_ne (hn : ¬IsSquare (v.x*v.y)) (hf : f.Contains v) :
    pivot f≠0 := by
  obtain ⟨g,hg⟩ := hf
  intro h
  obtain ⟨ha,hb,_⟩ := coords (kernel hg)
  rw [h,zero_mul,left] at ha
  rw [h,mul_zero,zero_mul,right] at hb
  obtain ⟨ha,hc⟩ := relation (a:=f.a) (b:=f.c) hn (by linarith)
  obtain ⟨hd,hb⟩ := relation (a:=f.d) (b:=f.b) hn (by linarith)
  apply hn
  rw [← hg.2.1,X,hb,hc]
  exact ⟨0,by ring⟩

lemma no_aligned (hn : v.N%8=7) (hf : f.Contains v) : pivot f≠0 :=
  pivot_ne (not_square hn (cone hf.choose_spec)) hf

end FourSquareRefinement.Sector
