import PivotMinGap5
namespace FourSquareRefinement.PivotMin
open Sector Spin
variable {f g : Spin} {v : Point} {a b c D : ℤ}

lemma minimal (hq : v.Q=0) :
    ∃ f : Spin, f.Contains v ∧ ∀ u : Spin, u.Contains v → |pivot f|≤|pivot u| := by
  classical
  obtain ⟨f,g,h⟩ := decompose v hq
  have he : ∃ k : ℕ, ∃ a : Spin, a.Contains v ∧ (pivot a).natAbs=k :=
    ⟨_,f,⟨g,h⟩,rfl⟩
  obtain ⟨u,hu,hk⟩ := Nat.find_spec he
  refine ⟨u,hu,?_⟩
  intro t ht
  have hl := Nat.find_min' he (m:=(pivot t).natAbs) ⟨t,ht,rfl⟩
  rw [← Int.natCast_natAbs,← Int.natCast_natAbs,hk]
  omega

theorem dichotomy (hq : v.Q=0) (hx : 0<v.x*v.y) (hn : ¬IsSquare (v.x*v.y)) :
    ∃ f : Spin, f.Contains v ∧ pivot f≠0 ∧
      (4*(v.x*v.y)=5*pivot f^2 ∨ 2*pivot f^2≤v.x*v.y) := by
  obtain ⟨f,hf,hl⟩ := minimal hq
  have ha := pivot_ne hn hf
  obtain ⟨g,hg⟩ := hf
  obtain ⟨k,hk⟩ := center_signed ha (mid f g)
  obtain ⟨hh,hb⟩ := shift hg k
  generalize f.addMul g (-k) 1=t at hh hb
  rw [← hb] at hk
  have ht (j : ℤ) : |pivot f|≤|pivot f*j^2-2*mid f t*j+pivot t| := by
    rw [← sub hh]
    exact hl _ ⟨_,changeBasis hh j⟩
  refine ⟨f,⟨t,hh⟩,ha,?_⟩
  rw [← disc hh] at hx ⊢
  apply gap hx hk
  · simpa using ht 0
  · rw [show pivot f+pivot t+2*mid f t=pivot f*(-1)^2-2*mid f t*(-1)+pivot t by ring]
    exact ht _
  rw [show pivot f+pivot t-2*mid f t=pivot f*1^2-2*mid f t*1+pivot t by ring]
  exact ht _

end FourSquareRefinement.PivotMin
