import QSelect4
namespace FourSquareRefinement.QuarticEdge
variable {p q l n m : ℕ} {x y a b c d Q L B J f g h : ℤ}

lemma solve (hq : q.Prime) (h₇ : q%8=7) (h₃ : IsSquare (-3:ZMod q)) :
    ∃ r : ZMod q, r^4+2*r^2+4=0 := by
  have : Fact q.Prime := ⟨hq⟩
  have ht := Circle.two_ne hq (by omega)
  obtain ⟨s,hs⟩ := h₃
  let u := (s-1)/2
  have hu : u^2+u+1=0 := by
    unfold u
    field_simp
    linear_combination -hs
  have h1 : u^3=1 := by linear_combination (u-1)*hu
  have h2 : IsSquare (2:ZMod q) := (ZMod.exists_sq_eq_two_iff (by omega)).mpr (.inr h₇)
  have hh : IsSquare u := ⟨u^2,by linear_combination -u*h1⟩
  obtain ⟨r,hr⟩ := h2.mul hh
  refine ⟨r,?_⟩
  rw [← sq] at hr
  rw [show (4:ℕ)=2*2 by decide,pow_mul,← hr]
  linear_combination 4*hu

lemma produce (hq : q.Prime) (h₇ : q%8=7) (h₃ : IsSquare (-3:ZMod q)) :
    available q := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨r,hr⟩ := solve hq h₇ h₃
  have hh : 0<(q:ℤ) := by exact_mod_cast hq.pos
  obtain ⟨x,y,a,b,hd,hx,ha,hl,ho,hj,hu⟩ :=
    basis q hq.pos r q 0 r.val 1 (by unfold len;positivity) (by ring) (by simp) (by simp)
  apply select hq h₇ ⟨hh,hl,ho,hj,hu,by rw [gram,hd]⟩ hd (vanishes hr hx) (vanishes hr ha)
  apply vanishes hr
  push_cast
  rw [hx,ha,mul_sub]


end FourSquareRefinement.QuarticEdge
