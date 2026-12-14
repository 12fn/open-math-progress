import Gram
namespace FourSquareRefinement.Spin
open Point
variable {v p q r w : Point}

lemma Triple.null (h : Triple v p q r) (hv : v.Q=0) (hw : v.polar w=2)
    {x : Point} (he : v.polar x=0) : restrict p q r x x=0 := by
  obtain ⟨ha,hb,hc⟩ := h.orthogonal x
  obtain ⟨ha',hb',hc'⟩ := h.orthogonal w
  have hz : rows v (project p q r x) (project p q r w)*cols p q r=0 := by
    rw [polarMatrix]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [polarSwap _ p,polarSwap _ q,polarSwap _ r,h.polarP,h.polarQ,h.polarR,
        ha,hb,hc,ha',hb',hc']
  have he' : v.polar (project p q r x)=0 := by rw [h.onV,he,mul_zero]
  have hm := rankBlocks _ _ _ _ _ _ hz
  rw [nullGram h.nullP h.nullQ h.nullR,specialGram hv he',h.onV,hw,h.twice] at hm
  have hd := h.ne
  simpa [hd] using hm

lemma restrictLeft (p q r x y z : Point) (a b : ℤ) :
    restrict p q r (x.comb y a b) z = a*restrict p q r x z + b*restrict p q r y z :=
  polarLeft _ _ _ _ _

lemma restrictSquare (p q r x y : Point) (a b : ℤ) :
    restrict p q r (x.comb y a b) (x.comb y a b)=
      a^2*restrict p q r x x+2*a*b*restrict p q r x y+b^2*restrict p q r y y := by
  rw [restrictLeft,symmetry _ _ _ x,symmetry _ _ _ y,restrictLeft,restrictLeft,
    symmetry _ _ _ y x]
  ring

def partner (v p q r w : Point) :=
  (project p q r w).comb v 4 (-(restrict p q r w w))

lemma Triple.factor (h : Triple v p q r) (hv : v.Q=0) (hw : v.polar w=2) (x : Point) :
    4*restrict p q r x x=v.polar x*x.polar (partner v p q r w) := by
  have ht := h.null hv hw (x:=x.comb w 2 (-(v.polar x)))
    (by rw [polarRight,hw]; ring)
  rw [restrictSquare] at ht
  rw [partner,polarRight,← restrict,polarSwap x v]
  linear_combination ht

lemma Triple.partnerNe (h : Triple v p q r) (hv : v.Q=0) (hw : v.polar w=2) :
    v.polar (partner v p q r w) ≠ 0 := by
  rw [partner,polarRight,h.onV,hw,diagonal,hv]
  simp [h.ne]

end FourSquareRefinement.Spin
