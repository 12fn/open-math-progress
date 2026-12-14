import LimitGram
namespace FourSquareRefinement.Spin
open Point

lemma unitExists {v m : Point} (h : v.polar m≠0) : ∃ e : Point, Box e 1 ∧ e.polar m ≠ 0 := by
  by_contra! hh
  have hx := hh ⟨1,0,0,0,0⟩ (by simp [Box])
  have hy := hh ⟨0,1,0,0,0⟩ (by simp [Box])
  have hz := hh ⟨0,0,1,0,0⟩ (by simp [Box])
  have hw := hh ⟨0,0,0,1,0⟩ (by simp [Box])
  have ht := hh ⟨0,0,0,0,1⟩ (by simp [Box])
  apply h
  simp only [polar] at *
  linear_combination v.x*hx+v.y*hy+v.z*hz+v.w*hw+v.t*ht

lemma boxSum {u w : Point} (hu : Box u 1) (hw : Box w 1) :
    Box (u.comb w 1 1) 2 ∧ Box (u.comb w 1 (-1)) 2 := by
  obtain ⟨ha,hb,hc,hd,he⟩ := hu
  obtain ⟨ha',hb',hc',hd',he'⟩ := hw
  simp only [Box,comb,one_mul,neg_one_mul,← sub_eq_add_neg]
  exact ⟨⟨addAbs ha ha',addAbs hb hb',addAbs hc hc',addAbs hd hd',addAbs he he'⟩,
    subAbs ha ha',subAbs hb hb',subAbs hc hc',subAbs hd hd',subAbs he he'⟩

variable {v p q r : Point}

lemma Triple.coordinate (h : Triple v p q r) (hv : v.Q=0) {w : Point} (hw : v.polar w=2)
    {e : Point} (he : Box e 1) : |v.polar e| ≤ 560000000 := by
  obtain ⟨j,hj,hj'⟩ := unitExists (h.partnerNe hv hw)
  by_cases hm : e.polar (partner v p q r w)=0
  · obtain ⟨h₁,h₂⟩ := boxSum he hj
    have hp := h.limit hv hw h₁ (by simp [polarLeft,hm,hj'])
    have hn := h.limit hv hw h₂ (by simp [polarLeft,hm,hj'])
    rw [polarRight,abs_le] at hp hn
    rw [abs_le]
    constructor <;> linarith
  apply h.limit hv hw _ hm
  unfold Box at *
  obtain ⟨_,_,_,_,_⟩ := he
  exact ⟨by omega,by omega,by omega,by omega,by omega⟩

end FourSquareRefinement.Spin
