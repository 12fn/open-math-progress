import OrMinimum6
namespace FourSquareRefinement.Oriented
open Point Spin
variable {f : Spin} {u v w : Point} {n a b c K i j : ℤ}

def Optimal (n : ℤ) (u v : Point) (r : ℤ) :=
  0<r ∧ (∃ w, InSpan u v w ∧ 0≤w.x*w.y ∧ w.N=n*r) ∧
  ∀ w, InSpan u v w → 0≤w.x*w.y → 0<w.N → n*r≤w.N

lemma best_spec (h : Frame f n K a b c u v)
    (hb : 0≤b) (hr : 2*b≤a) (hc : a≤c) :
    Optimal n u v (best a b c u v) := by
  have ha := h.first
  refine ⟨by unfold best; split_ifs <;> omega,?_,?_⟩
  · unfold best
    split
    next hu => exact ⟨u,⟨1,0,by simp [comb]⟩,hu,h.nu⟩
    next hu =>
      split
      next hv => exact ⟨v,⟨0,1,by simp [comb]⟩,hv,h.nv⟩
      next hv =>
        have h₁ : u.dot v<u.N := by
          rw [h.mid,h.nu];exact mul_lt_mul_of_pos_left (by omega) h.pos
        have h₂ : u.dot v<v.N := by
          rw [h.mid,h.nv];exact mul_lt_mul_of_pos_left (by omega) h.pos
        have h₃ : 0≤u.dot v := by rw [h.mid];exact mul_nonneg h.pos.le hb
        have hl := ((orient h.hu h.hv h₃ h₁ h₂).resolve_left hu).resolve_left hv
        refine ⟨_,⟨-1,1,?_⟩,hl.2,?_⟩
        · simp only [comb];congr 1 <;> ring
        rw [norm_comb,symmDot v u,h.nu,h.nv,h.mid];ring
  rintro w ⟨i,j,rfl⟩ hx hn
  have ht : i≠0 ∨ j≠0 := by
    by_contra! e
    simp [norm_comb,e] at hn
  rw [norm_comb,h.nu,h.mid,h.nv]
  linear_combination mul_le_mul_of_nonneg_left (min_form ha hb hr hc ht hx) h.pos.le

lemma Optimal.transfer {s t : Point} {r : ℤ} (h : Optimal n u v r)
    (he : ∀ w, InSpan u v w ↔ InSpan s t w) : Optimal n s t r := by
  unfold Optimal at *
  simpa only [he] using h
end FourSquareRefinement.Oriented
