import ShortSetup5
namespace FourSquareRefinement.Shortest
open Point Collision
variable {p m k : ℕ} {u v w a b : Point} {M d i j r s : ℤ}

def energy (M H a b : ℤ) := M*(a-b)^2+H*a*b

lemma energy_symm (M H a b : ℤ) : energy M H a b=energy M H b a := by
  unfold energy;ring

lemma energy_norm (hu : u.N=M) (hv : v.N=M) (i j : ℤ) :
    (u.comb v i j).N=energy M (u.comb v 1 1).N i j := by
  rw [norm_comb,energy,norm_comb,hu,hv]
  ring

variable {H c : ℤ}

lemma energy_lt (hm : 0<M) (hl : M<H) (hu : H<4*M)
    (hi : 0< i) (hj : 0<j) (hc : 0<c) (he : energy M H i j=c^2*M) :
    (c≤ i ∧ energy M H (i-c) j<c^2*M) ∨ (c≤j ∧ energy M H i (j-c)<c^2*M) ∨
    (i<c ∧ j<c ∧ energy M H (c-i) (c-j)<c^2*M) := by
  unfold energy at he ⊢
  have h₁ : i*j<c^2 := by
    apply lt_of_mul_lt_mul_right _ hm.le
    nlinarith only [he,mul_nonneg hm.le (sq_nonneg (i-j)),
      mul_pos (sub_pos.mpr hl) (mul_pos hi hj)]
  have h₂ : c< i+j := by
    have ht : c^2*M<(i+j)^2*M := by
      nlinarith only [he,mul_pos (sub_pos.mpr hu) (mul_pos hi hj)]
    have := lt_of_mul_lt_mul_right ht hm.le
    nlinarith
  rcases le_or_gt c i with h|h
  · have hh : j<c := by
      by_contra! hh
      exact h₁.not_ge (by rw [sq];exact mul_le_mul h hh hc.le hi.le)
    left
    refine ⟨h,?_⟩
    nlinarith only [he,mul_pos (mul_pos hc hj) (sub_pos.mpr hl),
      mul_pos (mul_pos hm hc) (show 0<2*i-j-c by omega)]
  right
  rcases le_or_gt c j with h'|h'
  · left
    refine ⟨h',?_⟩
    nlinarith only [he,mul_pos (mul_pos hc hi) (sub_pos.mpr hl),
      mul_pos (mul_pos hm hc) (show 0<2*j-i-c by omega)]
  right
  refine ⟨h,h',?_⟩
  nlinarith only [he,mul_pos (mul_pos (hm.trans hl) hc) (sub_pos.mpr h₂)]

end FourSquareRefinement.Shortest
