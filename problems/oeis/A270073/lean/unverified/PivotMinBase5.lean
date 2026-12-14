import RiverPeakBound5
namespace FourSquareRefinement.PivotMin
open Sector Spin
variable {f g : Spin} {v : Point} {a b c D : ℤ}

def mid (f g : Spin) := f.b*g.a-f.c*g.d

lemma disc (h : f.Produces g v) : mid f g^2-pivot f*pivot g=v.x*v.y := by
  rw [← h.2.1,← h.2.2.1]
  have hh := h.1
  unfold omegaPair at hh
  unfold pivot mid X Y
  linear_combination (f.c*g.d-f.b*g.a)*hh

lemma sub (h : f.Produces g v) (k : ℤ) :
    pivot (f.addMul g k (-1))=pivot f*k^2-2*mid f g*k+pivot g := by
  have hh := h.1
  unfold omegaPair at hh
  simp only [pivot,addMul,mid]
  linear_combination -k*hh

lemma shift (h : f.Produces g v) (k : ℤ) :
    f.Produces (f.addMul g (-k) 1) v ∧ mid f (f.addMul g (-k) 1)=mid f g-pivot f*k := by
  obtain ⟨ho,hx,hy,hz,hw,ht⟩ := h
  simp only [Produces,omegaPair,X,Y,Z,W,T,addMul,mid,pivot] at *
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_⟩
  · linear_combination ho
  · linear_combination hx
  · linear_combination hy
  · linear_combination hz
  · linear_combination hw
  · linear_combination ht
  ring

lemma center_signed (ha : a≠0) (b : ℤ) : ∃ k : ℤ, 2*|b-a*k|≤|a| := by
  obtain ⟨k,h₁,h₂⟩ := center |a| b (abs_pos.mpr ha)
  rcases lt_or_gt_of_ne ha with h|h
  · rw [abs_of_neg h] at h₁ h₂
    exact ⟨-k,by rw [abs_of_neg h,mul_neg,abs_eq_max_neg];rw [neg_mul] at h₁ h₂;omega⟩
  rw [abs_of_pos h] at h₁ h₂
  exact ⟨k,by rw [abs_of_pos h,abs_eq_max_neg];omega⟩

end FourSquareRefinement.PivotMin
