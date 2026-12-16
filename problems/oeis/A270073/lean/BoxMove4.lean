import QResult4
namespace FourSquareRefinement.Boxes
open Finset QuarticEdge
variable {p q K R D N : ℕ} {v : ZMod p} {x y a b u w : ℤ}

def covers (v : ZMod p) (D : ℕ) := ∀ r : ZMod p, ∃ x y : ℤ,
    |x|≤D ∧ |y|≤D ∧ (x:ZMod p)-v*y=r

lemma rounded {P i j : ℤ} (hp : 0<P) (hx : x^2≤(D:ℤ)^2) (ha : a^2≤(D:ℤ)^2)
    (hi : -P≤2*i ∧ 2*i≤P) (hj : -P≤2*j ∧ 2*j≤P) (he : P*u=i*x+j*a) :
    |u|≤D := by
  have hb : 2*|i|≤P := by rw [← abs_of_pos (show (0:ℤ)<2 by decide),← abs_mul]; exact abs_le.mpr hi
  have hc : 2*|j|≤P := by rw [← abs_of_pos (show (0:ℤ)<2 by decide),← abs_mul]; exact abs_le.mpr hj
  have hu : |x|≤D := by nlinarith [sq_abs x,abs_nonneg x,Int.natCast_nonneg D]
  have hv : |a|≤D := by nlinarith [sq_abs a,abs_nonneg a,Int.natCast_nonneg D]
  have h := abs_add_le (i*x) (j*a)
  rw [← he,abs_mul,abs_of_pos hp,abs_mul,abs_mul] at h
  apply le_of_mul_le_mul_left _ hp
  linarith only [h,mul_le_mul hb hu (abs_nonneg _) hp.le,mul_le_mul hc hv (abs_nonneg _) hp.le]

lemma move (hp : 0<p) (hd : x*b-y*a=(p:ℤ)) (hx : (x:ZMod p)=v*y) (ha : (a:ZMod p)=v*b)
    (hl : len x y≤(D:ℤ)^2) (hb : len a b≤(D:ℤ)^2) : covers v D := by
  intro r
  have : NeZero p := ⟨hp.ne'⟩
  have h : 0<(p:ℤ) := by omega
  obtain ⟨i,hi,hi'⟩ := center _ (b*r.val) h
  obtain ⟨j,hj,hj'⟩ := center _ (-y*r.val) h
  unfold len at hl hb
  refine ⟨r.val-i*x-j*a,-i*y-j*b,?_,?_,?_⟩
  · apply rounded (D:=D) (x:=x) (a:=a) h (by nlinarith) (by nlinarith) ⟨hi,hi'⟩ ⟨hj,hj'⟩
    linear_combination -(r.val:ℤ)*hd
  · apply rounded (D:=D) (x:=y) (a:=b) h (by nlinarith) (by nlinarith) ⟨hi,hi'⟩ ⟨hj,hj'⟩
    ring
  push_cast
  rw [hx,ha,ZMod.natCast_zmod_val];ring


end FourSquareRefinement.Boxes
