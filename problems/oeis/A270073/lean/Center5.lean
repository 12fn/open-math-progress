import OrientIff5
namespace FourSquareRefinement.SplitConic
open ModLift
variable {p : ℕ} [Fact p.Prime] {x y z w t : ℤ} {r s a h : ZMod p}

lemma small_center (hl : 8<p) (hx : x^2<2*p) (he : (x:ZMod p)=r) :
    r.valMinAbs=x := by
  have hd : (p:ℤ) ∣ r.valMinAbs-x := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,he]
    simp
  have hm := ZMod.natAbs_valMinAbs_le r
  have hq : (2*x)^2<(p:ℤ)^2 := by nlinarith
  have h₁ : -(p:ℤ)<2*x := by nlinarith
  have h₂ : 2*x<(p:ℤ) := by nlinarith
  exact sub_eq_zero.mp (identify hd (by omega) (by omega))

lemma square_center (hl : 8<p) (hx : x^2<p) (he : (x:ZMod p)^2=r^2) :
    r.valMinAbs^2=x^2 := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with ha|ha
  · rw [small_center hl (by omega : x^2<2*p) ha]
  have hh : ((-x:ℤ):ZMod p)=r := by simp [ha]
  rw [small_center hl (by rw [neg_sq];omega) hh,neg_sq]

lemma center_nonzero (hl : 8<p) (h₃ : p%4=3)
    (d : Data p r s x y z w t) (hh : short p x y z w t)
    (ha : a^2=2*r*s) : (x:ZMod p)≠0 := by
  obtain ⟨h,hy,_⟩ := (root_iff h₃ d.circle ha _ _ _).mp d.root
  intro hx
  rw [hx,mul_zero] at hy
  have hi := hh.1
  have h₁ := small_center hl (by nlinarith [sq_nonneg y,sq_nonneg z,sq_nonneg w]) hx
  have h₂ := small_center hl (by nlinarith [sq_nonneg x,sq_nonneg z,sq_nonneg w]) hy
  have hp := d.front
  simp at h₁ h₂
  nlinarith

end FourSquareRefinement.SplitConic
