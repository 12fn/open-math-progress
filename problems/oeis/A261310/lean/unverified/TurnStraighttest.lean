import TurnOuter
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v q r d e : ℕ}

theorem divided_height {a b F G : ℕ} (ha : 0<a) (hf : a<F)
    (he : a*G=F*b) : 1<F/a.gcd F ∧ F/a.gcd F ∣ G := by
  have hg := Nat.gcd_pos_of_pos_left F ha
  have hh := Nat.coprime_div_gcd_div_gcd hg
  have hd := Nat.gcd_dvd_right a F
  have hp := Nat.mul_div_cancel' hd
  have hv := Nat.le_of_dvd ha (Nat.gcd_dvd_left a F)
  constructor
  · by_contra! hl
    have := Nat.mul_le_mul_left (a.gcd F) hl
    omega
  apply hh.symm.dvd_of_dvd_mul_left
  apply (Nat.mul_dvd_mul_iff_left hg).mp
  rw [hp,←mul_assoc,Nat.mul_div_cancel' (Nat.gcd_dvd_left a F),he]
  exact dvd_mul_right _ _

variable {k f : ℕ}
namespace Nearest
variable (w : Nearest b n i j k)
include w

theorem straight_height (h : Cycle b n) (he : j-i+e=g j) (hf : k-j+e=g k)
    (hd : detGap i j = 5*postNum i) :
    let q := heightAfter i/postFactor i
    1 < q ∧ q ∣ heightBefore k ∧ gapTime b n k ≤ q := by
  obtain ⟨ha,hb⟩ := w.straight_post h he hf hd
  have heq : denom i * heightBefore k=heightAfter i*(denom k-10) := by
    unfold heightBefore heightAfter
    rw [add_mul,mul_assoc 10,←hb,Nat.mul_sub]
    have hu := Nat.sub_add_cancel ha.le
    linarith only [congrArg (denom i * ·) hu]
  have hp : 0<postNum i := by
    obtain ⟨hl,hi,hj,hk⟩ := w.indices
    have hv := h.mid (i+1) (by omega) (by omega)
    rw [h.post_eq hl (by omega)] at hv
    by_contra! hh
    rw [show postNum i=0 by omega,zero_mul] at hv
    contradiction
  have hh := divided_height (denom_strict i) (by unfold heightAfter;omega) heq
  rw [height_factor] at hh
  exact ⟨hh.1,hh.2,h.height_wait w.last hh.1 hh.2⟩

theorem equal_shortfall (h : Cycle b n) (he : j-i+e=g j) (hf : k-j+e=g k) :
    g i*g k < jumpLevel i ∨
      detGap i j=5*postNum i ∧ detGap i k=heightAfter i ∧
      10 < denom k ∧ heightAfter i/postFactor i ∣ heightBefore k ∧
      gapTime b n k ≤ heightAfter i/postFactor i := by
  by_cases hd : detGap i j=5*postNum i
  · have hh := w.straight_height h he hf hd
    exact .inr ⟨hd,w.straight h he hf hd,(w.straight_post h he hf hd).1,hh.2⟩
  exact .inl (w.outer_cap h he hf (dvd_refl _) (Nat.ModEq.refl _) hd)

end Nearest
end ZeroSpacing

