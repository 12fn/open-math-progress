import TruncScale
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v w q r d e : ℕ}

theorem cap_card (b n w : ℕ) : (aboveSize b n w).card*w ≤ cappedMass b n w := by
  have he : ∑ i ∈ aboveSize b n w, min (g i) w = (aboveSize b n w).card*w := by
    calc
      _ = ∑ _i ∈ aboveSize b n w, w := sum_congr rfl fun i hi =>
        min_eq_right (mem_filter.mp hi).2.le
      _ = _ := by rw [sum_const,smul_eq_mul]
  rw [←he]
  exact sum_le_sum_of_subset (filter_subset _ _)

variable {N m : ℕ}
namespace Cycle
variable (h : Cycle b n)
include h

theorem cap_info (hc : ¬(X n).Prime) (hw : B b ≤ w) (hm : cappedMass b n w < m*w) :
    (aboveSize b n w).card < m ∧ expense (aboveSize b n w) b n ≤ (12*m+12)*w := by
  have hu := h.root112 hc
  have ht := h.soft_time hc hw
  have hk := capped_below b n w 0
  simp only [pow_zero,one_mul,mul_one] at hk
  unfold T at ht
  unfold expense
  refine ⟨Nat.lt_of_mul_lt_mul_right ((cap_card b n w).trans_lt hm),?_⟩
  linarith only [hu,hw,hm,ht,hk]

theorem cap_quadratic (hc : ¬(X n).Prime) (hw : B b ≤ w) (hu : 3 ≤ u)
    (hp : 2^(5*u+1)*((12*u^2+12)*w) ≤ X b) :
    u^2*w ≤ cappedMass b n w := by
  by_contra! hh
  obtain ⟨he,hv⟩ := h.cap_info hc hw hh
  have hs : (aboveSize b n w).card.sqrt < u := by
    by_contra! hs
    exact he.not_ge (Nat.le_sqrt'.mp hs)
  have hd := h.precise_drop (aboveSize b n w)
  exact hd.not_ge ((Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) hv).trans hp)

theorem cap_sharp (hc : ¬(X n).Prime) (hw : B b ≤ w)
    (hN : 1200 ≤ N) (hm : 3875*(m-1) ≤ N^2)
    (hp : 2*21^N*((12*m+12)*w) ≤ 20^N*X b) : m*w ≤ cappedMass b n w := by
  by_contra! hh
  obtain ⟨he,hv⟩ := h.cap_info hc hw hh
  have := h.weighted_sharp ((Nat.mul_le_mul_left _ hv).trans hp) hN
  omega

theorem cap_number (hc : ¬(X n).Prime) (hs : 1 ≤ s)
    (hN : 1200 ≤ N) (hm : 3875*(m-1) ≤ N^2)
    (hp : 12*(2*21^N*((12*m+12)*s))^2 ≤ (20^N)^2*X N₂) :
    m*(s*B b) ≤ cappedMass b n (s*B b) := by
  by_contra! hh
  obtain ⟨he,hv⟩ := h.cap_info hc (Nat.le_mul_of_pos_left _ hs) hh
  rw [←mul_assoc] at hv
  have := h.sharp_number hc hv hN hp
  omega

theorem cap480 (hc : ¬(X n).Prime) : 480*B b ≤ cappedMass b n (B b) := by
  simpa only [one_mul] using h.cap_number (s:=1) (m:=480) (N:=1363) hc
    (by decide) (by decide) (by decide) (by decide +kernel)

theorem cap406 (hc : ¬(X n).Prime) : 406*(256*B b) ≤ cappedMass b n (256*B b) :=
  h.cap_number (N:=1253) hc (by decide) (by decide) (by decide) (by decide +kernel)

theorem cap380 (hc : ¬(X n).Prime) : 380*(2048*B b) ≤ cappedMass b n (2048*B b) :=
  h.cap_number (N:=1212) hc (by decide) (by decide) (by decide) (by decide +kernel)

end Cycle
end ZeroSpacing

