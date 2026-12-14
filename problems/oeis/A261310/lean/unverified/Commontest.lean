import Height
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

theorem numerator_div {i j p : ℕ} (hi : p ∣ denom i) (hj : p ∣ denom j) :
    p ∣ detGap i j :=
  Nat.dvd_sub (dvd_mul_of_dvd_right hj _) (dvd_mul_of_dvd_left hi _)

theorem time_div {i j p : ℕ} (hij : i ≤ j) (hi : p ∣ denom i) (hj : p ∣ denom j) :
    p ∣ j-i := by
  have hp := hi.trans (show denom i ∣ X i from ⟨_,denom_eq _⟩)
  have hq := hj.trans (show denom j ∣ X j from ⟨_,denom_eq _⟩)
  exact x_time_mod hij ((denom_clean i).of_dvd_left hi)
    ((Nat.modEq_zero_iff_dvd.mpr hp).trans (Nat.modEq_zero_iff_dvd.mpr hq).symm)

namespace Cycle
variable {b n j : ℕ} (h : Cycle b n)
include h

theorem det_time (hj : j ∈ events b n) :
    let i := prevJump b n j
    (detGap i j).gcd (gapTime b n j) = (denom i).gcd (denom j) := by
  dsimp only
  obtain ⟨_,h1,h2⟩ := h.neighbor_equations hj
  apply Nat.dvd_antisymm
  · have ha := Nat.gcd_dvd_left (detGap (prevJump b n j) j) (gapTime b n j)
    have hb := Nat.gcd_dvd_right (detGap (prevJump b n j) j) (gapTime b n j)
    apply Nat.dvd_gcd
    · exact (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left ha _)).mpr
        (h1 ▸ dvd_mul_of_dvd_right hb _)
    · exact (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left ha _)).mpr
        (h2 ▸ dvd_mul_of_dvd_right hb _)
  · have ha := Nat.gcd_dvd_left (denom (prevJump b n j)) (denom j)
    have hb := Nat.gcd_dvd_right (denom (prevJump b n j)) (denom j)
    exact Nat.dvd_gcd (numerator_div ha hb)
      (time_div (previousAt_bound (events b n) (mem_events.mp hj).1.1).2.le ha hb)

theorem det_ten (hj : j ∈ events b n) :
    let i := prevJump b n j
    (detGap i j).gcd 10 = (gapTime b n j-1).gcd 10 := by
  dsimp only
  let i := prevJump b n j
  have hv := (h.neighbor_equations hj).2.1
  change heightAfter i * _ = denom i + detGap i j*g j at hv
  have he : detGap i j*g j = denom i*(gapTime b n j-1)+10*(postNum i*gapTime b n j) := by
    have hh := Nat.sub_add_cancel (gapPos hj)
    unfold heightAfter at hv
    linarith only [hv,congrArg (denom i * ·) hh]
  have hg : (g j).Coprime 10 := (x_coprime j).of_dvd_left (Nat.gcd_dvd_right _ _)
  change (detGap i j).gcd 10 = _
  rw [←hg.gcd_mul_right_cancel,he,Nat.gcd_add_mul_left_left,
    (denom_clean i).gcd_mul_left_cancel]

end Cycle
end ZeroSpacing

