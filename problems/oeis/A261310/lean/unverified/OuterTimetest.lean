import OuterGrowth
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v w p q r d e D R H : ℕ} {S E W : Finset ℕ}


theorem outer_number (hw : 0 < w) :
    (uncovered b n S).card ≤ outerMass b n S w := by
  have h := sum_le_sum (s:=uncovered b n S) (fun i _ => show 1 ≤ min (g i) w from le_min (g_positive i) hw)
  rw [sum_const,smul_eq_mul,mul_one] at h
  exact h

namespace Cycle
variable (h : Cycle b n)
include h

theorem duration_one : 1 ≤ T b n := by
  have := h.lt
  have hs := reset h.pos h.start
  have hn := h.stop
  unfold T
  by_contra! hv
  rw [show n=b+1 by omega,hs] at hn
  unfold X at hn;omega

set_option maxHeartbeats 600000 in
theorem outer_first (hc : ¬(X n).Prime) (hs : S.card ≤ 3)
    (hl : outerMass b n S w < (logSide b)^2*w) :
    X b < 2^(15*logSide b+8)*(T b n + outerMass b n S w) := by
  let A := logSide b
  obtain ⟨ha,hb,_⟩ := side_eq (A:=A) (h.log_lower hc) rfl
  have hk : T b n ≤ 2^(A^2) := (show T b n ≤ X b by have := h.budget_drift;omega).trans hb
  have hv : T b n ≤ (2^A)^A := by rw [←pow_mul,←sq];exact hk
  have hu := h.outer_drop hl le_rfl h.duration_one (by omega : 1 ≤ A) hv
    (by exact Nat.one_le_pow _ _ (by omega) : 1 ≤ A^2) hk (s:=2) hs
  have hr := side_sqrt ha
  have hd := side_amount ha h.duration_one (outerMass b n S w)
  change X b < 2^(15*A+8)*_
  apply hu.trans_le
  have he : 15*A+8 = 5*(2*A+1)+1+(5*A+2) := by omega
  rw [he,pow_add 2 (5*(2*A+1)+1) (5*A+2), mul_assoc]
  have hx : 5*(max (A^2+2+A^2).sqrt 2+1)+1 ≤ 5*(2*A+1)+1 := by clear * - ha hr;omega
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) hx) hd

theorem outer_wait (hc : ¬(X n).Prime) (hs : S.card ≤ 3) (hw : B b ≤ w)
    (hr : ∀ p ∈ S, p ≤ r) :
    T b n ≤ B b + outerMass b n S w + ((2^152+1)*((uncovered b n S).card+1))*r := by
  let U := uncovered b n S
  have h1 : ∑ i ∈ events b n ∩ U, gapTime b n i ≤ outerMass b n S w := by
    apply le_trans _ (sum_le_sum_of_subset (f:=fun i => min (g i) w)
      (show events b n ∩ U ⊆ uncovered b n S from inter_subset_right))
    apply sum_le_sum
    intro i hi
    have he := (mem_inter.mp hi).1
    exact le_min (h.gap_control he).1 ((h.wait_root he).trans hw)
  have h2 : ∑ i ∈ events b n \ U, gapTime b n i ≤ ((2^152+1)*(U.card+1))*r := by
    apply le_trans (b:=∑ _i ∈ events b n \ U, r)
    · apply sum_le_sum
      intro i hi
      obtain ⟨he,hu⟩ := mem_sdiff.mp hi
      exact (h.wait_minFac he).trans (hr _ (covered_uses he hu _
        (Nat.minFac_prime (mem_events.mp he).2.ne') (Nat.minFac_dvd _)))
    rw [sum_const,smul_eq_mul]
    apply Nat.mul_le_mul_right
    apply (card_le_card sdiff_subset).trans
    rw [card_events h.lt]
    exact (h.missed_count hs).le
  have hh := waits_full h.lt
  rw [←sum_inter_add_sum_sdiff _ U] at hh
  have hv := h.previous_value h.lt le_rfl
  rw [h.stop] at hv
  have := h.final_post hc
  unfold T
  unfold U at *
  omega
end Cycle
end ZeroSpacing



