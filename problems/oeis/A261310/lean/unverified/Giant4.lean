import Feedback4
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Cycle

set_option maxHeartbeats 1500000 in
theorem jumps467 {b n : ℕ} (h : Cycle b n) (hc : ¬(X n).Prime) : 467 ≤ K b n := by
  by_contra! hu
  have hk : K b n ≤ 466 := by omega
  have h0 : 0 ≤ (giant b n).card := Nat.zero_le _

  have h414 : 414 ≤ (giant b n).card := by
    have := h.feedback hc hk h0 (by decide : 288+864*466 ≤ 24*16788+853*0)
      (by decide : 1200 ≤ 1341) (by decide +kernel)
    omega
  have h441 : 441 ≤ (giant b n).card := by
    have := h.feedback hc hk h414 (by decide : 288+864*466 ≤ 24*2074+853*414)
      (by decide : 1200 ≤ 1384) (by decide +kernel)
    omega
  have h449 : 449 ≤ (giant b n).card := by
    have := h.feedback hc hk h441 (by decide : 288+864*466 ≤ 24*1115+853*441)
      (by decide : 1200 ≤ 1397) (by decide +kernel)
    omega
  have h453 : 453 ≤ (giant b n).card := by
    have := h.feedback hc hk h449 (by decide : 288+864*466 ≤ 24*830+853*449)
      (by decide : 1200 ≤ 1403) (by decide +kernel)
    omega
  have h456 : 456 ≤ (giant b n).card := by
    have := h.feedback hc hk h453 (by decide : 288+864*466 ≤ 24*688+853*453)
      (by decide : 1200 ≤ 1407) (by decide +kernel)
    omega
  have h458 : 458 ≤ (giant b n).card := by
    have := h.feedback hc hk h456 (by decide : 288+864*466 ≤ 24*581+853*456)
      (by decide : 1200 ≤ 1410) (by decide +kernel)
    omega
  have h459 : 459 ≤ (giant b n).card := by
    have := h.feedback hc hk h458 (by decide : 288+864*466 ≤ 24*510+853*458)
      (by decide : 1200 ≤ 1413) (by decide +kernel)
    omega
  have h460 : 460 ≤ (giant b n).card := by
    have := h.feedback hc hk h459 (by decide : 288+864*466 ≤ 24*475+853*459)
      (by decide : 1200 ≤ 1414) (by decide +kernel)
    omega
  have h461 : 461 ≤ (giant b n).card := by
    have := h.feedback hc hk h460 (by decide : 288+864*466 ≤ 24*439+853*460)
      (by decide : 1200 ≤ 1416) (by decide +kernel)
    omega
  have h463 : 463 ≤ (giant b n).card := by
    have := h.feedback hc hk h461 (by decide : 288+864*466 ≤ 24*404+853*461)
      (by decide : 1200 ≤ 1418) (by decide +kernel)
    omega
  have h465 : 465 ≤ (giant b n).card := by
    have := h.feedback hc hk h463 (by decide : 288+864*466 ≤ 24*333+853*463)
      (by decide : 1200 ≤ 1422) (by decide +kernel)
    omega
  have h469 : 469 ≤ (giant b n).card := by
    have := h.feedback hc hk h465 (by decide : 288+864*466 ≤ 24*262+853*465)
      (by decide : 1200 ≤ 1427) (by decide +kernel)
    omega
  have := giant_count b n h.lt
  omega

end ZeroSpacing.Cycle
