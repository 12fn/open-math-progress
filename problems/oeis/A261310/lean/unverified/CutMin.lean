import CutCubic
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v w p q r d e D R H : ℕ} {S E W : Finset ℕ}

def cutRank (b : ℕ) := Nat.log 2 (X b)/12-3

def smallProduct (b n : ℕ) : Prop :=
  ∃ E ⊆ events b n, CutCover b n E (B b) ∧ (∏ i ∈ E, g i) ≤ X b^112

namespace Cycle
variable (h : Cycle b n)
include h

theorem cut_cubic (hc : ¬(X n).Prime) (hs : E ⊆ events b n) (he : CutCover b n E (B b)) :
    X b^(cutRank b ^ 2) < (∏ i ∈ E, g i)^2 := by
  let u := Nat.log 2 (X b)/12
  have hl := h.log_lower hc
  have hu : 18 ≤ u := by unfold u;omega
  have hm : 15 ≤ cutRank b := by unfold cutRank;omega
  by_cases hE : E.card+1 ≤ 2^u
  · have hv := h.cut_count hc (cut_contains he) hE (by decide) (show 3 ≤ cutRank b by omega)
      (by unfold cutRank u;omega)
    have hp : 0 < cutRank b ^ 2 := by positivity
    exact (Nat.pow_le_pow_right (by unfold X;omega : 0 < X b) hv).trans_lt
      (ZeroSpacing.fast_product he (hp.trans_le hv))
  have hx : X b < 2^(12*(u+1)) :=
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (X b)).trans_le
      (Nat.pow_le_pow_right (by decide) (by unfold u;omega))
  have hr : cutRank b ≤ u := Nat.sub_le _ _
  have hv := Nat.pow_lt_pow_left hx (by positivity : cutRank b ^ 2 ≠ 0)
  rw [←pow_mul] at hv
  have ha := (Nat.mul_le_mul_left (12*(u+1)) (Nat.pow_le_pow_left hr 2)).trans (cube_le_exp hu)
  have hb := Nat.pow_le_pow_left (sum_cuts_product hs) 2
  rw [←pow_mul] at hb
  exact hv.trans_le ((Nat.pow_le_pow_right (by decide) (by omega)).trans hb)

theorem cut_power112 (hc : ¬(X n).Prime) (hs : E ⊆ events b n) (he : CutCover b n E (B b)) :
    X b^112 < ∏ i ∈ E, g i := by
  have hl := h.log_lower hc
  have hm : 15 ≤ cutRank b := by unfold cutRank;omega
  have hv : 112*2 ≤ cutRank b^2 := (by decide : 112*2 ≤ 15^2).trans (Nat.pow_le_pow_left hm _)
  have hh := (Nat.pow_le_pow_right (by unfold X;omega : 0 < X b) hv).trans_lt
    (h.cut_cubic hc hs he)
  rw [pow_mul] at hh
  exact lt_of_not_ge fun hx => hh.not_ge (Nat.pow_le_pow_left hx 2)

theorem cheap_product (ht : smallProduct b n) : (X n).Prime := by
  obtain ⟨E,hs,he,hv⟩ := ht
  exact of_not_not fun hc => (h.cut_power112 hc hs he).not_ge hv

end Cycle
end ZeroSpacing
