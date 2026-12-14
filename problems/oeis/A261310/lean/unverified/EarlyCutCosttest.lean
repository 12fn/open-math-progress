import EarlyExpo
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v w p q r d e D R H : ℕ} {S E W : Finset ℕ}

def prefixRank (b : ℕ) := (Nat.log 2 (X b)/12)^2/10

namespace Cycle
variable (h : Cycle b n)
include h

theorem prefix_heavy (cut : EarlyCut b n j) (hu : 18 ≤ u) (hl : 12*u ≤ Nat.log 2 (X b))
    (he : CutCover b j E (B b)) (hk : E.card+1 ≤ 2^u) :
    2*(u^2/10) ≤ (fast b j 12).card := by
  have hy : B b^2 ≤ 12*X b := by
    have := h.pos
    rw [sq]
    apply (Nat.sqrt_le _).trans
    unfold X;omega
  have hp := (Nat.pow_le_pow_right (by decide : 0 < 2) hl).trans
    (Nat.pow_log_le_self _ (by unfold X;omega))
  have hd := (h.prefix_cut_cost cut.at_event he).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hk))
  exact pre_count hu (h.early_square cut (pre_expense hu hp hy hd) (by omega))

theorem prefix_product (cut : EarlyCut b n j) (hl : 222 ≤ Nat.log 2 (X b))
    (hs : E ⊆ events b j) (he : CutCover b j E (B b)) :
    X b ^ prefixRank b < ∏ i ∈ E, g i := by
  let u := Nat.log 2 (X b)/12
  have hu : 18 ≤ u := by unfold u;omega
  change X b ^ (u^2/10) < _
  have hm : 32 ≤ u^2/10 := by have := Nat.pow_le_pow_left hu 2;omega
  by_cases hk : E.card+1 ≤ 2^u
  · have hv := h.prefix_heavy cut hu (by unfold u;omega) he hk
    have hx := (Nat.pow_le_pow_right (by unfold X;omega : 0 < X b) hv).trans_lt
      (ZeroSpacing.fast_product he (by omega))
    rw [mul_comm 2,pow_mul] at hx
    exact lt_of_not_ge fun ha => hx.not_ge (Nat.pow_le_pow_left ha _)
  have hx : X b < 2^(12*(u+1)) :=
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (X b)).trans_le
      (Nat.pow_le_pow_right (by decide) (by unfold u;omega))
  have hv := Nat.pow_lt_pow_left hx (by omega : u^2/10 ≠ 0)
  rw [←pow_mul] at hv
  have ha := (Nat.mul_le_mul_left (12*(u+1)) (Nat.div_le_self (u^2) 10)).trans (cube_le_exp hu)
  exact hv.trans_le ((Nat.pow_le_pow_right (by decide) (by omega)).trans (sum_cuts_product hs))

end Cycle
end ZeroSpacing

