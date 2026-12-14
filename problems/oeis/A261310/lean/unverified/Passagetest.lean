import FirstAbove
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v w q r d e : ℕ}

def hQuot (i : ℕ) := H i / g i
def hSlack (i j : ℕ) := H j - (H i+g i)
def xInc (i j : ℕ) := X j-X i

theorem inc_eq (i j : ℕ) : xInc i j = 10*(j-i) := by unfold xInc X;omega

theorem hQuot_eq (i : ℕ) : H i = hQuot i * g i :=
  (Nat.div_mul_cancel (Nat.dvd_sub (size_X i) (Nat.gcd_dvd_left _ _))).symm

theorem inc_pos (hij : i < j) : 0 < xInc i j := by rw [inc_eq];omega

namespace Cycle
variable (h : Cycle b n)
include h

theorem hQuot_pos (hi : b < i) (hn : i ≤ n) : 0 < hQuot i := by
  have he := hQuot_eq i
  have hh := (h.size hi hn).1
  by_contra! hv
  rw [Nat.eq_zero_of_le_zero hv,zero_mul,H] at he
  omega

theorem hQuot_denom (hi : b < i) (hn : i < n) :
    hQuot i + (postNum i+1) = denom i := by
  apply Nat.eq_of_mul_eq_mul_right (g_positive i)
  rw [add_mul,←hQuot_eq,←h.pre_eq hi hn,←denom_eq,H]
  exact Nat.sub_add_cancel (h.size hi hn.le).1.le

theorem slack_eq (hi : b < i) (hij : i < j) (hn : j ≤ n) :
    hSlack i j+1 = 11*(j-i) + drift (i+1) j := by
  have h1 := h.advance hi (hij.trans_le hn)
  have h2 := (h.size hi (hij.trans_le hn).le).1
  have h3 := (h.size (hi.trans hij) hn).1
  have hu := h.shift_candidate (by omega : b < i+1) hij hn
  unfold C at hu
  unfold hSlack H X at *
  omega

theorem gap_slack (hi : b < i) (hij : i < j) (hn : j ≤ n) :
    xInc i j ≤ hSlack i j := by
  have := h.slack_eq hi hij hn
  rw [inc_eq]
  omega

theorem hQuot_step (hi : b < i) (hij : i < j) (hn : j ≤ n) :
    (hQuot i+1)*g i+hSlack i j=hQuot j*g j := by
  have hh := h.gap_slack hi hij hn
  have := inc_pos hij
  rw [Nat.succ_mul,←hQuot_eq,←hQuot_eq]
  unfold hSlack at *
  omega

theorem det_hQuot (hi : b < i) (hij : i < j) (hn : j < n) :
    detGap i j + (hQuot i+1)*denom j = denom i*hQuot j := by
  have hp := (h.gap_equations hi.le hij hn).1
  have h₁ := h.hQuot_denom hi (hij.trans hn)
  have h₂ := h.hQuot_denom (hi.trans hij) hn
  unfold detGap at hp ⊢
  have ht := Nat.sub_add_cancel (Nat.le_of_lt (Nat.sub_pos_iff_lt.mp hp))
  linarith only [ht,congrArg (· * denom j) h₁,congrArg (denom i * ·) h₂]


theorem det_slack (hi : b < i) (hij : i < j) (hn : j < n) :
    detGap i j * g i + hQuot j * xInc i j = denom j * hSlack i j ∧
    detGap i j * g j + (hQuot i+1) * xInc i j = denom i * hSlack i j := by
  have hx : denom i*g i + xInc i j = denom j*g j := by
    rw [←denom_eq,←denom_eq];unfold xInc X;omega
  have hr := h.det_hQuot hi hij hn
  have hs := h.hQuot_step hi hij hn.le
  constructor
  · linarith only [congrArg (· * g i) hr,congrArg (hQuot j * ·) hx,congrArg (denom j * ·) hs]
  · linarith only [congrArg (· * g j) hr,congrArg ((hQuot i+1) * ·) hx,congrArg (denom i * ·) hs]

end Cycle
end ZeroSpacing

