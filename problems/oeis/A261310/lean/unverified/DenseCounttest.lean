import DenseMax
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n D R H m : ℕ}
theorem dense_far (hk : (m+1)*(D+1) ≤ 2^(114+9*m)) (h₂ : R ≤ 2^(118+5*m)) :
    let d := 11*R + 2^47*(D+1)
    d ≤ (trioRoot m)^10 ∧ 2^42*((m+1)*d)*trioRoot m ≤ 2^(222+10*m) := by
  intro d
  have h1 : (m+1)*(11*R) ≤ 2^(161+9*m) := by
    have ha : m+1 ≤ 2^m := Nat.lt_two_pow_self
    apply (Nat.mul_le_mul ha (Nat.mul_le_mul (by decide : 11 ≤ 2^4) h₂)).trans
    rw [←pow_add,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h2 : (m+1)*(2^47*(D+1)) ≤ 2^(161+9*m) := by
    rw [mul_left_comm]
    apply (Nat.mul_le_mul_left _ hk).trans
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hd : (m+1)*d ≤ 2^(162+9*m) := by
    unfold d
    rw [mul_add,show 162+9*m=161+9*m+1 by omega,pow_succ 2 (161+9*m)];omega
  constructor
  · apply (le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos m)) hd).trans
    unfold trioRoot
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hd)).trans
  unfold trioRoot
  rw [←pow_add,←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)


namespace Cycle
variable (h : Cycle b n)
include h

theorem three_many (hc : ¬(X n).Prime) (hs : (bases b n).card ≤ 3)
    (hm : tenth b=m) :
    2^(114+9*m) < (m+1)*(K b n+1) := by
  obtain ⟨_,h₂⟩ := tenth_root _ _ (h.log_lower hc) hm
  by_contra! hk
  obtain ⟨hr,hu⟩ := dense_far hk h₂
  have ht := h.speed_support hc (h.three_max hc hs)
  have hd : T b n ≤ 11*B b+2^47*(K b n+1) := by rw [mul_add];omega
  have hv := h.three_drift hs (by omega) (by omega) hd hr
  exact hv.not_ge (hu.trans (tenth_pow b m (h.log_lower hc) hm).1)

theorem three_long (hc : ¬(X n).Prime) (hs : (bases b n).card ≤ 3) :
    2^(114+8*tenth b) ≤ K b n := by
  have hh := h.three_many hc hs rfl
  by_contra! hn
  have hu : (tenth b+1)*(K b n+1) ≤ 2^(114+9*tenth b) := by
    apply (Nat.mul_le_mul (show tenth b+1 ≤ 2^tenth b from Nat.lt_two_pow_self)
      (show K b n+1 ≤ 2^(114+8*tenth b) by omega)).trans
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact hh.not_ge hu

end Cycle
end ZeroSpacing

