import D105
namespace A239428.Explicit
open OMA.S_oeis_a239428 Sharp Chebyshev Finset
open Real (log)
open scoped Classical
noncomputable section
variable {n m t : ℕ}


variable {G : ℕ}

theorem theta_span {z y : ℕ} (hzy : z ≤ y) (hy : y ≤ 2^G) :
    theta y-theta z ≤ ((Nat.primeCounting y-Nat.primeCounting z:ℕ):ℝ)*(G*log 2) := by
  have hh := Nat.primesLE_mono hzy
  rw [theta_eq_sum_primesLE_log,theta_eq_sum_primesLE_log,← sum_sdiff_eq_sub hh]
  have hc : (y.primesLE \ z.primesLE).card = Nat.primeCounting y-Nat.primeCounting z := by
    rw [card_sdiff_of_subset hh,Nat.primesLE_card_eq_primeCounting,
      Nat.primesLE_card_eq_primeCounting]
  rw [← hc,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro p hp
  have h := Nat.mem_primesLE.mp (mem_sdiff.mp hp).1
  exact log_limit h.2.pos (h.1.trans hy)

theorem Band.prime_gap (h : Band n G) :
    n ≤ 25*G^2*(Nat.primeCounting (lowerCut n G)-Nat.primeCounting (upperCut n G)) := by
  obtain ⟨ha,hb,hc⟩ := h.lower_properties
  obtain ⟨_,hd,he⟩ := h.upper_properties
  have hg := h.big
  have hzy : upperCut n G ≤ lowerCut n G := by
    apply le_of_mul_le_mul_left _ (by omega : 0 < G)
    linarith only [ha,hd,Nat.zero_le n]
  have hy : lowerCut n G ≤ 2^G := by
    have hh := interval_le_add 0 (endpoint n)
    rw [zero_add,show intervalCount 0=0 by decide,zero_add] at hh
    exact hb.trans (hh.trans (by have := h.ends.2.2.2.2.1;omega))
  have h₁ := theta_low hg (dvd_trans (by decide : 30 ∣ 6480) (dvd_mul_right ..)) hy hc
  have h₂ := theta_high hg (dvd_mul_right ..) (hzy.trans hy) he
  have h₃ := theta_span hzy hy
  let d := Nat.primeCounting (lowerCut n G)-Nat.primeCounting (upperCut n G)
  have h₄ : 118/100*(lowerCut n G:ℝ)*log 2-162/100*(upperCut n G:ℝ)*log 2 ≤
      (d:ℝ)*(G*log 2) := (sub_le_sub h₁ h₂).trans h₃
  have hx : 90*(n:ℝ) < 100*G*lowerCut n G := by exact_mod_cast ha
  have hz : 8*(G:ℝ)*upperCut n G ≤ 5*n := by exact_mod_cast hd
  have hh : (n:ℝ) ≤ 25*G^2*d := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < log 2)
    linarith only [mul_le_mul_of_nonneg_left h₄ (Nat.cast_nonneg (α:=ℝ) G),
      mul_lt_mul_of_pos_right hx (by positivity : 0 < log 2),
      mul_le_mul_of_nonneg_right hz (by positivity : 0 ≤ log 2),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))]
  exact_mod_cast hh

end

end A239428.Explicit
