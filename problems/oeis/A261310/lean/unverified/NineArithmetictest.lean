import PaidExpense
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v w p q r d e D R H : ℕ} {S E W : Finset ℕ}

variable {m : ℕ}

def halfGrowth (b : ℕ) := (Nat.log 2 (X b)-221)/2

theorem half_powers (hl : 222 ≤ Nat.log 2 (X b)) (hm : halfGrowth b=m) :
    2^(221+2*m) ≤ X b ∧ X b < 2^(223+2*m) := by
  unfold halfGrowth at hm
  exact ⟨le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega :
    221+2*m ≤ Nat.log 2 (X b))) (Nat.pow_log_le_self _ (by unfold X;omega)),
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (X b)).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))⟩

theorem half_root (hl : 222 ≤ Nat.log 2 (X b)) (hm : halfGrowth b=m) :
    B b ≤ 2^(114+m) := by
  have hh := (half_powers hl hm).2
  by_contra! he
  have hB : B b * B b ≤ 11*X b+10 := Nat.sqrt_le _
  have := (Nat.mul_lt_mul_of_lt_of_lt he he).trans_le hB
  rw [←sq,←pow_mul,show (114+m)*2=223+2*m+5 by omega,pow_add _ _ 5] at this
  omega

theorem nine_duration (hb : B b ≤ 2^(114+m)) : 9*trioTime b ≤ 2^(158+m) := by
  have h0 := Nat.one_le_pow m 2 (by decide)
  unfold trioTime
  rw [pow_add] at hb ⊢
  omega

theorem scale_nine (m : ℕ) :
    31+3*(1+3*((158+m)+2))^2+3*(158+m)*2^(12+m/2) ≤ 2^(22+m) := by
  let u := 2^(m/2)
  have hu : 1 ≤ u := Nat.one_le_pow (m/2) 2 (by decide)
  have h1 : m/2 < u := Nat.lt_two_pow_self
  have h2 : 1+3*((158+m)+2) ≤ 490*u := by omega
  have h3 : 158+m ≤ 162*u := by omega
  have h4 := Nat.pow_le_pow_left h2 2
  have h5 : u^2 ≤ 2^m := by
    unfold u
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h6 := Nat.mul_le_mul_right u h3
  rw [pow_add 2 12,pow_add 2 22]
  change 31+3*(1+3*(158+m+2))^2+3*(158+m)*(2^12*u) ≤ 2^22*2^m
  linarith only [h4,h5,h6,Nat.one_le_pow m 2 (by decide)]

theorem paid_base (he : E.card ≤ 8) (m : ℕ) :
    2^(5*(max (2*E.card+4+3*14).sqrt 2+1)+1)*
      ((31+3*(1+3*((158+m)+2))^2+3*(158+m)*2^(12+m/2))*2^(158+m)) ≤ 2^(221+2*m) := by
  have hh := Nat.sqrt_le_sqrt (show 2*E.card+4+3*14 ≤ 62 by omega)
  rw [show Nat.sqrt 62=7 by decide +kernel] at hh
  apply le_trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 5*(max (2*E.card+4+3*14).sqrt 2+1)+1 ≤ 41 by omega))
    (Nat.mul_le_mul_right _ (scale_nine m)))
  rw [←pow_add,←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end ZeroSpacing

