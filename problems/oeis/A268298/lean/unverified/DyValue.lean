import RateCases
open Finset OMA.S_oeis_a268298
namespace A268298


lemma dy_value {r p D P : ℕ} (hp : p.Prime) (hr : 2^r=4*D) (hd : 1 ≤ D)
    (hlo : 4*D < p) (he : P = 3*(p*2^r)) :
    a (p*2^r) - 1 = 1 + (mag P p : ℤ) - subtotal P 1 r +
      subtotal P 3 r - 2*mag P 3 := by
  have hr0 : 0 < r := Nat.pos_of_ne_zero (by intro h;rw [h,pow_zero] at hr;omega)
  have ho := hp.odd_of_ne_two (by omega)
  have hh := chain_prime hp (by omega) (by omega) 0 r
  simp only [pow_zero,one_mul,Nat.zero_add,pow_one] at hh
  rw [chain_value (by decide) ((by decide : Odd 3).mul ho) hr0
      (show P = 1*(3*p)*2^r by rw [he];ring),
    chain_value ho (by decide) hr0 (show P = p*3*2^r by rw [he];ring)] at hh
  have hc {w : ℕ} (hw : P < w*(w-1)) : subtotal P w r = 0 := by
    rw [subtotal_cut (Nat.zero_le r)]
    · simp [subtotal,mag_zero hw]
    rw [pow_zero,mul_one]
    exact hw.trans_le (Nat.mul_le_mul (by omega) (by omega))
  have hw : P < 3*p*(3*p-1) := by
    rw [he,hr,mul_comm p,mul_left_comm]
    have h1 := Nat.mul_lt_mul_of_pos_left (by omega : 4*D < 3*p-1) (by omega : 0<3*p)
    nlinarith
  have hc' : subtotal P p r = mag P p := by
    rw [subtotal_cut (Nat.zero_le r)]
    · simp [subtotal]
    rw [pow_zero,mul_one,he,hr]
    have h1 := Nat.mul_lt_mul_of_pos_left (by omega : 12*D < 2*(2*p-1)) (by omega : 0<p)
    nlinarith
  rw [hh]
  simp only [chainPart,hc hw,hc',mag_zero hw,show 3*p≠1 by omega,show p≠1 by omega,
    if_false,if_true,show (3:ℕ)≠1 by decide,show mag P 1=1 by simp [mag]]
  ring

