import DyRateLow
open Finset OMA.S_oeis_a268298
namespace A268298


lemma dy_short_upper {p r P : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hr : 0 < r)
    (he : P=3*(p*2^r)) (hl : P<2*(3*p)*(2*(3*p)-1)) :
    a (p*2^r)-1 ≤ 1+(mag P p:ℤ)-subtotal P 1 r + subtotal P 3 r := by
  have ho := hp.odd_of_ne_two (by omega)
  have hh := chain_prime hp (by omega) (by omega) 0 r
  simp only [pow_zero,one_mul,Nat.zero_add,pow_one] at hh
  rw [chain_value (by decide) ((by decide : Odd 3).mul ho) hr
      (show P = 1*(3*p)*2^r by rw [he];ring),
    chain_value ho (by decide) hr (show P = p*3*2^r by rw [he];ring)] at hh
  have hc : subtotal P (3*p) r = mag P (3*p) := by
    rw [subtotal_cut (Nat.zero_le r)]
    · simp [subtotal]
    simpa using hl
  have h0 := subtotal_base (P:=P) (v:=p) (r:=r)
  simp only [chainPart,hc,show 3*p≠1 by omega,show p≠1 by omega,
    if_false,if_true,show (3:ℕ)≠1 by decide,show mag P 1=1 by simp [mag]] at hh
  omega

lemma dy_short_three {P D p j : ℕ} (hd : 64 ≤ D) (hj : D=2^j)
    (he : p+1=5*D) (hP : P=3*(p*(16*D))) :
    subtotal P 3 (j+4) ≤ 2*mag P (6*D) + mag P (12*D) := by
  have h1 : 3*2^(j+1)=6*D := by rw [pow_succ,← hj];ring
  have h2 : 3*2^(j+2)=12*D := by rw [pow_add,← hj];ring
  have hm : P=6*D*(8*p) := by rw [hP];ring
  have ht := subtotal_le (P:=P) (r:=j+1) (by decide : 0<3)
    (by rw [h1,hm];exact dvd_mul_right _ _) (by rw [h1,hm];nlinarith)
  rw [h1] at ht
  rw [subtotal_cut (by omega : j+2≤j+4)]
  · rw [subtotal,sum_range_succ,h2]
    exact Nat.add_le_add_right ht _
  rw [h2,hP]
  have hh := Nat.mul_le_mul_left D (show 10*D ≤ 2*(12*D)-1 by omega)
  nlinarith

