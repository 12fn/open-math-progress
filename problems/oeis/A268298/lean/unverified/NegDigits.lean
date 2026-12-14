import NegParity
open Finset OMA.S_oeis_a268298
namespace A268298


lemma two_next {p i c : ℕ} (hi : 2 ≤ i) (hc : p+1=2^i*c) :
    twoDelta p i 2 ≡ twoBase i 2 + 6*c [ZMOD 4] := by
  have h1 := choose_neg_four (n:=p*2^2) hi (c:=c) (by rw [pow_add];linear_combination (4:ℕ)*hc)
  have hd : 2^(2+i) ∣ 3*p*2^2 + 3*2^2 := by
    refine ⟨3*c,?_⟩
    rw [pow_add]
    linear_combination (12:ℕ)*hc
  have h2 := choose_neg_drop (by decide : 0 < 3*2^2)
    (Even.pow_of_ne_zero (by decide : Even 2) (by omega : i≠0))
    (by decide : 0 < 2) (pow_lt_pow_right₀ (by decide : 1< (2:ℕ)) (by omega : i < i+1)) hd
  unfold twoDelta twoBase
  convert! (h1.mul_left 3).sub h2 using 1
  ring_nf

lemma two_early {p u i j : ℕ} (hc : 2^u ∣ p+1) (hi : 0 < i) (hj : 3 ≤ j) (hu : i+j=u+2) :
    twoDelta p i j ≡ twoBase i j [ZMOD (2:ℤ)^j] := by
  have hd : 2^(j+(i+1)) ∣ p*2^j+2^j := by
    rw [← Nat.succ_mul,pow_add,mul_comm (p+1)]
    exact mul_dvd_mul_left _ ((pow_dvd_pow _ (by omega : i+1 ≤ u)).trans hc)
  have hd' : 2^(j+i) ∣ 3*p*2^j+3*2^j := by
    rw [mul_assoc,← mul_add]
    exact dvd_mul_of_dvd_right ((pow_dvd_pow _ (by omega : j+i ≤ j+(i+1))).trans hd) _
  have hev := Even.pow_of_ne_zero (by decide : Even 2) hi.ne'
  have hb : 3*2^i<2^(i+1+1) := by rw [pow_succ,pow_succ];have := pow_pos (by decide : 0 < 2) i;omega
  exact ((choose_neg_drop (by positivity : 0 < 2^j) (hev.mul_left _) (by omega : 0 < j) hb hd).mul_left 3).sub
    (choose_neg_drop (by positivity : 0 < 3*2^j) hev (by omega)
      (pow_lt_pow_right₀ (by decide : 1 < (2:ℕ)) (by omega : i < i+1)) hd')

