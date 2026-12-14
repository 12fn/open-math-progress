import EarlyCover
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v w p q r d e D R H : ℕ} {S E W : Finset ℕ}

variable {P Y A : ℕ}

theorem pre_sqrt (hu : 18 ≤ u) (hp : 2^(12*u) ≤ P) (hy : Y^2 ≤ 12*P) :
    2^(15+5*u)*Y ≤ P := by
  have hh : (2^(15+5*u))^2*12 ≤ P := by
    rw [←pow_mul]
    apply (Nat.mul_le_mul_left _ (by decide : 12 ≤ 2^4)).trans
    rw [←pow_add]
    exact (Nat.pow_le_pow_right (by decide) (by omega)).trans hp
  by_contra! h
  have hv := Nat.pow_lt_pow_left h (by decide : (2:ℕ) ≠ 0)
  rw [mul_pow] at hv
  have he := hv.trans_le (Nat.mul_le_mul_left _ hy)
  rw [←mul_assoc,sq P] at he
  exact he.not_ge (Nat.mul_le_mul_right _ hh)

theorem pre_expense (hu : 18 ≤ u) (hp : 2^(12*u) ≤ P) (hy : Y^2 ≤ 12*P)
    (he : A ≤ 2^14*2^u*Y) :
    2*21^(56*u)*A ≤ 20^(56*u)*P := by
  have hv := Nat.pow_le_pow_left (by decide +kernel : 21^56 ≤ 2^4*20^56) u
  rw [mul_pow,←pow_mul,←pow_mul,←pow_mul] at hv
  apply (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hv) he).trans
  apply le_trans _ (Nat.mul_le_mul_left (20^(56*u)) (pre_sqrt hu hp hy))
  rw [show 15+5*u=1+4*u+14+u by omega,pow_add 2 (1+4*u+14),pow_add 2 (1+4*u),pow_add 2 1]
  exact le_of_eq (by ring)

theorem pre_count (hu : 18 ≤ u) (hh : (56*u)^2 ≤ 18496+12995*A) :
    2*(u^2/10) ≤ A := by
  have hv : 18^2 ≤ u^2 := Nat.pow_le_pow_left hu _
  rw [mul_pow] at hh
  omega

end ZeroSpacing

