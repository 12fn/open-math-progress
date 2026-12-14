import NineProduct
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v w p q r d e D R H : ℕ} {S E W : Finset ℕ}

variable {P M A z y m L : ℕ}

theorem nine_root (hp : 0 < P) (hy : y^2 ≤ 12*P)
    (hh : P^72 < (D*y)^72*M^20) : P^9 < (12*D^2)^9*M^5 := by
  have h1 : P^18 < (D*y)^18*M^5 := by
    by_contra! hu
    have hv := Nat.pow_le_pow_left hu 4
    rw [mul_pow,←pow_mul,←pow_mul,←pow_mul] at hv
    exact hh.not_ge hv
  have h2 : (D*y)^18 ≤ (12*D^2)^9*P^9 := by
    rw [show 18=2*9 by decide,pow_mul,mul_pow D,←mul_pow]
    apply Nat.pow_le_pow_left
    exact (Nat.mul_le_mul_left (D^2) hy).trans_eq (by ring)
  apply Nat.lt_of_mul_lt_mul_right (a:=P^9)
  rw [←pow_add,mul_right_comm]
  exact h1.trans_le (Nat.mul_le_mul_right _ h2)

theorem nine_scale (hp : P < 2*z)
    (hh : z^72 < (2^20*A)^72*(m^20*t^72)) (hm : m ≤ M)
    (ht : t ≤ 3*(A+1)*y) :
    P^72 < (3*2^21*(A+1)^2*y)^72*M^20 := by
  have hx := (Nat.pow_lt_pow_left hp (by decide : (72:ℕ) ≠ 0))
  rw [mul_pow] at hx
  apply hx.trans_le
  apply (Nat.mul_le_mul_left _ hh.le).trans
  rw [mul_comm (m^20),←mul_assoc ((2^20*A)^72),←mul_assoc,←mul_pow,←mul_pow]
  apply Nat.mul_le_mul _ (Nat.pow_le_pow_left hm _)
  apply Nat.pow_le_pow_left
  calc
    _ ≤ 2*(2^20*(A+1)*(3*(A+1)*y)) := Nat.mul_le_mul_left _
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.le_succ _)) ht)
    _ = _ := by ring

end ZeroSpacing

