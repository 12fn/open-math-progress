import OuterDrop
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v w p q r d e D R H : ℕ} {S E W : Finset ℕ}

variable {A z : ℕ}

def logSide (b : ℕ) := (Nat.log 2 (X b)).sqrt+1

theorem side_eq (hl : 222 ≤ Nat.log 2 (X b)) (he : logSide b=A) :
    15 ≤ A ∧ X b ≤ 2^(A^2) ∧ 2^((A-1)^2) ≤ X b := by
  subst A
  have h1 := Nat.sqrt_le_sqrt hl
  have h2 := Nat.lt_succ_sqrt (Nat.log 2 (X b))
  rw [show Nat.sqrt 222=14 by decide +kernel] at h1
  unfold logSide
  refine ⟨by omega,?_,?_⟩
  · rw [sq]
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (X b)).le.trans
      (Nat.pow_le_pow_right (by decide) h2)
  rw [Nat.add_sub_cancel,sq]
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sqrt_le _)).trans
    (Nat.pow_log_le_self _ (by unfold X;omega))

theorem side_two (ha : 15 ≤ A) : 2*A^2 ≤ 2^A := by
  induction A,ha using Nat.le_induction with
  | base => decide
  | succ A ha ih =>
    rw [pow_succ 2]
    nlinarith

theorem side_sqrt (ha : 15 ≤ A) : (A^2+2+A^2).sqrt ≤ 2*A := by
  have hv := Nat.sqrt_le_sqrt (show A^2+2+A^2 ≤ (2*A)^2 by nlinarith)
  rwa [sq (2*A),Nat.sqrt_eq] at hv

theorem side_amount (ha : 15 ≤ A) (hd : 1 ≤ D) (z : ℕ) :
    20+11*D+(z+(2*A^2)^3*(D+D*(2^A)^2)) ≤ 2^(5*A+2)*(D+z) := by
  have h0 : 1 ≤ 2^A := Nat.one_le_pow _ _ (by decide)
  have h1 := Nat.pow_le_pow_left (side_two ha) 3
  have h2 : D ≤ D*(2^A)^2 :=
    Nat.le_mul_of_pos_right _ (by positivity)
  have h3 := Nat.mul_le_mul h1 (show D+D*(2^A)^2 ≤ 2*(D*(2^A)^2) by omega)
  have h4 : 32 ≤ (2^A)^5 := (by decide : 32 ≤ 2^5).trans
    (Nat.pow_le_pow_left (Nat.le_self_pow (by omega) 2) _)
  have h5 := Nat.mul_le_mul_right (D+z) h4
  rw [pow_add,mul_comm 5 A,pow_mul]
  linarith only [hd,h3,h5,show 0 ≤ (2^A)^5*z from Nat.zero_le _]

end ZeroSpacing
