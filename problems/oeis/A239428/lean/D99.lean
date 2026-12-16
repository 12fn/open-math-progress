import D98
namespace A239428.Explicit
open OMA.S_oeis_a239428 Sharp Chebyshev Finset
open Real (log)
open scoped Classical
noncomputable section
variable {n m t : ℕ}


open Scale

theorem bonus_size (hm : 200 ≤ m) : (bonus m+2)*2^(m+1) ≤ 3^(m+1) := by
  have hh : bonus m+2 ≤ 2^(m/2) := by
    have ht : 1 ≤ 2^(m/2-13) := Nat.one_le_two_pow
    have he : 2^(m/2) = 2^(m/2-13)*8192 := by
      rw [show 8192=2^13 by rfl,← pow_add,Nat.sub_add_cancel (by omega)]
    unfold bonus
    omega
  apply (Nat.mul_le_mul_right _ hh).trans
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  calc
    _ = 2^(m/2*2)*4^(m+1) := by
      rw [mul_pow,← pow_mul,← pow_mul (2:ℕ) (m+1),mul_comm (m+1),pow_mul (2:ℕ) 2];rfl
    _ ≤ 2^(m+1)*4^(m+1) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
    _ = 8^(m+1) := by rw [← mul_pow];rfl
    _ ≤ 9^(m+1) := Nat.pow_le_pow_left (by decide) _
    _ = _ := by rw [← pow_mul,mul_comm,pow_mul];rfl

theorem bonus_high (hm : 200 ≤ m) (hn : 2^m ≤ n) (hu : n < 2^(m+1)) :
    (bonus m+2)*9^(m+1) < F n (m+1)*4^(m+1) := by
  have he : 4^(m+1) < 4096*(m+1)^4*F n (m+1) := by
    calc
      _ = (2^(m+1))^2 := by rw [← pow_mul,mul_comm,pow_mul];rfl
      _ < (64*(m+1)^2*(good 0 (n/2)).card)^2 :=
        Nat.pow_lt_pow_left (half_mass (by omega) hn) (by decide)
      _ = 4096*(m+1)^4*(good 0 (n/2)).card^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (top_sum hu)
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ 4096*(m+1)^4*2^(m+1))
  calc
    _ = 4096*(m+1)^4*((bonus m+2)*2^(m+1)*9^(m+1)) := by ring
    _ ≤ 4096*(m+1)^4*(3^(m+1)*9^(m+1)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (bonus_size hm))
    _ = 4096*(m+1)^4*27^(m+1) := by rw [← mul_pow];rfl
    _ ≤ 32^(m+1) := bonus_compare _ (by omega)
    _ = 4^(m+1)*(2^(m+1)*4^(m+1)) := by rw [← mul_pow,← mul_pow];rfl
    _ < 4096*(m+1)^4*F n (m+1)*(2^(m+1)*4^(m+1)) :=
      Nat.mul_lt_mul_of_pos_right he (by positivity)
    _ = _ := by ring

end

end A239428.Explicit
