import D4
namespace A239428.Triangle
open Finset Lag Edge Scale OMA.S_oeis_a239428
open Triple (order)

theorem six (J : ℕ) (hJ : 128 ≤ J) : (262144:ℤ)*(J:ℤ)^4*6^J ≤ 8^J := by
  suffices 262144*J^4*6^J ≤ 8^J by exact_mod_cast this
  induction J, hJ using Nat.le_induction with
  | base => decide +kernel
  | succ J hJ ih =>
    have hs : 6*(J+1)^4 ≤ 8*J^4 := by
      obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hJ
      ring_nf
      gcongr <;> norm_num
    calc
      _ = 262144*(6*(J+1)^4)*6^J := by rw [pow_succ 6];ring
      _ ≤ 262144*(8*J^4)*6^J := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hs)
      _ = (262144*J^4*6^J)*8 := by ring
      _ ≤ _ := by rw [pow_succ 8]; exact Nat.mul_le_mul_right _ ih

def surge (n h : ℕ) := 6*T h n + 4*(h:ℤ)^2 < T (2*h) n

theorem iterate {n : ℕ} (ha : a n ≤ 1) {J : ℕ} (h : ∀ i < J, ¬surge n (2^i)) :
    T (2^J) n + 2*((2:ℤ)^J)^2 ≤ 4*6^J := by
  induction J with
  | zero =>
    have hs : ((ordered n).card:ℤ) ≤ 2 := by exact_mod_cast ordered_small ha
    rw [pow_zero,one,pow_zero,pow_zero]
    linarith
  | succ J ih =>
    have ht := ih (fun i hi => h i (by omega))
    have hu := h J (by omega)
    unfold surge at hu
    push_cast at hu
    rw [pow_succ' (2:ℕ) J,pow_succ (2:ℤ) J,pow_succ (6:ℤ) J]
    linarith

theorem jump {n : ℕ} (hn : 127 ≤ order n) (ha : a n ≤ 1) :
    ∃ i ≤ order n, surge n (2^i) := by
  have hp : 2^order n ≤ n := Nat.pow_log_le_self 2 (by
    rintro rfl
    simp [order] at hn)
  have hq := mass (by omega : 33 ≤ order n) hp
    (Nat.lt_pow_succ_log_self (by decide) n)
  have hs := six (order n+1) (by omega)
  push_cast at hs
  by_contra! h
  have ht := iterate ha (J := order n+1) (fun i hi => h i (by omega))
  have hu : T (2^(order n+1)) n ≤ 4*6^(order n+1) :=
    (le_add_of_nonneg_right (by positivity)).trans ht
  linarith only [hq,hs,mul_le_mul_of_nonneg_left hu
    (by positivity : (0:ℤ) ≤ 65536*((order n:ℤ)+1)^4)]

end A239428.Triangle
