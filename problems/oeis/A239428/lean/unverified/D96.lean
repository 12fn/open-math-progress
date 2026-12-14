import D95
namespace A239428.Explicit
open OMA.S_oeis_a239428 Sharp Chebyshev Finset
open Real (log)
open scoped Classical
noncomputable section
variable {n m t : ℕ}


open Scale

theorem compare_pow (j : ℕ) (h : 53 ≤ j) : 8192*j^4*5^j ≤ 8^j := by
  induction j, h using Nat.le_induction with
  | base => decide +kernel
  | succ j hj ih =>
    have hs : 5*(j+1)^4 ≤ 8*j^4 := by
      obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hj
      ring_nf
      gcongr <;> norm_num
    calc
      _ = 8192*(5*(j+1)^4)*5^j := by rw [pow_succ 5];ring
      _ ≤ 8192*(8*j^4)*5^j := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hs)
      _ = (8192*j^4*5^j)*8 := by ring
      _ ≤ _ := by rw [pow_succ 8];exact Nat.mul_le_mul_right _ ih

theorem high (hm : 52 ≤ m) (hn : 2^m ≤ n) (hu : n < 2^(m+1)) :
    9*5^(m-1) < F n (m+1)*2^(m-1) := by
  have he : 4^(m+1) < 4096*(m+1)^4*F n (m+1) := by
    calc
      _ = (2^(m+1))^2 := by rw [← pow_mul,mul_comm,pow_mul];rfl
      _ < (64*(m+1)^2*(good 0 (n/2)).card)^2 :=
        Nat.pow_lt_pow_left (half_mass (by omega) hn) (by decide)
      _ = 4096*(m+1)^4*(good 0 (n/2)).card^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (top_sum hu)
  have hh : 2*5^(m+1) < F n (m+1)*2^(m+1) := by
    apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ 4096*(m+1)^4)
    calc
      _ = 8192*(m+1)^4*5^(m+1) := by ring
      _ ≤ 8^(m+1) := compare_pow _ (by omega)
      _ = 4^(m+1)*2^(m+1) := by rw [← mul_pow];rfl
      _ < 4096*(m+1)^4*F n (m+1)*2^(m+1) := Nat.mul_lt_mul_of_pos_right he (by positivity)
      _ = _ := by ring
  rw [show 5^(m+1) = 5^(m-1)*25 by
    rw [show 25 = 5^2 by rfl,← pow_add,show m-1+2=m+1 by omega],
    show 2^(m+1) = 2^(m-1)*4 by
      rw [show 4=2^2 by rfl,← pow_add,show m-1+2=m+1 by omega]] at hh
  linarith only [hh,Nat.zero_le (5^(m-1))]

theorem strong_top (hn : 8389969 < n) (hl : 2^m ≤ n) (hu : n < 2^(m+1)) :
    9*5^(m-1) < F n (m+1)*2^(m-1) := by
  rcases lt_or_ge m 27 with hm|hm
  · exact low hn hm hu
  rcases lt_or_ge m 52 with hm'|hm'
  · exact middle hm hm' hl hu
  · exact high hm' hl hu

end

end A239428.Explicit
