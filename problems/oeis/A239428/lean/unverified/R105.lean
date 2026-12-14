import R104
namespace A239428.Scale
open OMA.S_oeis_a239428
open Triple (order)

theorem three_step (J : ℕ) (hJ : 128 ≤ J) : 3*(J+1)^4 ≤ 4*J^4 := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hJ
  ring_nf
  gcongr <;> norm_num

theorem factor_three (J : ℕ) (hJ : 128 ≤ J) : 12288*J^4*3^J ≤ 4^J := by
  induction J, hJ using Nat.le_induction with
  | base => decide +kernel
  | succ J hJ ih =>
    calc
      _ = 12288*(3*(J+1)^4)*3^J := by rw [pow_succ 3]; ring
      _ ≤ 12288*(4*J^4)*3^J := by exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 12288 (three_step J hJ))
      _ = (12288*J^4*3^J)*4 := by ring
      _ ≤ _ := by rw [pow_succ 4]; exact Nat.mul_le_mul_right 4 ih

theorem triple_jump {n : ℕ} (hm : 127 ≤ order n) (ha : a n ≤ 1) :
    ∃ i ≤ order n, 3*F n i + 2^i < F n (i+1) := by
  obtain ⟨i,hi,h⟩ := jump (by omega : 32 ≤ order n) ha (by norm_num : (0:ℝ) < 3)
    (by exact_mod_cast factor_three (order n+1) (by omega))
  refine ⟨i,hi,?_⟩
  have h' : 3*G n i < G n (i+1) := by exact_mod_cast h
  unfold G at h'
  rw [pow_succ] at h'
  omega

end A239428.Scale
