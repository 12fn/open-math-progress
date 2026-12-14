import J54
namespace A239428.Coarse
open OMA.S_oeis_a239428 Finset
open Triple (order)
open _root_.Nat hiding log
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r L Y H D C : ℕ}

open A239428.Basis (defect)

theorem halve (hn : 480 ≤ order n) :
    ∃ m, 53 ≤ m ∧ 2*order m ≤ order n+100 ∧ defect n ≤ defect m+cost := by
  let k := order n/160
  have hk : 3 ≤ k := by unfold k;omega
  have hu : n ≤ width k ^ 4 := by
    rw [width_eq,← pow_mul]
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le.trans
      (Nat.pow_le_pow_right (by decide) (by unfold k order at *;omega))
  have hh : 53 ≤ n := by
    by_contra! h
    have ht : order n ≤ order 53 := Nat.log_mono_right h.le
    rw [show order 53 = 5 by decide] at ht
    omega
  obtain ⟨m,hm,hm',h₁,h₂⟩ := step_down hk hh hu
  rw [width_eq,← pow_add] at h₁
  have ht : order m ≤ 50+k*80 := (Nat.log_mono_right h₁).trans
    (Nat.log_pow (by decide : 1 < 2) _).le
  refine ⟨m,hm,by unfold k at ht;omega,?_⟩
  have he := accumulate hm h₂
  rwa [Nat.add_sub_of_le hm'] at he

set_option exponentiation.threshold 600 in
theorem initial (hn : order n < 480) : defect n ≤ 2048 := by
  by_cases hh : 53 ≤ n
  · have ht : n < 2^480 := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).trans_le
      (Nat.pow_le_pow_right (by decide) hn)
    apply Explicit.defect_cap hh
    exact (Nat.mul_le_mul_left _ (show n-53 ≤ 2^480 by omega)).trans (by decide +kernel)
  simp [defect,hh]

theorem iterate (h : order n ≤ 100+379*2^j) :
    defect n ≤ 2048+cost*j := by
  induction j generalizing n with
  | zero =>
    rw [pow_zero,mul_one] at h
    exact (initial (by omega)).trans (Nat.le_add_right _ _)
  | succ j ih =>
    rcases lt_or_ge (order n) 480 with hn|hn
    · exact (initial hn).trans (Nat.le_add_right _ _)
    obtain ⟨m,_,hm,hd⟩ := halve hn
    rw [pow_succ,← mul_assoc] at h
    have he := ih (n:=m) (by omega)
    rw [Nat.mul_succ]
    omega

theorem double_log (n : ℕ) :
    defect n ≤ 2048+cost*(order (order n)+1) := by
  have ht : order n < 2^(order (order n)+1) := Nat.lt_pow_succ_log_self (by decide) _
  exact iterate (by omega)

end
end A239428.Coarse
