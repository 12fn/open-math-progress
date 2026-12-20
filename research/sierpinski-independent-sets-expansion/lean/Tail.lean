import Mathlib
noncomputable section
namespace Gasket
open Real

/-- Involution counts in the real numbers. -/
def invCount : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | n+2 => invCount (n+1) + (n+1 : ℝ) * invCount n

lemma inv_pos (n : ℕ) : 0 < invCount n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [invCount]
  | one => simp [invCount]
  | more n h₀ h₁ =>
    rw [invCount]
    positivity

lemma root_step (x : ℝ) (hx : 0 ≤ x) :
    (√(x+1)-1) * (1+√x) ≤ x := by
  have h : 0 < 1 + √x := by positivity
  have hsq : √(x+1) ≤ √x + 1/(1+√x) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [add_sq, sq_sqrt hx]
    field_simp
    nlinarith [sqrt_nonneg x]
  have hle := mul_le_mul_of_nonneg_right (sub_le_sub_right hsq 1) h.le
  refine hle.trans (le_of_eq ?_)
  rw [sub_mul, add_mul, div_mul_cancel₀ _ h.ne']
  nlinarith [sq_sqrt hx]

theorem inv_bounds (n : ℕ) :
    √(n+1 : ℝ) * invCount n ≤ invCount (n+1) ∧
    invCount (n+1) ≤ (1 + √(n+1 : ℝ)) * invCount n := by
  induction n with
  | zero => norm_num [invCount]
  | succ n ih =>
    have h₀ := inv_pos n
    have h₁ := inv_pos (n+1)
    let x : ℝ := n+1
    have hx : 1 ≤ x := by unfold x; simp
    have hs := root_step x (by linarith)
    have hm : 0 ≤ √(x+1) - 1 := by
      apply sub_nonneg.mpr
      apply Real.le_sqrt_of_sq_le
      linarith
    have hle : √x ≤ √(x+1) := sqrt_le_sqrt (by linarith)
    rw [show invCount (n.succ+1) = invCount (n+1) + (n+1 : ℝ) * invCount n by rw [invCount]]
    push_cast
    change √(x+1) * invCount (n+1) ≤ invCount (n+1) + x * invCount n ∧
      invCount (n+1) + x * invCount n ≤ (1 + √(x+1)) * invCount (n+1)
    constructor
    · have h := mul_le_mul_of_nonneg_left ih.2 hm
      rw [← mul_assoc] at h
      have h' := h.trans (mul_le_mul_of_nonneg_right hs h₀.le)
      linarith
    · have h := mul_le_mul_of_nonneg_left ih.1 (sqrt_nonneg x)
      change √x * (√x * invCount n) ≤ √x * invCount (n+1) at h
      rw [← mul_assoc, ← pow_two, sq_sqrt (by linarith : 0 ≤ x)] at h
      linarith [h.trans (mul_le_mul_of_nonneg_right hle h₁.le)]

lemma inv_monotone : Monotone (fun n => invCount n ^ 2 / (n.factorial : ℝ)) := by
  apply monotone_nat_of_le_succ
  intro n
  have h := pow_le_pow_left₀ (mul_nonneg (sqrt_nonneg _) (inv_pos n).le) (inv_bounds n).1 2
  rw [mul_pow, sq_sqrt (by positivity)] at h
  have hf : 0 < (n.factorial : ℝ) := by positivity
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, div_le_div_iff₀ hf (by positivity)]
  linarith [mul_le_mul_of_nonneg_right h hf.le]

theorem factorial_bound {N k : ℕ} (hk : k ≤ N) :
    (N.choose k : ℝ) * (invCount (N-k) / invCount N)^2 ≤ 1 / (k.factorial : ℝ) := by
  have h := inv_monotone (Nat.sub_le N k)
  have hf : 0 < ((N-k).factorial : ℝ) := by positivity
  have hi := inv_pos N
  have he : (N.choose k : ℝ) * k.factorial * (N-k).factorial = N.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  dsimp at h
  rw [div_le_div_iff₀ hf (by positivity), ← he] at h
  field_simp
  apply le_of_mul_le_mul_right _ hf
  linarith

end Gasket
#print axioms Gasket.inv_bounds
#print axioms Gasket.factorial_bound
