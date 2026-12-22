import Example
open Matrix Module
namespace Inward
-- the covariance used by `cap` is the honest one on small trials
example (r : Rule) : C r 2 0 1 = -(1 - 2 * r.q 1) := by
  have h0 : r.q 0 = 1/2 := by have := r.sym 0; simp at this; linarith
  have h1 := r.sym 1
  simp [entry, avg, push, h0, h1]; ring
example (r : Rule) (n : ℕ) (i : Fin n) : C r n i i = 1 := by
  rw [entry]; exact diag r n i i.isLt 0
-- `cap` is sharp: deterministic coin at imbalance 1
noncomputable def det : Rule where
  q s := if s = 0 then 1/2 else if 0 < s then 0 else 1
  lo s := by split_ifs <;> norm_num
  hi s := by split_ifs <;> norm_num
  sym s := by split_ifs <;> first | omega | norm_num
  inward s h := by simp [h, h.ne']
example : (![1,-1] : Fin 2 → ℝ) ⬝ᵥ (C det 2 *ᵥ ![1,-1]) = 4 := by
  rw [← quadratic]; simp [avg, push, det, Fin.sum_univ_two]; norm_num
end Inward
