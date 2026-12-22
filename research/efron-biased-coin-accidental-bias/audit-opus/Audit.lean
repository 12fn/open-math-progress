import Efron
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
open Finset
namespace Coin
-- Explicit finite path law: a sign vector is Fin n → Bool, true = +1.
def sgnB (b : Bool) : ℤ := if b then 1 else -1
noncomputable def lawB (p : ℝ) : (n : ℕ) → ℤ → (Fin n → Bool) → ℝ
  | 0, _, _ => 1
  | n+1, s, w => (if w 0 then prob p s else 1 - prob p s) * lawB p n (s + sgnB (w 0)) (Fin.tail w)
def pathB {n : ℕ} (w : Fin n → Bool) : Path := fun i => if h : i < n then ((sgnB (w ⟨i,h⟩) : ℤ) : ℝ) else 0

lemma path_cons {n : ℕ} (b : Bool) (w : Fin n → Bool) :
    pathB (Fin.cons b w : Fin (n+1) → Bool) = push ((sgnB b : ℤ) : ℝ) (pathB w) := by
  funext i
  cases i with
  | zero => simp [pathB, push]
  | succ i =>
    by_cases h : i < n
    · have h' : i+1 < n+1 := by omega
      simp only [pathB, push, dif_pos h, dif_pos h']
      rfl
    · simp [pathB, push, h]

theorem avg_is_path_sum (p : ℝ) (n : ℕ) (s : ℤ) (G : Path → ℝ) :
    avg p n s G = ∑ w : Fin n → Bool, lawB p n s w * G (pathB w) := by
  induction n generalizing s G with
  | zero =>
    have (w : Fin 0 → Bool) : pathB w = fun _ => 0 := by funext i; simp [pathB]
    simp only [avg, lawB, this, one_mul]
    simp
  | succ n ih =>
    have e (H : (Fin (n+1) → Bool) → ℝ) : ∑ w, H w =
        ∑ b : Bool, ∑ w : Fin n → Bool, H (Fin.cons b w : Fin (n+1) → Bool) := by
      rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp, Fintype.sum_prod_type]
      rfl
    rw [e]
    simp only [Fintype.sum_bool, lawB, Fin.cons_zero, Fin.tail_cons, path_cons]
    rw [avg, ih, ih, mul_sum, mul_sum]
    simp [sgnB, mul_assoc, sub_eq_add_neg]

-- the step-by-step product is the product over trials with the running imbalance
theorem law_total (p : ℝ) (n : ℕ) (s : ℤ) : ∑ w : Fin n → Bool, lawB p n s w = 1 := by
  have := avg_is_path_sum p n s (fun _ => 1)
  rw [avg_const] at this
  simpa using this.symm

-- concrete values: n = 3
example (p : ℝ) : cov p 3 0 1 = -(2*p-1) := by
  norm_num [cov, avg, push, prob]; ring
example (p : ℝ) : cov p 3 0 2 = -(2*p-1)*(1-p) := by
  norm_num [cov, avg, push, prob]; ring
example (p : ℝ) : cov p 3 1 2 = -(2*p-1)*(1-p) := by
  norm_num [cov, avg, push, prob]; ring
example (p : ℝ) : cov p 4 2 3 = 1 - 2*p + 2*p*(1-p)*(2*p-1) := by
  norm_num [cov, avg, push, prob]; ring
#check @maximum_eigenvalue
#check @bound
#print axioms avg_is_path_sum
#print axioms maximum_eigenvalue
#print axioms bound
end Coin
