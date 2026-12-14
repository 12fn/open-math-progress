import Tilt
namespace A262954.Typical
open Finset Sift Local
open RootMoment (Grid points points_pos entry entry_nn variance var_nn overall overall_nn all_weight var_max)
open Moment (rect tuples tuples_mem)
open Shield (weight weight_zero weight_nonneg weight_total weighted_major)
open scoped Classical
noncomputable section
variable {n H i j K p q k m r a b X Y Z M N P Q U L B d s : ℕ} {S T : Finset ℕ}
variable {x y z u v w t c W : ℝ}

theorem sub_pow (x y : ℝ) (k : ℕ) :
    |x^(k+1)-y^(k+1)| ≤ (k+1:ℝ)*|x-y| *(max |x| |y|)^k := by
  let z := max |x| |y|
  have hx : |x| ≤ z := le_max_left _ _
  have hy : |y| ≤ z := le_max_right _ _
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show x^(k+1+1)-y^(k+1+1) = (x-y)*x^(k+1) + y*(x^(k+1)-y^(k+1)) by ring]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul,abs_pow]
    apply (add_le_add
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) hx _) (abs_nonneg _))
      (mul_le_mul hy ih (abs_nonneg _) ((abs_nonneg _).trans hy))).trans
    unfold z; push_cast; exact le_of_eq (by ring)

theorem drop (x y : ℝ) (k : ℕ) (h : |x-y| ≤ 4/(p:ℝ)) :
    x^(2*k+1)*(x-y) - y^(2*k+1)*(x-y) ≤
      (2*k+1:ℝ)*16*entry p*(x^(2*k)+y^(2*k)) := by
  have h₀ : |x-y|^2 ≤ 16*entry p := by
    apply (pow_le_pow_left₀ (abs_nonneg _) h 2).trans_eq
    rw [entry,div_pow,div_pow]; ring
  have ha : (max |x| |y|)^(2*k) ≤ x^(2*k)+y^(2*k) := by
    have hx := (even_two_mul k).pow_nonneg x
    have hy := (even_two_mul k).pow_nonneg y
    rcases le_total |x| |y| with h|h
    · rw [max_eq_right h,(even_two_mul k).pow_abs];linarith
    · rw [max_eq_left h,(even_two_mul k).pow_abs];linarith
  rw [← sub_mul]
  apply (le_abs_self _).trans
  rw [abs_mul]
  apply (mul_le_mul_of_nonneg_right (sub_pow x y (2*k)) (abs_nonneg _)).trans
  push_cast
  calc
    _ = (2*k+1:ℝ)*|x-y|^2*(max |x| |y|)^(2*k) := by ring
    _ ≤ (2*k+1:ℝ)*(16*entry p)*(x^(2*k)+y^(2*k)) := by
      have := entry_nn p
      have hnn := (abs_nonneg x).trans (le_max_left |x| |y|)
      exact mul_le_mul (mul_le_mul_of_nonneg_left h₀ (by positivity)) ha (by positivity) (by positivity)
    _ = _ := by ring

def moment (U k : ℕ) (S : Finset ℕ) :=
  ∑ n ∈ range (points U), weight (points U) U.factorial n * drift S n ^ (2*k)

theorem erase_step (hg : Grid Q U (2*(k+1))) (hp : p ∈ S)
    (hs : S ⊆ primesTo Q) :
    (∑ n ∈ range (points U), weight (points U) U.factorial n *
      (drift S n^(2*k+1)*tilt p n)) ≤
      (2*k+1:ℝ)*16*entry p*(moment U k S + moment U k (S.erase p)) := by
  have hz := linear_zero hg (by omega : 2*k+1+1 ≤ 2*(k+1)) (hs hp)
    ((erase_subset p S).trans hs) (notMem_erase p S)
  rw [← sub_zero (∑ n ∈ _, _),← hz,moment,moment,← sum_add_distrib,mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun n _ => ?_
  have he : tilt p n = drift S n - drift (S.erase p) n := by
    unfold drift
    rw [← add_sum_erase S _ hp,add_sub_cancel_right]
  rw [← mul_sub,← mul_add,he,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (drop _ _ _ (by rw [← he];exact tilt_le (hs hp) _))
    (weight_nonneg ..)
end
end A262954.Typical
