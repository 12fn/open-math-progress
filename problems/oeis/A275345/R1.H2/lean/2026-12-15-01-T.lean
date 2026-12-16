import Mathlib

namespace Granvik
open Polynomial
noncomputable section

def num : ℕ → (ℚ → ℚ) → ℚ → ℚ[X]
  | 0, f, a => C (f a)
  | d+1, f, a => C (f a) * (1-X)^(d+1) + X * num d (fwdDiff 1 f) a

lemma num_zero (d : ℕ) (f : ℚ → ℚ) (a : ℚ) : (num d f a).eval 0 = f a := by
  cases d <;> simp [num]

lemma num_degree (d : ℕ) (f : ℚ → ℚ) (a : ℚ) : (num d f a).natDegree ≤ d := by
  induction d generalizing f with
  | zero => simp [num]
  | succ d ih =>
    rw [num]
    refine natDegree_add_le_of_degree_le ?_ ?_
    · refine (natDegree_mul_le).trans ?_
      rw [natDegree_C, zero_add, natDegree_pow]
      have h : (1 - X : ℚ[X]).natDegree ≤ 1 :=
        natDegree_sub_le _ _ |>.trans (by simp)
      simpa using Nat.mul_le_mul_left (d+1) h
    · refine natDegree_mul_le.trans ?_
      rw [natDegree_X, add_comm]
      exact Nat.add_le_add_right (ih _) 1

lemma num_shift (d : ℕ) (f : ℚ → ℚ) (a : ℚ) (hf : (fwdDiff 1)^[d+1] f = 0) :
    num d f a = C (f a) * (1-X)^(d+1) + X * num d f (a+1) := by
  induction d generalizing f with
  | zero =>
    have h : f (a+1) - f a = 0 := congrFun hf a
    simp only [num, sub_eq_zero.mp h]
    ring
  | succ d ih =>
    rw [Function.iterate_succ_apply] at hf
    simp only [num]
    rw [ih _ hf]
    simp only [show fwdDiff 1 f a = f (a+1) - f a from rfl, map_sub]
    ring

lemma diff_hasSum {f : ℚ → ℚ} {a : ℚ} {u w z : ℝ}
    (hs : HasSum (fun j : ℕ => w * (f (a + j) : ℝ) * u^j) z) :
    HasSum (fun j : ℕ => (w*u) * ((fwdDiff 1 f (a + j) : ℚ) : ℝ) * u^j)
        (z - w * (f a : ℝ) - u * z) := by
  have h := ((hasSum_nat_add_iff' 1).mpr hs).sub (hs.mul_left u)
  simp only [Finset.sum_range_one, Nat.cast_zero, add_zero, pow_zero, mul_one] at h
  refine h.congr_fun fun j => ?_
  simp only [fwdDiff, Nat.cast_add, Nat.cast_one, ← add_assoc, Rat.cast_sub, pow_succ]
  ring

lemma num_eval (d : ℕ) (f : ℚ → ℚ) (a : ℚ) {u w z : ℝ}
    (hf : (fwdDiff 1)^[d+1] f = 0)
    (hs : HasSum (fun j : ℕ => w * (f (a + j) : ℝ) * u^j) z) :
    w * aeval u (num d f a) = (1-u)^(d+1) * z := by
  induction d generalizing f w z with
  | zero =>
    have ht := diff_hasSum hs
    change fwdDiff 1 f = 0 at hf
    rw [hf] at ht
    simp only [Pi.zero_apply, Rat.cast_zero, mul_zero, zero_mul] at ht
    have h := ht.unique hasSum_zero
    simp [num]
    linarith
  | succ d ih =>
    rw [Function.iterate_succ_apply] at hf
    have h := ih _ hf (diff_hasSum hs)
    simp only [num, map_add, map_mul, map_pow, map_sub, map_one, aeval_X, aeval_C]
    change w * ((f a : ℝ) * (1-u)^(d+1) + u * _) = _
    linear_combination h

lemma num_injective {d : ℕ} {f g : ℚ → ℚ} {a : ℚ}
    (hf : (fwdDiff 1)^[d+1] f = 0) (hg : (fwdDiff 1)^[d+1] g = 0)
    (h : num d f a = num d g a) (j : ℕ) : f (a+j) = g (a+j) := by
  induction j generalizing a with
  | zero => simpa [num_zero] using congrArg (eval 0) h
  | succ j ih =>
    have h0 : f a = g a := by simpa [num_zero] using congrArg (eval 0) h
    rw [num_shift d f a hf, num_shift d g a hg, h0] at h
    rw [Nat.cast_succ, add_comm (j : ℚ), ← add_assoc]
    exact ih (mul_left_cancel₀ X_ne_zero (add_left_cancel h))

lemma num_pow_shift (d : ℕ) (f : ℚ → ℚ) (hf : (fwdDiff 1)^[d+1] f = 0) (k : ℕ)
    (hk : ∀ i : ℕ, i < k → f (-i) = 0) :
    num d f (1-k) = X^k * num d f 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, show (1 : ℚ) - (k + 1) = -k by ring, num_shift d f _ hf,
      hk k (by omega), map_zero, zero_mul, zero_add, show -(k : ℚ) + 1 = 1-k by ring,
      ih (fun i hi => hk i (by omega)), pow_succ', mul_assoc]

end
end Granvik
