import Kernel
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
open Finset
noncomputable section
namespace Coin

lemma left_sum (B : ℕ → ℕ → ℝ) {a n : ℕ} (ha : a < n) (b : ℕ) :
    (∑ i ∈ range n, if i ≤ a then diff B i b else 0) = B a b := by
  let g := fun i : ℕ => if i = 0 then (0:ℝ) else B (min (i-1) a) b
  have e (i : ℕ) : (if i ≤ a then diff B i b else 0) = g (i+1) - g i := by
    cases i with
    | zero => simp [diff,g]
    | succ i =>
      by_cases h : i+1 ≤ a
      · simp [g,h,min_eq_left (show i ≤ a by omega),diff]
      · simp [g,h,min_eq_right (show a ≤ i+1 by omega),min_eq_right (show a ≤ i by omega)]
  simp_rw [e]
  rw [sum_range_sub]
  simp [g,show n ≠ 0 by omega,min_eq_right (show a ≤ n-1 by omega)]

-- The next column is set to zero at the right edge.
def ends (f : ℕ → ℝ) (n j : ℕ) := f j - if j+1 < n then f (j+1) else 0

lemma right_sum (f : ℕ → ℝ) {b n : ℕ} (hb : b < n) :
    (∑ j ∈ range n, if b ≤ j then ends f n j else 0) = f b := by
  let g := fun j : ℕ => if j < n then -f (max j b) else (0:ℝ)
  have e (j : ℕ) (hj : j ∈ range n) :
      (if b ≤ j then ends f n j else 0) = g (j+1) - g j := by
    have h := mem_range.mp hj
    by_cases a : b ≤ j
    · simp only [a,if_true,g,h,max_eq_left a,max_eq_left (show b ≤ j+1 by omega),ends]
      split <;> ring
    · simp [a,g,h,show j+1 < n by omega,max_eq_right (show j+1 ≤ b by omega),
        max_eq_right (show j ≤ b by omega)]
  rw [sum_congr rfl e,sum_range_sub]
  simp [g,show 0 < n by omega]

def w (B : ℕ → ℕ → ℝ) (n i j : ℕ) :=
  if i ≤ j then ends (diff B i) n j else 0
def ind (i j r : ℕ) : ℝ := if i ≤ r ∧ r ≤ j then 1 else 0

lemma positive_w {p : ℝ} (h : Valid p) (n i j : ℕ) : 0 ≤ w (K p) n i j := by
  unfold w ends
  split
  next e =>
    split
    · exact sub_nonneg.mpr (drop_decr h i j e)
    · rw [sub_zero]; exact drop_pos h i j e
  · exact le_rfl

-- Two telescoping sums reconstruct each entry.
lemma decomp (B : ℕ → ℕ → ℝ) {n r s : ℕ} (hr : r < n) (hs : s < n) :
    B (min r s) (max r s) =
      ∑ i ∈ range n, ∑ j ∈ range n, w B n i j * ind i j r * ind i j s := by
  rw [← left_sum B (show min r s < n by omega)]
  refine sum_congr rfl fun i _ => ?_
  have e (j : ℕ) : w B n i j * ind i j r * ind i j s =
      if i ≤ min r s then (if max r s ≤ j then ends (diff B i) n j else 0) else 0 := by
    unfold w ind
    split_ifs <;> first | omega | ring
  simp_rw [e]
  split
  · exact (right_sum _ (show max r s < n by omega)).symm
  · simp

-- Nonnegative quadratic form, convenient for sums of kernels.
def Good {ι : Type} [Fintype ι] (B : ι → ι → ℝ) :=
  ∀ x : ι → ℝ, 0 ≤ ∑ r, ∑ s, x r * B r s * x s

lemma good_sum {ι : Type} [Fintype ι] (n : ℕ) (B : ℕ → ι → ι → ℝ)
    (h : ∀ i, Good (B i)) : Good (fun r s => ∑ i ∈ range n, B i r s) := by
  intro x
  simp_rw [mul_sum,sum_mul]
  conv_rhs =>
    arg 2
    ext r
    rw [sum_comm]
  rw [sum_comm]
  exact sum_nonneg fun i _ => h i x

lemma rank_one {ι : Type} [Fintype ι] (v : ι → ℝ) {c : ℝ} (h : 0 ≤ c) :
    Good (fun r s => c * v r * v s) := by
  intro x
  have e : 0 ≤ c * ((∑ r, x r * v r) * ∑ r, x r * v r) :=
    mul_nonneg h (mul_self_nonneg _)
  refine le_of_le_of_eq e ?_
  rw [sum_mul]
  simp_rw [mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

def symK (p : ℝ) (n : ℕ) (r s : Fin n) := K p (min r.val s.val) (max r.val s.val)

lemma psd {p : ℝ} (h : Valid p) (n : ℕ) : Good (symK p n) := by
  have e : symK p n = fun r s : Fin n =>
      ∑ i ∈ range n, ∑ j ∈ range n, w (K p) n i j * ind i j r.val * ind i j s.val := by
    funext r s; exact decomp _ r.isLt s.isLt
  rw [e]
  apply good_sum
  intro i
  apply good_sum
  intro j
  exact rank_one (fun r : Fin n => ind i j r.val) (positive_w h n i j)
end Coin
