import Model
open Finset
noncomputable section
namespace Moran
set_option linter.unusedSectionVars false
variable {V : Type} [Fintype V] [DecidableEq V]

abbrev Mat (V : Type) := V → V → ℝ
def X (x : State V) (i j : V) := bit x i * (1 - bit x j)
def F (w : V → ℝ) (x : State V) := ∑ i, w i * bit x i
def H (h : Mat V) (x : State V) := ∑ i, ∑ j, h i j * X x i j
def out (q : Mat V) (i : V) := ∑ j, q i j
def inc (q h : Mat V) (i j : V) := ∑ k, q k i * h k j
def E (q h a : Mat V) (i j : V) :=
  a i j + inc q h i j + inc q h j i - (out q i + out q j) * h i j

lemma dF (w : V → ℝ) (x : State V) (v u : V) :
    F w (move x v u) - F w x = w v * (bit x u - bit x v) := by
  simp only [F, ← sum_sub_distrib]
  rw [sum_eq_single v]
  · simp [bit, move, mul_sub]
  · intro i _ hi
    simp [bit, move, hi]
  · simp

lemma dH (h : Mat V) (diag : ∀ i, h i i = 0) (x : State V) (v u : V) :
    H h (move x v u) - H h x =
      (∑ j, h v j * (X x u j - X x v j)) +
      (∑ i, h i v * (X x i u - X x i v)) := by
  have e (i j : V) : h i j * X (move x v u) i j - h i j * X x i j =
      (if v = i then h v j * (X x u j - X x v j) else 0) +
      (if v = j then h i v * (X x i u - X x i v) else 0) := by
    by_cases a : v = i <;> by_cases b : v = j
    · subst i; subst j; simp [diag]
    · subst i; simp [X, move, bit, b, Ne.symm b, mul_sub]
    · subst j; simp [X, move, bit, a, Ne.symm a, mul_sub]
    · simp [X, move, bit, a, b, Ne.symm a, Ne.symm b]
  simp only [H, ← sum_sub_distrib, e]
  simp only [sum_add_distrib, Fintype.sum_ite_eq]
  congr 1
  rw [sum_comm]
  simp

lemma stationary (q : Mat V) (w : V → ℝ)
    (bal : ∀ i j, w i * q i j = w j * q j i) (x : State V) :
    drift (fun _ => q) (F w) x = 0 := by
  simp only [drift, dF, mul_sub, sum_sub_distrib]
  apply sub_eq_zero.mpr
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  linear_combination bit x i * bal j i

lemma transport (q h Y : Mat V) :
    (∑ v, ∑ u, q v u * ∑ j, h v j * (Y u j - Y v j)) =
    ∑ i, ∑ j, (inc q h i j - out q i * h i j) * Y i j := by
  simp only [inc, out, sum_mul, mul_sum, mul_sub, sub_mul, sum_sub_distrib]
  congr 1
  · rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => (mul_assoc _ _ _).symm
  · refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => (mul_assoc _ _ _).symm

lemma pair_eq (q h a : Mat V) (diag : ∀ i, h i i = 0)
    (sym : ∀ i j, h i j = h j i) (x : State V) :
    H a x + drift (fun _ => q) (H h) x = H (E q h a) x := by
  simp only [drift, dH h diag, mul_add, sum_add_distrib]
  have t := transport q h (fun i j => X x j i)
  conv_lhs =>
    rhs
    rhs
    arg 2; ext v; arg 2; ext u; rhs; arg 2; ext i; lhs; rw [sym i v]
  rw [transport, t]
  conv_lhs => rhs; rhs; rw [sum_comm]
  simp only [H, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [sym j i]
  unfold E
  ring

lemma strict_pair (a : Mat V) (z : ℝ) (x : State V) (mx : mixed x)
    (ha : ∀ i j, i ≠ j → 0 < z * a i j) : 0 < z * H a x := by
  obtain ⟨i,j,hi,hj⟩ := mx
  simp only [H, mul_sum, ← mul_assoc]
  have nn (u v : V) : 0 ≤ z * a u v * X x u v := by
    by_cases e : u = v
    · subst v; cases h : x u <;> simp [X,bit,h]
    · apply mul_nonneg (ha u v e).le
      cases h : x u <;> cases k : x v <;> simp [X,bit,h,k]
  refine sum_pos' (fun u _ => sum_nonneg fun v _ => nn u v)
    ⟨i, mem_univ _, sum_pos' (fun v _ => nn i v) ⟨j,mem_univ _,?_⟩⟩
  have ne : i ≠ j := by rintro rfl; simp [hi] at hj
  simpa [X,bit,hi,hj] using ha i j ne

lemma seeds (w : V → ℝ) (h : Mat V) (diag : ∀ i, h i i = 0) (s : ℝ) :
    (∑ v, (F w (seed v) + s * H h (seed v))) =
      (∑ i, w i) + s * ∑ i, ∑ j, h i j := by
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  have e : F w (seed v) = w v := by simp [F, bit, seed]
  rw [e]
  congr 2
  unfold H
  rw [sum_eq_single v]
  · refine sum_congr rfl fun i _ => ?_
    by_cases he : i = v
    · subst i; simp [diag]
    · simp [X,bit,seed,he]
  · intro i _ hi; simp [X,bit,seed,hi]
  · simp
end Moran
