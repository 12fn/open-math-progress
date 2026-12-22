import Inward
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

namespace Inward
noncomputable section
open Matrix Finset Module
variable (r : Rule)

-- Path recursion adapted from Walk.lean on the constant-coin page.
abbrev Path := ℕ → ℝ
def push (u : ℝ) (x : Path) : Path
  | 0 => u
  | i+1 => x i

def avg : ℕ → ℤ → (Path → ℝ) → ℝ
  | 0, _, F => F (fun _ => 0)
  | n+1, s, F =>
    r.q s * avg n (s+1) (fun x => F (push 1 x)) +
    (1-r.q s) * avg n (s-1) (fun x => F (push (-1) x))

lemma avg_const (c : ℝ) (n : ℕ) (s : ℤ) : avg r n s (fun _ => c) = c := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [avg, ih]; ring

lemma avg_neg (n : ℕ) (s : ℤ) (F : Path → ℝ) :
    avg r n s (fun x => -F x) = -avg r n s F := by
  induction n generalizing s F with
  | zero => rfl
  | succ n ih => rw [avg, avg, ih, ih]; ring

lemma avg_sum {m : ℕ} (n : ℕ) (s : ℤ) (F : Fin m → Path → ℝ) :
    avg r n s (fun x => ∑ j, F j x) = ∑ j, avg r n s (F j) := by
  induction n generalizing s F with
  | zero => rfl
  | succ n ih =>
    simp only [avg, ih (s+1) (fun j x => F j (push 1 x)),
      ih (s-1) (fun j x => F j (push (-1) x)), mul_sum, sum_add_distrib]

def bias (s : ℤ) := 1 - 2*r.q s

lemma good_bias : Good (bias r) := by
  constructor
  · intro s; rw [bias,bias,r.sym]; ring
  · intro s h; unfold bias; linarith [r.inward s h]

lemma mean (n i : ℕ) (hi : i < n) (s : ℤ) :
    avg r n s (fun x => x i) = -iter r i (bias r) s := by
  induction n generalizing i s with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp only [avg, push, avg_const, iter, bias]; ring
    | succ i =>
      simp only [avg, push, ih i (by omega), iter, P]
      ring

lemma diag (n i : ℕ) (hi : i < n) (s : ℤ) :
    avg r n s (fun x => x i * x i) = 1 := by
  induction n generalizing i s with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp only [avg, push, avg_const]; ring
    | succ i => simp only [avg, push, ih i (by omega)]; ring

lemma cross (n i t : ℕ) (hi : i+t+1 < n) (s : ℤ) :
    avg r n s (fun x => x i * x (i+t+1)) = -iter r i (A r (iter r t (bias r))) s := by
  induction n generalizing i s with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      simp only [zero_add, avg, push, one_mul, neg_one_mul, avg_neg, mean r n t (by omega),
        iter, A]
      ring
    | succ i =>
      rw [show i+1+t+1 = (i+t+1)+1 by omega]
      simp only [avg, push, ih i (by omega), iter, P]
      ring

def total (n : ℕ) (s : ℤ) (x : Path) : ℝ := s + ∑ j : Fin n, x j

lemma up_total (n : ℕ) (s : ℤ) (x : Path) :
    total (n+1) s (push 1 x) = total n (s+1) x := by
  simp only [total,Fin.sum_univ_succ,Fin.val_zero,Fin.val_succ,push,Int.cast_add,Int.cast_one]
  ring

lemma dn_total (n : ℕ) (s : ℤ) (x : Path) :
    total (n+1) s (push (-1) x) = total n (s-1) x := by
  simp only [total,Fin.sum_univ_succ,Fin.val_zero,Fin.val_succ,push,Int.cast_sub,Int.cast_one]
  ring

lemma terminal (n : ℕ) (s : ℤ) :
    avg r n s (total n s) = iter r n (fun k => (k:ℝ)) s := by
  induction n generalizing s with
  | zero => simp [avg, total,iter]
  | succ n ih => simp only [avg, up_total, dn_total, ih, iter, P]

lemma step_terminal (n i : ℕ) (h : i < n) (s : ℤ) :
    avg r n s (fun x => x i * total n s x) =
      iter r i (A r (iter r (n-i-1) (fun k => (k:ℝ)))) s := by
  induction n generalizing i s with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      simp only [avg,push,up_total,dn_total,one_mul,neg_one_mul,avg_neg,terminal,
        Nat.sub_zero,Nat.add_sub_cancel,iter,A]
      ring
    | succ i =>
      simp only [avg,push,up_total,dn_total,ih i (by omega),Nat.succ_sub_succ_eq_sub,iter,P]

def C (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => avg r n 0 (fun x => x i * x j) -
    avg r n 0 (fun x => x i) * avg r n 0 (fun x => x j)

variable {n : ℕ}
lemma entry (i j : Fin n) : C r n i j = avg r n 0 (fun x => x i * x j) := by
  simp only [C,of_apply,mean r n i i.isLt,(good_iter r (good_bias r) i).zero,
    neg_zero,zero_mul,sub_zero]

lemma symm (i j : Fin n) : C r n i j = C r n j i := by
  rw [entry,entry]; congr 1; funext; ring

lemma off (i j : Fin n) (h : i ≠ j) : C r n i j ≤ 0 := by
  have l (a b : Fin n) (hlt : a < b) : C r n a b ≤ 0 := by
    have H : a.val + (b.val-a.val-1)+1 = b.val := by omega
    have e := cross r n a.val (b.val-a.val-1) (by omega) 0
    rw [H] at e
    rw [entry,e]
    exact neg_nonpos.mpr (sign_test r (good_iter r (good_bias r) _) _)
  rcases lt_or_gt_of_ne h with a|a
  · exact l _ _ a
  · rw [symm]; exact l _ _ a

lemma row_sum (i : Fin n) : 0 ≤ ∑ j, C r n i j := by
  have h : Good (fun k : ℤ => (k:ℝ)) := by
    constructor
    · simp
    · intro k hk; dsimp; exact_mod_cast hk.le
  have e := step_terminal r n i i.isLt 0
  simp only [total,Int.cast_zero,zero_add,mul_sum,
    avg_sum r n 0 (fun j : Fin n => fun x => x i * x j)] at e
  simp_rw [entry]
  rw [e]
  exact sign_test r (good_iter r h _) _

theorem bound (n : ℕ) (x : Fin n → ℝ) :
    (∑ i, x i * (C r n *ᵥ x) i) ≤ 2 * ∑ i, x i^2 := by
  let B (i j : Fin n) := (if i=j then 2 else 0) - C r n i j
  have pair (i j : Fin n) :
      x i * (C r n i j * x j) ≤ B i j * x i^2 / 2 + B j i * x j^2 / 2 := by
    unfold B
    by_cases h : i=j
    · subst j
      rw [entry,diag r n i i.isLt,if_pos rfl]
      exact le_of_eq (by ring)
    · rw [if_neg h,if_neg (Ne.symm h),symm r j i]
      linarith only [mul_nonpos_of_nonpos_of_nonneg (off r i j h) (sq_nonneg (x i+x j))]
  have row (i : Fin n) : (∑ j, B i j * x i^2 / 2) ≤ x i^2 := by
    simp only [B, div_eq_mul_inv, ← sum_mul, sum_sub_distrib, sum_ite_eq, mem_univ, if_true]
    rw [← div_eq_mul_inv]
    linarith only [mul_nonneg (row_sum r i) (sq_nonneg (x i))]
  have total := sum_le_sum (s := univ) (fun i _ => row i)
  simp only [mulVec,dotProduct,mul_sum]
  refine le_trans (sum_le_sum (fun i _ => sum_le_sum (fun j _ => pair i j))) ?_
  simp only [sum_add_distrib]
  rw [sum_comm (f := fun i j => B j i * x j^2 / 2)]
  rw [← mul_sum]
  linarith only [total]

theorem cap {μ : ℝ} (h : End.HasEigenvalue (C r n).toLin' μ) : μ ≤ 2 := by
  obtain ⟨x,hx⟩ := h.exists_hasEigenvector
  rw [End.hasEigenvector_iff,End.mem_eigenspace_iff,toLin'_apply] at hx
  have hpos : 0 < ∑ i, x i ^ 2 := by
    obtain ⟨i,e⟩ := Function.ne_iff.mp hx.2
    exact sum_pos' (fun i _ => sq_nonneg _) ⟨i,mem_univ _,sq_pos_of_ne_zero e⟩
  have b := bound r n x
  rw [hx.1] at b
  have c (i : Fin n) : x i * (μ • x) i = μ * x i ^ 2 := by
    rw [Pi.smul_apply,smul_eq_mul]; ring
  simp_rw [c] at b
  rw [← mul_sum] at b
  exact le_of_mul_le_mul_right b hpos

#print axioms Inward.cap
#print axioms Inward.bound
end
end Inward
