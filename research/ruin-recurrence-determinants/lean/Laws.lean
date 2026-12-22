import Window

namespace Ruin
open Finset

structure Law where
  p : ℕ → ℝ
  nn : ∀ i, 0 ≤ p i
  mass : ∀ N, ∑ i ∈ range N, p i ≤ 1

def conv (X Y : Law) (k : ℕ) := ∑ i ∈ range (k+1), X.p i * Y.p (k-i)

variable (X Y : Law)

theorem conv_nn (k : ℕ) : 0 ≤ conv X Y k :=
  sum_nonneg fun _ _ => mul_nonneg (X.nn _) (Y.nn _)

theorem conv_mass (N : ℕ) : ∑ k ∈ range N, conv X Y k ≤ 1 := by
  have e : ∑ k ∈ range N, conv X Y k =
      ∑ i ∈ range N, X.p i * ∑ j ∈ range (N-i), Y.p j := by
    induction N with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih, conv, sum_range_succ (fun i => X.p i * Y.p (n-i)),
        ← add_assoc, ← sum_add_distrib, sum_range_succ]
      congr 1
      · refine sum_congr rfl fun i hi => ?_
        have := mem_range.mp hi
        rw [show n+1-i = n-i+1 by omega, sum_range_succ, mul_add]
      · simp
  rw [e]
  apply le_trans _ (X.mass N)
  exact sum_le_sum fun i _ => mul_le_of_le_one_right (X.nn i) (Y.mass _)

def homogeneous (h : 0 < X.p 0) : Kernel 2 where
  q _ t := X.p t
  pos := by decide
  top _ := h
  nn _ t _ := X.nn t
  mass n := X.mass (n+2)

-- Here k is total claim. Only destinations 1 and 2 need correction.
def survived (n k : ℕ) :=
  if k = n+3 then conv X Y k - (X.p (n+3)*Y.p 0 + X.p (n+2)*Y.p 1)
  else if k = n+2 then conv X Y k - X.p (n+2)*Y.p 0
  else conv X Y k

theorem survived_bounds (n k : ℕ) : 0 ≤ survived X Y n k ∧ survived X Y n k ≤ conv X Y k := by
  have h (m : ℕ) : 0 ≤ ∑ i ∈ range m, X.p i * Y.p (k-i) :=
    sum_nonneg fun _ _ => mul_nonneg (X.nn _) (Y.nn _)
  have h0 (m : ℕ) := mul_nonneg (X.nn m) (Y.nn 0)
  have h1 (m : ℕ) := mul_nonneg (X.nn m) (Y.nn 1)
  unfold survived
  split
  · next e =>
      have hn := h (n+2)
      subst k
      constructor
      · unfold conv
        rw [sum_range_succ, sum_range_succ, Nat.sub_self, show n+3-(n+2)=1 by omega]
        linarith only [hn]
      · exact sub_le_self _ (add_nonneg (h0 _) (h1 _))
  · split
    · next e =>
        have hn := h (n+2)
        subst k
        constructor
        · unfold conv
          rw [sum_range_succ, Nat.sub_self]
          linarith only [hn]
        · exact sub_le_self _ (h0 _)
    · exact ⟨conv_nn X Y k, le_rfl⟩

def seasonal (m d : ℕ) (hm : m ≤ 1) (hd : m+d = 4) (h : 0 < conv X Y m) : Kernel d where
  q n t := survived X Y n (m+t)
  pos := by omega
  top n := by
    simp only [Nat.add_zero, survived, if_neg (show m ≠ n+3 by omega),
      if_neg (show m ≠ n+2 by omega)]
    exact h
  nn n t _ := (survived_bounds X Y n (m+t)).1
  mass n := by
    have ht := conv_mass X Y (m+(n+d))
    rw [sum_range_add] at ht
    exact (sum_le_sum (s := range (n+d)) (fun t _ =>
      (survived_bounds X Y n (m+t)).2)).trans
        ((le_add_of_nonneg_left (sum_nonneg fun i _ => conv_nn X Y i)).trans ht)

def A := conv X Y 0 + conv X Y 1 + conv X Y 2 +
  (1 - ∑ j ∈ range 3, X.p j) * Y.p 0 + (1 - ∑ j ∈ range 2, X.p j) * Y.p 1

def L := conv X Y 0 + conv X Y 1 + (1 - ∑ j ∈ range 2, X.p j) * Y.p 0

theorem A_nn : 0 ≤ A X Y := by
  unfold A
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (conv_nn ..) (conv_nn ..))
    (conv_nn ..)) (mul_nonneg (sub_nonneg.mpr (X.mass 3)) (Y.nn 0)))
    (mul_nonneg (sub_nonneg.mpr (X.mass 2)) (Y.nn 1))

theorem L_bound : conv X Y 0 + conv X Y 1 ≤ L X Y :=
  le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (X.mass 2)) (Y.nn 0))

end Ruin
