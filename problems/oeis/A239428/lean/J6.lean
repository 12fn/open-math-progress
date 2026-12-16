import J5
namespace A239428.Center
open OMA.S_oeis_a239428 Finset Scale Point
open Triple (order)
open scoped Classical
noncomputable section
variable {n m i j h : ℕ} {b : ℝ}

def box (f : ℕ → ℝ) (n h : ℕ) :=
  ∑ k ∈ range h, ∑ j ∈ range h, atLag f n (k+j)

variable {f u : ℕ → ℝ}

theorem lag_partial (hu : ∀ t, u t = ∑ x ∈ range (t+1), f x)
    (n k : ℕ) : atLag u n k = ∑ x ∈ range (n+1-k), f x := by
  rw [atLag]
  split
  · rw [hu,show n+1-k = n-k+1 by omega]
  · simp [Nat.sub_eq_zero_of_le (show n+1 ≤ k by omega)]

theorem lag_decrement (hu : ∀ t, u t = ∑ x ∈ range (t+1), f x)
    (n k : ℕ) : atLag u n k - atLag u n (k+1) = atLag f n k := by
  rw [lag_partial hu,lag_partial hu,atLag]
  split
  · rw [show n+1-k = n-k+1 by omega,sum_range_succ,show n+1-(k+1)=n-k by omega]
    ring
  · rw [show n+1-k=n+1-(k+1) by omega,sub_self]

theorem lag_box (hu : ∀ t, u t = ∑ x ∈ range (t+1), f x)
    (n k h : ℕ) :
    atLag u n k - atLag u n (k+h) = ∑ j ∈ range h, atLag f n (k+j) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [sum_range_succ,← ih,← lag_decrement hu,← add_assoc]
    ring

theorem diff_box (hu : ∀ t, u t = ∑ x ∈ range (t+1), f x) (n i : ℕ) :
    diff u n i = -(box f n (2^i)) / 2^(i+1) := by
  rw [diff_haar,box,← sum_neg_distrib]
  congr 1
  apply sum_congr rfl
  intro k hk
  rw [← lag_box hu,neg_sub]

theorem diff_P_box (n i : ℕ) : diff P n i = -(box q n (2^i)) / 2^(i+1) :=
  diff_box (fun _ => rfl) _ _

theorem diff_R_box (n i : ℕ) : diff R n i = -(box (fun _ => 1) n (2^i)) / 2^(i+1) :=
  diff_box (by intro;simp [R]) _ _

end
end A239428.Center
