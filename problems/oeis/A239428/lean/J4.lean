import J3
namespace A239428.Center
open OMA.S_oeis_a239428 Finset Scale Point
open Triple (order)
open scoped Classical
noncomputable section
variable {n m i j h : ℕ} {b : ℝ}

theorem base_one (hb : 0 ≤ b) (n i : ℕ) :
    max (diff (base b) n i) 0 ≤ b^2 * (avg R n i - avg R n (i+1)) := by
  rw [diff_base,show avg R n i - avg R n (i+1) = -diff R n i by rw [diff,neg_sub],mul_neg]
  have h := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 2*b) (diff_P n i)
  exact max_le (by linarith) (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (diff_R n i)))

theorem avg_zero (f : ℕ → ℝ) (n : ℕ) : avg f n 0 = f n := by
  simp [avg,last,atLag]

theorem base_total (hb : 0 ≤ b) (n j : ℕ) :
    rise (base b) n j ≤ b^2 * (R n - avg R n j) := by
  induction j with
  | zero => simp [rise,avg_zero]
  | succ j ih =>
    rw [rise,sum_range_succ]
    unfold rise at ih
    linarith only [ih,base_one hb n j]

theorem base_coarse (hb : 0 ≤ b) (n j : ℕ) :
    rise (base b) n j ≤ b^2 * (n+1) := by
  have he : 0 ≤ avg R n j := by rw [avg,last_eq];unfold R;positivity
  exact (base_total hb n j).trans (mul_le_mul_of_nonneg_left (sub_le_self _ he) (sq_nonneg b))

theorem lag_R (n k : ℕ) : atLag R n k = ((n+1-k:ℕ):ℝ) := by
  unfold atLag R
  split
  · rw [show n+1-k=n-k+1 by omega]
    rw [Nat.cast_add,Nat.cast_one]
  · rw [Nat.sub_eq_zero_of_le (by omega),Nat.cast_zero]

def ramp (x : ℕ) : ℝ := (x:ℝ)*(x+1)/2

theorem last_R (n h : ℕ) : last R n h = ramp (n+1) - ramp (n+1-h) := by
  unfold last
  induction h with
  | zero => simp
  | succ h ih =>
    rw [sum_range_succ,ih,lag_R]
    rcases le_or_gt h n with hh|hh
    · rw [show n+1-h=n+1-(h+1)+1 by omega]
      unfold ramp
      push_cast
      ring
    · simp [Nat.sub_eq_zero_of_le (show n+1 ≤ h by omega),
        Nat.sub_eq_zero_of_le (show n+1 ≤ h+1 by omega)]

end
end A239428.Center
