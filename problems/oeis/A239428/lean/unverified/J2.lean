import J1
namespace A239428.Center
open OMA.S_oeis_a239428 Finset Scale Point
open Triple (order)
open scoped Classical
noncomputable section
variable {n m i j h : ℕ} {b : ℝ}

def atLag (f : ℕ → ℝ) (n k : ℕ) := if k ≤ n then f (n-k) else 0
def last (f : ℕ → ℝ) (n h : ℕ) := ∑ k ∈ range h, atLag f n k
def avg (f : ℕ → ℝ) (n i : ℕ) := last f n (2^i) / 2^i
def diff (f : ℕ → ℝ) (n i : ℕ) := avg f n (i+1) - avg f n i
def rise (f : ℕ → ℝ) (n j : ℕ) := ∑ i ∈ range j, max (diff f n i) 0

theorem last_eq (f : ℕ → ℝ) (n h : ℕ) :
    last f n h = ∑ t ∈ Icc (n+1-h) n, f t := by
  unfold last
  induction h with
  | zero => simp
  | succ h ih =>
    rw [sum_range_succ,ih,atLag]
    rcases le_or_gt h n with hh|hh
    · have he : Icc (n+1-(h+1)) n = insert (n-h) (Icc (n+1-h) n) := by
        ext z
        simp only [mem_Icc,mem_insert]
        omega
      rw [he,sum_insert (by simp only [mem_Icc];omega),add_comm,if_pos hh]
    · rw [show n+1-(h+1)=n+1-h by omega,if_neg hh.not_ge,add_zero]

theorem avg_C (n i : ℕ) : avg C n i = (F n i:ℝ)/2^i := by
  simp only [avg,last_eq,F,C,Nat.cast_sum]

theorem diff_C (n i : ℕ) : diff C n i = changeAt n i := by
  rw [diff,avg_C,avg_C,changeAt,excess]
  push_cast
  rw [pow_succ]
  field_simp

theorem rise_C (n j : ℕ) : rise C n j = variation n j := by
  simp only [rise,diff_C,variation]

theorem diff_haar (f : ℕ → ℝ) (n i : ℕ) :
    diff f n i =
      (∑ k ∈ range (2^i), (atLag f n (k+2^i) - atLag f n k)) / 2^(i+1) := by
  simp only [diff,avg,last,pow_succ (2:ℕ),mul_two, sum_range_add,sum_sub_distrib]
  simp only [add_comm ((2:ℕ)^i),pow_succ (2:ℝ)]
  field_simp
  ring

end
end A239428.Center
