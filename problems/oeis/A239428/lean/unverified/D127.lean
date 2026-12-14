import D126
namespace A239428.Point
open OMA.S_oeis_a239428 Finset Lag Scale Explicit Triangle
open Triple (order)
open scoped Classical
variable {n i D h : ℕ}

noncomputable def changeAt (n i : ℕ) := (excess n i:ℝ) / 2^(i+1)
noncomputable def stock (n i : ℕ) := (U (2^i) n:ℝ) * U 1 n / 4^i

theorem decrease (n i : ℕ) : changeAt n i ^ 2 + stock n (i+1) ≤ stock n i := by
  have he : (excess n i:ℝ)^2 + (U (2^(i+1)) n:ℝ) * U 1 n ≤
      4 * ((U (2^i) n:ℝ) * U 1 n) := by exact_mod_cast consume n i
  unfold changeAt stock
  rw [div_pow,← pow_mul,mul_comm (i+1) 2,pow_mul,show (2:ℝ)^2=4 by norm_num,
    ← add_div,pow_succ (4:ℝ)]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right he (show 0 ≤ (4:ℝ)^i by positivity)]

theorem square_sum (n j : ℕ) :
    (∑ i ∈ range j, changeAt n i ^ 2) + stock n j ≤ (U 1 n:ℝ)^2 := by
  induction j with
  | zero => simp [stock,sq]
  | succ j ih =>
    rw [sum_range_succ]
    linarith only [ih,decrease n j]

theorem total_change (n j : ℕ) :
    (∑ i ∈ range j, changeAt n i) + (ordered n).card = (F n j:ℝ)/2^j := by
  induction j with
  | zero => simp [F]
  | succ j ih =>
    rw [sum_range_succ,add_right_comm,ih,changeAt,excess]
    push_cast
    rw [pow_succ]
    field_simp
    ring

end A239428.Point
