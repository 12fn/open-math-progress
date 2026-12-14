import Final3
namespace A239428.Center
open OMA.S_oeis_a239428 Finset Scale Point
open Triple (order)
open scoped Classical
noncomputable section
variable {n m i j h : ℕ} {b : ℝ}

def q (x : ℕ) : ℝ := Edge.Q x
def P (t : ℕ) : ℝ := ∑ x ∈ range (t+1), q x
def R (t : ℕ) : ℝ := t+1
def g (b : ℝ) (x : ℕ) := q x-b
def corr (b : ℝ) (t : ℕ) := ∑ x ∈ range (t+1), g b x * g b (t-x)
def base (b : ℝ) (t : ℕ) := 2*b*P t - b^2 * R t
def C (t : ℕ) : ℝ := (ordered t).card

theorem q_nonneg (x : ℕ) : 0 ≤ q x := by simp [q,Edge.Q]; split <;> simp

theorem q_bound (x : ℕ) : q x ≤ 1 := by simp [q,Edge.Q]; split <;> simp

theorem P_nonneg (t : ℕ) : 0 ≤ P t := sum_nonneg fun x _ => q_nonneg x

theorem P_mono : Monotone P := fun _ _ h =>
  sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ h)) (fun x _ _ => q_nonneg x)

theorem P_bound (t : ℕ) : P t ≤ R t := by
  simpa [P,R] using sum_le_sum (s:=range (t+1)) (fun x _ => q_bound x)

theorem C_eq (t : ℕ) : C t = ∑ x ∈ range (t+1), q x * q (t-x) := by
  unfold C q
  have h := Edge.count_conv t
  unfold Edge.conv at h
  exact_mod_cast h.symm

theorem expand (b : ℝ) (t : ℕ) : C t = base b t + corr b t := by
  have hr : (∑ x ∈ range (t+1), q (t-x)) = P t := by
    simpa [P] using sum_range_reflect q (t+1)
  have he (x) : g b x * g b (t-x) = q x*q (t-x)-b*q x-b*q (t-x)+b^2 := by
    unfold g
    ring
  simp only [base,corr,he,sum_add_distrib,sum_sub_distrib,← mul_sum,hr,← C_eq,
    sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  unfold R P
  ring

end
end A239428.Center
