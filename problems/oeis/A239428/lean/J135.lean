import J134
namespace A239428.Boundary
open OMA.S_oeis_a239428 Finset Center Point Filter
open Triple (order)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r i p H N : ℕ} {U V : ℕ → ℝ} {c : ℝ}

theorem mass_eq (hu : b+H ≤ n) : mass n b H = pre (n-b)-pre (n-b-H) := by
  have he := sum_range_add q (n-b-H) H
  rw [show n-b-H+H=n-b by omega] at he
  unfold pre mass
  rw [he,add_sub_cancel_left,← sum_range_reflect (fun i => q (n-b-H+i)) H]
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  unfold row
  congr 1
  omega

theorem paired_le (hu : b+H ≤ n) (h : Minor U) : paired U n b H ≤ C n := by
  let f := fun x => q x*q (n-x)
  have ht : paired U n b H ≤ ∑ i ∈ range H, f ((b+1)+i) := by
    apply sum_le_sum
    intro i hi
    unfold f row
    rw [show b+1+i=b+i+1 by omega,show n-(b+i+1) = n-b-1-i by omega,mul_comm (q (b+i+1))]
    exact mul_le_mul_of_nonneg_left (h.2 (b+i)) (q_nonneg _)
  have he (x) : 0 ≤ f x := mul_nonneg (q_nonneg _) (q_nonneg _)
  have hf : (∑ i ∈ range (b+1+H), f i) ≤ C n := by
    rw [C_eq]
    exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun i _ _ => he i)
  rw [sum_range_add] at hf
  exact ht.trans ((le_add_of_nonneg_left (sum_nonneg fun i _ => he i)).trans hf)

theorem required (ha : a n ≤ 1) (hu : b+H ≤ n) (h : Minor U) :
    span U b H * mass n b H ≤ stress U n b H + 2*H := by
  have ht := (paired_le hu h).trans
    (show C n ≤ 2 by unfold C;exact_mod_cast ordered_small ha)
  rw [integrate]
  linarith only [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg H)]

end
end A239428.Boundary
