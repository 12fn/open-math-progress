import Finish2
namespace A239428.Scale
open Edge Finset

theorem reflection_bound (v : ℕ → ℤ) (n : ℕ) :
    2*(∑ j ∈ range (n+1), v j)^2 ≤
    ((n:ℤ)+1)*((∑ j ∈ range (n+1), (v j)^2) + conv v v n) := by
  have h := sq_sum_le_card_mul_sum_sq (s := range (n+1)) (f := fun j => v j+v (n-j))
  have hr (f : ℕ → ℤ) :
      (∑ j ∈ range (n+1), f (n-j)) = ∑ j ∈ range (n+1), f j := by
    simpa using sum_range_reflect f (n+1)
  have ht := hr (fun j => (v j)^2)
  simp only [add_sq,sum_add_distrib,card_range,Nat.cast_add,Nat.cast_one,hr v,ht,
    mul_assoc,← mul_sum] at h
  unfold conv
  linarith only [h]

end A239428.Scale
