import J131
namespace A239428.Boundary
open OMA.S_oeis_a239428 Finset Center Point Filter
open Triple (order)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r i p H N : ℕ} {U V : ℕ → ℝ} {c : ℝ}

def sign (x : ℕ) := q (x+1)-q x

def total (n : ℕ) (U : ℕ → ℝ) :=
  ∑ x ∈ range n, sign x*U (n-1-x)

theorem q_zero : q 0 = 0 := by
  have h : ¬ (intervalCount 0).Prime := by decide
  simp [q,Edge.Q,h]

theorem shift (n : ℕ) (h : U 0 = 0) :
    (∑ x ∈ range n, q (x+1)*U (n-1-x)) = ∑ x ∈ range n, q x*U (n-x) := by
  have he := sum_range_succ' (fun x => q x*U (n-x)) n
  rw [sum_range_succ,q_zero,zero_mul,add_zero,Nat.sub_self,h,mul_zero,add_zero] at he
  rw [he]
  apply sum_congr rfl
  intro x hx
  rw [show n-1-x = n-(x+1) by omega]

theorem by_parts (n : ℕ) (h : U 0 = 0) :
    total n U = ∑ x ∈ range n, q x*(U (n-x)-U (n-1-x)) := by
  simp only [total,sign,sub_mul,sum_sub_distrib,shift n h,mul_sub]

theorem upper (n : ℕ) (h : Minor U) : total n U ≤ C n := by
  rw [by_parts n h.1,C_eq,sum_range_succ,Nat.sub_self,q_zero,mul_zero,add_zero]
  apply sum_le_sum
  intro x hx
  have ht := mem_range.mp hx
  apply mul_le_mul_of_nonneg_left _ (q_nonneg _)
  have he := h.2 (n-1-x)
  rwa [show n-1-x+1=n-x by omega] at he

theorem limit (ha : a n ≤ 1) (h : Minor U) : total n U ≤ 2 :=
  (upper n h).trans (show C n ≤ 2 by unfold C;exact_mod_cast ordered_small ha)

end
end A239428.Boundary
