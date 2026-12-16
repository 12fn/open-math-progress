import J12
namespace A239428.Center
open OMA.S_oeis_a239428 Finset Scale Point Filter Topology
open Triple (order order_tends)
open Real (log)
open scoped Classical
noncomputable section
variable {n m i j h r x y D : ℕ} {b ε : ℝ}

def window (n h : ℕ) := ∑ x ∈ Finset.range (n+1),
  q x * (pre (n+1-x) - pre (n+1-x-h))

theorem q_zero : q 0 = 0 := by rw [q_eq,if_neg (by decide)]

theorem lag_q (n k : ℕ) : atLag q n k = q (n-k) := by
  rw [atLag]
  split
  · rfl
  · rw [Nat.sub_eq_zero_of_le (by omega),q_zero]

theorem window_eq (n h : ℕ) : window n h = last C n h := by
  have hu (x) : pre (n+1-x) - pre (n+1-x-h) =
      ∑ j ∈ range h, q (n-j-x) := by
    rw [Nat.sub_sub,add_comm x h,← lag_P,← lag_P,add_comm h x,lag_box (u:=P) (f:=q) (fun _ => rfl)]
    apply sum_congr rfl
    intro i hi
    rw [lag_q,add_comm x i,← Nat.sub_sub]
  unfold window
  simp_rw [hu,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  rw [atLag]
  split
  · next he =>
    rw [C_eq]
    symm
    apply sum_subset (range_mono (by omega))
    intro x hx hx'
    rw [Nat.sub_eq_zero_of_le (by have := Finset.mem_range.not.mp hx';omega),q_zero,mul_zero]
  · next he =>
    apply sum_eq_zero
    intro x hx
    rw [Nat.sub_eq_zero_of_le (by omega : n ≤ j),Nat.zero_sub,q_zero,mul_zero]

theorem window_F (n i : ℕ) : window n (2^i) = (F n i:ℝ) := by
  simp only [window_eq,last_eq,F,C,Nat.cast_sum]

end
end A239428.Center
