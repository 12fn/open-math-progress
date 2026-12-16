import J13
namespace A239428.Center
open OMA.S_oeis_a239428 Finset Scale Point Filter Topology
open Triple (order order_tends)
open Real (log)
open scoped Classical
noncomputable section
variable {n m i j h r x y D : ℕ} {b ε : ℝ}

theorem Lower.first (hl : Lower n ε) (hh : h ≤ n) :
    ((h:ℝ)-ε*n)*P (n-h) ≤ window n h * log n^2 := by
  unfold window P
  rw [mul_sum,sum_mul]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (range_mono (show n-h+1 ≤ n+1 by omega)) ?_)
  · apply sum_le_sum
    intro x hx
    have hx' := Finset.mem_range.mp hx
    have he := hl (n+1-x-h) (n+1-x) (Nat.sub_le ..) (Nat.sub_le ..)
    have ht : ((n+1-x:ℕ):ℝ) - ((n+1-x-h:ℕ):ℝ) = h := by
      rw [Nat.cast_sub (by omega : h ≤ n+1-x)]
      ring
    rw [ht] at he
    linarith only [mul_le_mul_of_nonneg_left he (q_nonneg x)]
  · intro x hx hx'
    exact mul_nonneg (mul_nonneg (q_nonneg x) (sub_nonneg.mpr (pre_mono (Nat.sub_le ..))))
      (sq_nonneg _)

theorem Lower.prefix_mass (hl : Lower n ε) (hm : m ≤ n) :
    (m:ℝ)+1-ε*n ≤ P m*log n^2 := by
  have he := hl 0 (m+1) (Nat.zero_le _) (by omega)
  rw [pre_eq (m+1),Nat.add_sub_cancel,show pre 0=0 by simp [pre]] at he
  push_cast at he
  linarith

theorem Lower.mass (hl : Lower n ε) (hh : h ≤ n) (hp : ε*n ≤ h) :
    ((h:ℝ)-ε*n)*(n-h-ε*n) ≤ window n h*log n^4 := by
  have h₁ := mul_le_mul_of_nonneg_right (hl.first hh) (sq_nonneg (log n))
  have h₂ := hl.prefix_mass (Nat.sub_le n h)
  rw [Nat.cast_sub hh] at h₂
  linarith only [h₁,mul_le_mul_of_nonneg_left (show (n:ℝ)-h-ε*n ≤ P (n-h)*log n^2
    by linarith only [h₂]) (sub_nonneg.mpr hp)]

end
end A239428.Center
