import J9
namespace A239428.Center
open OMA.S_oeis_a239428 Finset Scale Point Filter Topology
open Triple (order order_tends)
open Real (log)
open scoped Classical
noncomputable section
variable {n m i j h r x y D : ℕ} {b ε : ℝ}

def β (n : ℕ) (b : ℝ) := b*log n^2

theorem lag_P (n k : ℕ) : atLag P n k = pre (n+1-k) :=
  lag_partial (f:=q) (fun _ => rfl) _ _

theorem lag_base (n k : ℕ) (b : ℝ) :
    atLag (base b) n k = 2*b*pre (n+1-k) - b^2*((n+1-k:ℕ):ℝ) := by
  rw [← lag_P,← lag_R]
  unfold atLag
  split <;> simp [base]

theorem Lower.prefix (h : Lower n ε) (hb : 0 ≤ b) (hu : β n b ≤ 2)
    (hxy : x ≤ y) (hy : y ≤ n+1) :
    ((2*b*pre x - b^2*x) - (2*b*pre y - b^2*y))*log n^4 ≤ 4*ε*n := by
  have ht : 0 ≤ β n b := mul_nonneg hb (sq_nonneg _)
  have hp := mul_le_mul_of_nonneg_left (h x y hxy hy) (show 0 ≤ 2*β n b by positivity)
  have he : 0 ≤ ε*n := by simpa using h 0 0 le_rfl (Nat.zero_le _)
  have hj := mul_le_mul_of_nonneg_right hu he
  have hh := mul_nonneg (mul_nonneg ht (sub_nonneg.mpr hu))
    (sub_nonneg.mpr (Nat.cast_le (α:=ℝ) |>.mpr hxy))
  unfold β at hp hj hh
  linarith only [hp,hj,hh]

theorem Lower.single (h : Lower n ε) (hb : 0 ≤ b) (hu : β n b ≤ 2) (i : ℕ) :
    diff (base b) n i * log n^4 ≤ 2*ε*n := by
  have he (k : ℕ) (_ : k ∈ Finset.range (2^i)) :
      (atLag (base b) n (k+2^i) - atLag (base b) n k)*log n^4 ≤ 4*ε*n := by
    rw [lag_base,lag_base]
    exact h.prefix hb hu (Nat.sub_le_sub_left (Nat.le_add_right _ _) _) (Nat.sub_le ..)
  have ht := sum_le_sum he
  rw [← sum_mul,sum_const,card_range,nsmul_eq_mul,Nat.cast_pow,Nat.cast_two] at ht
  rw [diff_haar,div_mul_eq_mul_div,div_le_iff₀ (by positivity),pow_succ (2:ℝ) i]
  linarith only [ht]

end
end A239428.Center
