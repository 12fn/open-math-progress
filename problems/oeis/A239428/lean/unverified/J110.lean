import J109
namespace A239428.Thin
open OMA.S_oeis_a239428 Finset Sift Frequency Translates Partial Filter Asymmetric Collision
open Triple (order base)
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C L M J q a₀ s K v Z R : ℕ} {A U B T E : Finset ℕ}

theorem size_bound (h : 3200 ≤ order X) :
    (width X:ℝ) ≤ (1000*log (↑(2^(order X/160):ℕ)))^2 := by
  rw [width,Nat.cast_pow,Nat.cast_add_one,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  apply pow_le_pow_left₀ (by positivity)
  have ht : (order X:ℝ)+1 ≤ 320*↑(order X/160:ℕ) := by
    exact_mod_cast (show order X+1≤320*(order X/160) by omega)
  linarith only [ht,mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le
    (Nat.cast_nonneg (α:=ℝ) (order X/160)),Nat.cast_nonneg (α:=ℝ) (order X/160)]

end
end A239428.Thin
