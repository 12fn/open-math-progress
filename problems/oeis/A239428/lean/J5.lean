import J4
namespace A239428.Center
open OMA.S_oeis_a239428 Finset Scale Point
open Triple (order)
open scoped Classical
noncomputable section
variable {n m i j h : ℕ} {b : ℝ}

theorem full_width (h : 2^j ≤ n+1) : R n - avg R n j = ((2:ℝ)^j-1)/2 := by
  rw [avg,last_R,R,ramp,ramp,Nat.cast_sub h]
  push_cast
  field_simp
  ring

theorem beyond (h : n < 2^j) : avg R n j = ramp (n+1) / 2^j := by
  simp [avg,last_R,Nat.sub_eq_zero_of_le h,ramp]

theorem base_short (hb : 0 ≤ b) (h : 2^j ≤ n+1) :
    rise (base b) n j ≤ b^2 * ((2:ℝ)^j-1)/2 := by
  apply (base_total hb n j).trans
  rw [full_width h]
  exact (mul_div_assoc ..).symm.le

theorem diff_R_short (h : 2^(i+1) ≤ n+1) : diff R n i = -(2:ℝ)^i / 2 := by
  have hl : 2^i ≤ n+1 := (Nat.pow_le_pow_right (by decide) (Nat.le_succ i)).trans h
  have ht := full_width h
  rw [pow_succ] at ht
  unfold diff
  linarith only [ht,full_width hl]

theorem diff_R_truncated (n i : ℕ) :
    (2:ℝ)^(i+1) * diff R n i =
      2*ramp (n+1-2^i) - ramp (n+1) - ramp (n+1-2^(i+1)) := by
  simp only [diff,avg,last_R,pow_succ (2:ℝ)]
  field_simp
  ring

end
end A239428.Center
