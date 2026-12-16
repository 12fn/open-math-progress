import J8
namespace A239428.Center
open OMA.S_oeis_a239428 Finset Scale Point Filter Topology
open Triple (order order_tends)
open Real (log)
open scoped Classical
noncomputable section
variable {n m i j h r x y D : ℕ} {b ε : ℝ}

def Lower (n : ℕ) (ε : ℝ) :=
  ∀ x y : ℕ, x ≤ y → y ≤ n+1 → (y:ℝ)-x ≤ (pre y-pre x)*log n^2+ε*n

theorem Grid.lower (hg : Grid D r) (hr : 0 < r) (h₁ : r ≤ n)
    (h₂ : n < 2*D*r) (hd : 5*(r:ℝ) ≤ ε*n) : Lower n ε := by
  intro x y hxy hy
  have h := hg.interval hr (Nat.sub_le_sub_right hxy 1) (by omega)
  rw [← pre_eq,← pre_eq] at h
  have ht := Real.log_le_log (by positivity : (0:ℝ)<r) (Nat.cast_le.mpr h₁)
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hu := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.log_nonneg hr') ht 2)
    (sub_nonneg.mpr (pre_mono hxy))
  have hx : ((x-1:ℕ):ℝ) ≤ x := by exact_mod_cast Nat.sub_le x 1
  have hy' : (y:ℝ) ≤ ((y-1:ℕ):ℝ)+1 := by exact_mod_cast (show y ≤ y-1+1 by omega)
  linarith only [hx,hy',h,hu,hr',hd]

theorem lower (he : 0 < ε) : ∀ᶠ n in atTop, Lower n ε := by
  obtain ⟨D,hD⟩ := exists_nat_gt (5/ε)
  have hd : 0 < D := by exact_mod_cast (by positivity : (0:ℝ)<5/ε).trans hD
  have h₁ : 5 ≤ ε*D := by rw [mul_comm];exact ((div_lt_iff₀ he).mp hD).le
  obtain ⟨M,hM⟩ := eventually_atTop.1 (grid_eventual D)
  filter_upwards [eventually_ge_atTop ((M+1)*D)] with n hn
  let r := n/D
  have hr : M+1 ≤ r := (Nat.le_div_iff_mul_le hd).mpr hn
  have hl : D*r ≤ n := Nat.mul_div_le .. 
  have hu : n < 2*D*r := by
    have hh : n < (r+1)*D := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
    have ht : D ≤ D*r := Nat.le_mul_of_pos_right _ (by omega)
    linarith only [ht,hh]
  refine (hM r (by omega)).lower (by omega) (Nat.div_le_self ..) hu ?_
  have h₂ : (D:ℝ)*r ≤ n := by exact_mod_cast hl
  linarith only [mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α:=ℝ) r),
    mul_le_mul_of_nonneg_left h₂ he.le]

end
end A239428.Center
