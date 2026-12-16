import ACmodel
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


open scoped Topology

theorem model_limit :
    Tendsto (fun R => modelTotal (sizeR R) / Real.log (sizeR R)) atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨B,hB⟩ := exists_nat_gt (5/ε)
  have hb : 0 < B := Nat.cast_pos (α:=ℝ) |>.mp (lt_trans (by positivity) hB)
  filter_upwards [model_reverse hb,model_strict,price_bounds,
    log_size_top.eventually (eventually_gt_atTop 0)] with R hr hm hp hx
  change 0 < Real.log (sizeR R) at hx
  have h1 : 0 < 2*scalePrice R := by linarith only [hp.1]
  have h2 : modelTotal (sizeR R) ≤ Real.log (sizeR R) :=
    le_of_mul_le_mul_left (le_trans (le_add_of_nonneg_right hx.le) hm) h1
  rw [Real.dist_eq,abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt,lt_div_iff₀ hx]
    apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg (α:=ℝ) B)
    rw [div_lt_iff₀ hε] at hB
    linarith only [hr,mul_lt_mul_of_pos_right hB hx]
  exact lt_of_le_of_lt (sub_nonpos.mpr (div_le_one_of_le₀ h2 hx.le)) hε
#print axioms model_limit

end OMA.A277312
