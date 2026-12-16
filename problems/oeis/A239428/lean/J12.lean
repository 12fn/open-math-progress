import J11
namespace A239428.Center
open OMA.S_oeis_a239428 Finset Scale Point Filter Topology
open Triple (order order_tends)
open Real (log)
open scoped Classical
noncomputable section
variable {n m i j h r x y D : ℕ} {b ε : ℝ}

theorem small_base (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ b : ℝ, 0 ≤ b → β n b ≤ 2 →
      rise (base b) n (order n+1)*log n^4 ≤ ε*n := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (8/ε) (by norm_num : (1:ℝ)<2)
  let j := k+1
  have hj : 1 ≤ j := Nat.le_add_left _ _
  have h₁ : 4/(2:ℝ)^j ≤ ε/2 := by
    have hh := (div_lt_iff₀ he).mp (hk.trans_le (pow_le_pow_right₀ (by norm_num) (Nat.le_succ k)))
    rw [div_le_iff₀ (by positivity)]
    change 8 < (2:ℝ)^j * ε at hh
    linarith
  let d := ε/(4*j)
  have hd : 0 < d := by unfold d;positivity
  have h₂ : 2*(j:ℝ)*d = ε/2 := by
    unfold d
    field_simp; norm_num
  filter_upwards [lower hd,order_tends.eventually (eventually_ge_atTop j),
    eventually_gt_atTop 0] with n hn hm hn'
  intro b hb hu
  apply (hn.two_parts hb hu hj (by omega) hn'.ne').trans
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem base_limit {b : ℕ → ℝ} (hb : ∀ᶠ n in atTop, 0 ≤ b n ∧ β n (b n) ≤ 2) :
    Tendsto (fun n => rise (base (b n)) n (order n+1)*log n^4/(n:ℝ)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [hb,small_base (half_pos he),eventually_gt_atTop 0] with n hn ht hp
  rw [Real.dist_eq,sub_zero,abs_of_nonneg]
  · apply lt_of_le_of_lt _ (half_lt_self he)
    exact (div_le_iff₀ (by positivity : 0 < (n:ℝ))).mpr (ht _ hn.1 hn.2)
  · have hh : 0 ≤ rise (base (b n)) n (order n+1) := sum_nonneg fun _ _ => le_max_right ..
    positivity

end
end A239428.Center
