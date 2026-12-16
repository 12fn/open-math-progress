import TableCount
open Finset OMA.S_oeis_a268298
namespace A268298

open Filter in
theorem level_density_zero :
    Tendsto (fun N : ℕ => (↑(#{n ∈ range N | a n = 1}):ℝ) / N) atTop (nhds 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨M,h⟩ := level_density_bound (half_pos he)
  filter_upwards [eventually_ge_atTop M,eventually_gt_atTop 0] with N hN hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  exact ((div_le_iff₀ (by positivity : 0 < (N:ℝ))).mpr (h N hN)).trans_lt (half_lt_self he)

open Filter Classical in
theorem counterexample_density_zero :
    Tendsto (fun N : ℕ =>
      (↑(#{n ∈ range N | 0 < n ∧ ¬(a n = 1 ↔ ∃ k : ℕ, n=3^k)}):ℝ) / N)
        atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds level_density_zero
    (fun n => by dsimp only; positivity) ?_
  intro N
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro n hn
  obtain ⟨h,_,he⟩ := mem_filter.mp hn
  refine mem_filter.mpr ⟨h,?_⟩
  by_contra h1
  apply he
  exact ⟨fun hh => (h1 hh).elim,by rintro ⟨k,rfl⟩;exact power_three _⟩
#print axioms level_density_zero
#print axioms counterexample_density_zero
