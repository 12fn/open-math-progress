import Mathlib
namespace A264946Proof
open Filter Finset
open scoped Topology

theorem positive_triangular_limit (w : ℕ → ℕ → ℝ) (f : ℕ → ℝ) (c : ℝ)
    (hw : ∀ n m, 0 ≤ w n m)
    (hcol : ∀ m, Tendsto (fun n => w n m) atTop (𝓝 0))
    (hrow : Tendsto (fun n => ∑ m ∈ range (n+1), w n m) atTop (𝓝 1))
    (hf : Tendsto f atTop (𝓝 c)) :
    Tendsto (fun n => ∑ m ∈ range (n+1), w n m * f m) atTop (𝓝 c) := by
  have herr : Tendsto (fun n => ∑ m ∈ range (n+1), w n m * (f m-c)) atTop (𝓝 0) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨M,hM⟩ := Metric.tendsto_atTop.mp hf (ε/4) (by positivity)
    have hprefix : Tendsto (fun n => ∑ m ∈ range M, w n m * |f m-c|) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum (range M) (fun m _ => (hcol m).mul_const |f m-c|)
    obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hprefix (ε/2) (by positivity)
    obtain ⟨L,hL⟩ := eventually_atTop.mp (hrow.eventually (gt_mem_nhds (by norm_num : (1:ℝ)<2)))
    refine ⟨max M (max N L),fun n hn => ?_⟩
    have hnM : M ≤ n := le_trans (le_max_left _ _) hn
    have hnN : N ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
    have hnL : L ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
    have he : n+1 = M+(n+1-M) := by omega
    have hsmall : ∑ m ∈ range M, w n m * |f m-c| < ε/2 := by
      have hh := hN n hnN
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (sum_nonneg (fun m _ => mul_nonneg (hw n m) (abs_nonneg _)))] at hh
      exact hh
    have htail : ∑ k ∈ range (n+1-M), w n (M+k)*|f (M+k)-c| ≤
        ε/4 * ∑ k ∈ range (n+1-M), w n (M+k) := by
      rw [mul_sum]
      apply sum_le_sum
      intro k hk
      have hk' := hM (M+k) (by omega)
      rw [Real.dist_eq] at hk'
      nlinarith [hw n (M+k)]
    have hmass : ∑ k ∈ range (n+1-M), w n (M+k) < 2 := by
      have htotal := hL n hnL
      rw [he, sum_range_add] at htotal
      have hpos : 0 ≤ ∑ k ∈ range M, w n k := sum_nonneg (fun k _ => hw n k)
      linarith
    rw [Real.dist_eq, sub_zero]
    calc
      |∑ m ∈ range (n+1), w n m*(f m-c)|
          ≤ ∑ m ∈ range (n+1), |w n m*(f m-c)| := abs_sum_le_sum_abs _ _
      _ = ∑ m ∈ range (n+1), w n m*|f m-c| := by
        apply sum_congr rfl
        intro m _
        rw [abs_mul, abs_of_nonneg (hw n m)]
      _ = (∑ m ∈ range M, w n m*|f m-c|) +
          ∑ k ∈ range (n+1-M), w n (M+k)*|f (M+k)-c| := by nth_rw 1 [he]; rw [sum_range_add]
      _ < ε := by nlinarith
  have h := herr.add (hrow.mul_const c)
  simp only [zero_add, one_mul] at h
  apply h.congr
  intro n
  rw [sum_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro m _
  ring
end A264946Proof
