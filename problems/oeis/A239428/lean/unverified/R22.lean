import R21
namespace A239428.Frequency
open OMA.S_oeis_a239428 A239428.Sift
open Triple (order depth large base base_pos)
open Filter Finset
open Real (log)
open scoped Classical

noncomputable def weight (k : ℕ) : ℝ := 1 + 10 * log (large k)
theorem weight_ge (k : ℕ) : 1 ≤ weight k :=
  le_add_of_nonneg_right (mul_nonneg (by norm_num) (Real.log_natCast_nonneg _))

noncomputable def coef : ℝ := (16^2*8*2048*8*320^4) / (base 8)^4
theorem coef_pos : 0 < coef := by have := base_pos 8;unfold coef;positivity

theorem cost_short {N H : ℕ} (hk : 1600 ≤ order N) (hh : H ≤ order N)
    (hc : N ≤ 16*(order N)^2*(short N H).card) :
    ((short N H).card:ℝ)^2 ≤ 8*(targets N).card*(H:ℝ)^2 *
      Four.error (large (order N)) (depth (order N)) (8*N) := by
  have ho : order N ≤ N := Nat.log_le_self _ _
  have hs : short N H ⊆ population N := by
    intro x hx
    simp only [short,mem_filter] at hx
    exact enters_sub N hx.1
  have h₀ := Nat.cast_le (α := ℝ) |>.mpr (many_pairs (by omega) hs hc)
  push_cast at h₀
  have ht := sum_le_card_nsmul (targets N) _ _ (fun t ht => bounded_short hk hh ht)
  rw [nsmul_eq_mul] at ht
  linarith only [h₀,ht]

theorem squeeze {N H : ℕ} (hk : 1600 ≤ order N) (hh : H ≤ order N)
    (hc : N ≤ 16*(order N)^2*(short N H).card) :
    (N:ℝ) ≤ coef * (targets N).card * (H:ℝ)^2 * weight (order N)^4 := by
  have ho : order N ≤ N := Nat.log_le_self _ _
  have hp : 0 < N := by omega
  have hb := base_pos 8
  have hl := Triple.depth_log hk
  have ht : 0 < log (depth (order N)) := by
    have he : (0:ℝ) < order N := by exact_mod_cast (by omega : 0 < order N)
    linarith
  have h₀ : (N:ℝ) ≤ 16*(order N:ℝ)^2*(short N H).card := by exact_mod_cast hc
  have h₁ := pow_le_pow_left₀ (by positivity) h₀ 2
  have h₂ := cost_short hk hh hc
  rw [Four.error,← mul_div_assoc,le_div_iff₀ (by positivity)] at h₂
  push_cast at h₂
  have h₃ := pow_le_pow_left₀ (by positivity) hl 4
  unfold coef weight
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _
    (show (0:ℝ) < N * log (depth (order N))^4 by positivity)
  linarith only [mul_le_mul_of_nonneg_right h₁
      (show 0 ≤ (base 8)^4 * log (depth (order N))^4 by positivity),
    mul_le_mul_of_nonneg_right h₃
      (show 0 ≤ (base 8)^4 * log (depth (order N))^4 * ((short N H).card:ℝ)^2 by positivity),
    mul_le_mul_of_nonneg_right h₂ (show 0 ≤ (320:ℝ)^4 * log (depth (order N))^4 by positivity)]
end A239428.Frequency
