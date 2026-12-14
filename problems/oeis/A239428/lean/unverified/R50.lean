import R49
namespace A239428.Harmonic
open A239428.Frequency A239428.Translates OMA.S_oeis_a239428
open Finset Filter
open Triple (order base)

theorem block_count :
    ∀ᶠ j : ℕ in atTop, step j * base 8 ≤
      8*Collision.const*((j:ℝ)*(rank j*↑(rank (rank j))))*(block j).card := by
  filter_upwards [step_tends.eventually Collision.frequency,eventually_gt_atTop 0] with j hf hj
  rw [show order (step j) = 2*j from Nat.log_pow (by decide) _] at hf
  have h₁ : (rank (2*j):ℝ) ≤ 2*rank j := by exact_mod_cast rank_double hj
  have h₂ : (rank (rank (2*j)):ℝ) ≤ 2*rank (rank j) := by
    exact_mod_cast (rank_mono (rank_double hj)).trans (rank_double (rank_pos j))
  refine hf.trans ?_
  rw [Nat.cast_mul,Nat.cast_ofNat]
  calc
    _ ≤ (Collision.const:ℝ)*(2*j)*(2*rank j)*(2*rank (rank j))*(targets (step j)).card := by
      gcongr
    _ = _ := by unfold block; ring

noncomputable def value (M n : ℕ) : ℝ := if M < a n then 1/(n:ℝ) else 0

theorem block_lower (M : ℕ) :
    ∀ᶠ j : ℕ in atTop, (block j).card ≤
      6 * (step j:ℝ) * ∑ n ∈ block j, value M n := by
  filter_upwards [step_tends.eventually (many M)] with j h
  have he : ((block j).card:ℝ) = ∑ _ ∈ block j, (1:ℝ) := by simp
  rw [he,mul_sum]
  apply sum_le_sum
  intro n hn
  obtain ⟨h₁,h₂⟩ := mem_Ioc.mp (mem_filter.mp hn).1
  rw [value,if_pos (h n hn),← mul_div_assoc,mul_one,le_div_iff₀ (by
    exact_mod_cast (show 0 < n by omega) : (0:ℝ) < n),one_mul]
  exact_mod_cast h₂

theorem divergence (M : ℕ) :
    ¬Summable (fun n : ℕ => if M < a n then 1/(n:ℝ) else 0) := by
  intro h
  change Summable (value M) at h
  have hs := grouped (fun i => by unfold value;split <;> positivity) h
  apply second
  apply Summable.of_norm_bounded_eventually_nat
    (hs.mul_left (48*Collision.const / base 8))
  filter_upwards [block_count,block_lower M,eventually_gt_atTop 0] with j hc hl hj
  have h₁ := rank_pos j
  have h₂ := rank_pos (rank j)
  have hp := step_pos j
  have hb := Triple.base_pos 8
  rw [Real.norm_of_nonneg (show 0 ≤ term j by unfold term;positivity),term,
    div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) hb]
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<step j by positivity)
  have ht := hc.trans (mul_le_mul_of_nonneg_left hl (by positivity))
  linarith only [ht]
end A239428.Harmonic
#print axioms A239428.Harmonic.divergence
