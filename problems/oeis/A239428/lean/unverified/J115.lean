import J114
namespace A239428.Thin
open OMA.S_oeis_a239428 Finset Sift Frequency Translates Partial Filter Asymmetric Collision
open Triple (order base)
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C L M J q a₀ s K v Z R : ℕ} {A U B T E : Finset ℕ}

open Harmonic

def mass (M t : ℕ) : ℝ :=
  if M ≤ a t ∧ order (order t) ≤ 2^130*a t then 1/((t:ℝ)*rank t) else 0

theorem zone_lower (M : ℕ) :
    ∀ᶠ j : ℕ in atTop, ((zone j).card:ℝ) ≤
      15 * (Harmonic.step j:ℝ) * j * ∑ t ∈ zone j, mass M t := by
  filter_upwards [cut_tends.eventually (eventually_ge_atTop (M+1)),eventually_gt_atTop 0]
    with j hm hj
  have he : ((zone j).card:ℝ) = ∑ _ ∈ zone j, (1:ℝ) := by simp
  rw [he,mul_sum]
  apply sum_le_sum
  intro t ht
  obtain ⟨hp,hb,ho⟩ := zone_basic hj ht
  have ha : cut j ≤ a t := (mem_filter.mp ht).2
  have hd : order (order t) ≤ 2^130*a t := by
    unfold cut at hm ha
    omega
  have hr := rank_pos t
  rw [mass,if_pos ⟨by omega,hd⟩,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),one_mul]
  exact_mod_cast hb

end
end A239428.Thin
