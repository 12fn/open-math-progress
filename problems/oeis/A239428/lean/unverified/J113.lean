import J112
namespace A239428.Thin
open OMA.S_oeis_a239428 Finset Sift Frequency Translates Partial Filter Asymmetric Collision
open Triple (order base)
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C L M J q a₀ s K v Z R : ℕ} {A U B T E : Finset ℕ}

open Harmonic

def cut (j : ℕ) := order (segment (Harmonic.step j))/2^130
def zone (j : ℕ) := goodTotals (Harmonic.step j) (cut j)

theorem cut_tends : Tendsto cut atTop atTop := by
  apply tendsto_atTop.mpr
  intro a
  filter_upwards [(Triple.order_tends.comp (segment_tends.comp step_tends)).eventually
    (eventually_ge_atTop (a*2^130))] with j h
  exact (Nat.le_div_iff_mul_le (by positivity)).mpr h

set_option exponentiation.threshold 400 in
theorem abundant :
    ∀ᶠ j : ℕ in atTop, Harmonic.step j ≤ 2^306*weight j*(zone j).card := by
  filter_upwards [step_tends.eventually optimal] with j h
  have hl : 2^130 * cut j ≤ order (segment (Harmonic.step j)) := Nat.mul_div_le _ _
  refine (h (cut j) hl).trans (Nat.mul_le_mul_right _ ?_)
  exact (Nat.mul_le_mul_left _ (step_factor j)).trans (by rw [← mul_assoc];exact le_rfl)

theorem zone_basic (hj : 0 < j) (ht : t ∈ zone j) :
    0 < t ∧ t*rank t ≤ 15*Harmonic.step j*j ∧ 2*order (order t) ≤ order (segment (Harmonic.step j)) := by
  obtain ⟨hl,hu⟩ := mem_Ioc.mp (mem_filter.mp ht).1
  have he : order (Harmonic.step j) = 2*j := Nat.log_pow (by decide) _
  have ho : order t ≤ 2*j+2 := by
    apply (Nat.log_mono_right (show t ≤ Harmonic.step j*4 by omega)).trans
    unfold Harmonic.step
    rw [show 4 = 2^2 by rfl,← pow_add,Nat.log_pow (by decide)]
  refine ⟨by omega,(Nat.mul_le_mul hu (show rank t ≤ 5*j by unfold rank;omega)).trans
    (by ring_nf;exact le_rfl),?_⟩
  rw [segment,width,he]
  have ha : order t ≤ (2*j+1)^2 := by nlinarith
  have hb : 2^order (order t) ≤ (2*j+1)^2 := by
    by_cases h : order t = 0
    · rw [h];simp [order];nlinarith
    exact (Nat.pow_log_le_self _ h).trans ha
  have hc := Nat.pow_le_pow_left hb 2
  rw [← pow_mul] at hc
  rw [mul_comm 2,← Nat.log_pow (by decide : 1 < 2) (order (order t)*2)]
  apply Nat.log_mono_right
  exact hc.trans (Nat.pow_le_pow_right (by positivity) (by decide))

end
end A239428.Thin
