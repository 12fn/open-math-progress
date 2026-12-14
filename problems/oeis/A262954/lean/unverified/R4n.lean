import R4m
open OMA.S_oeis_a262954
namespace A262954

namespace LowFreq
open Finset Sift Bilinear MainWeight Wave
open Bands (window predict signed modSet)
open scoped Classical ComplexConjugate
noncomputable section
variable {n i j k d a h m r b p s K L A W H Z X Y q : ℕ}
variable {f g : ℕ → ℂ} {B : ℝ}

theorem width_ge (hj : K ≤ j) (hm : m ≤ cutoff j^(4*s)) (hp : 0 < m)
    (hs : 120*2^257+124 ≤ s) : (cutoff j)^(25*s) ≤ width (Bands.span s j) m j K := by
  rw [width,Nat.le_div_iff_mul_le (Nat.mul_pos hp (shrinkQ_pos j K))]
  have hz := cutoff_le j
  apply le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul hm (shrinkQ_bound hj)))
  rw [← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by omega) (by omega : 25*s+(4*s+498) ≤ 30*s)

theorem large_spike (hs : 120*2^257+124 ≤ s) :
    ∃ J ≥ 241*s, ∀ n ≥ Bands.threshold s J, ¬GoalAt n →
      ∃ j ≥ J, Bands.threshold s j ≤ n ∧ n < Bands.threshold s (j+1) ∧
        Fine (241*s) (cutoff j) ∧ Spike n (Bands.span s j) j (241*s) s := by
  obtain ⟨J,hJ,hu⟩ := large_centered hs
  refine ⟨J,hJ,fun n hn hf => ?_⟩
  obtain ⟨j,hj,hl,hh,he,ha⟩ := hu n hn hf
  have hz := cutoff_le j
  have ht : (2*Bands.span s j)^4 ≤ n :=
    (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by decide : 2 ≤ 4)) 4).trans hl
  exact ⟨j,hj,hl,hh,he,spike_of_major he (Bands.span_cap (by omega) hh) ht
    (hJ.trans hj) (Nat.pow_le_pow_right (by omega) (by omega : 4*s+498 ≤ 30*s)) ha⟩

end
end LowFreq


end A262954
