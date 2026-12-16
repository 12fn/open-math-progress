import Hgap
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


noncomputable def narrowTests (ε : ℝ) (p : ℕ) :=
  (successful p).filter fun u =>
    let L := Real.log (Real.log p)
    |(Real.log p - Real.log (u*partner p u-p:ℕ)) - L*Real.log L| ≤ ε*L*Real.log L

theorem narrow_count {ε : ℝ} (he : 0 < ε) :
    Regular fun _ p => (belowSquare p).Nonempty →
      (Real.log 2 - ε) * Real.log (Real.log p) ≤ Real.log ((narrowTests ε p).card + 1 : ℝ) := by
  refine ((gap_normal he).and (inverse_order he)).imp_all ?_
  intro R p _ _ hh hn
  have heq : narrowTests ε p = successful p := by
    apply filter_true_of_mem
    intro u hu
    obtain ⟨_,_,hk,hkp⟩ := success_sound hu
    exact hh.1 _ hk hkp
  rw [heq]
  have h1 := (abs_le.mp (hh.2 hn)).1
  linarith only [h1]

theorem main_of_narrow {ε : ℝ} (he : 0 < ε)
    (h : ¬ Summable (weightOn fun p => Real.log ((narrowTests ε p).card + 1 : ℝ) <
      (Real.log 2 - ε) * Real.log (Real.log p))) :
    {n : ℕ | 1 ≤ n ∧ a n = prime n ^ 2}.Infinite := by
  by_contra hf
  rw [Set.not_infinite] at hf
  obtain ⟨N,hN⟩ := witness_if_finite hf
  obtain ⟨p,hpr,hh,hc,ha⟩ := ((narrow_count he).and (band_regular 0 0 0 N)).pick h
  obtain ⟨k,hk,he⟩ := hN p ha.1 hpr
  exact hh.not_ge (hc ⟨k,mem_filter.mpr ⟨mem_range.mpr hk,he⟩⟩)
#print axioms main_of_narrow

end OMA.A277312
