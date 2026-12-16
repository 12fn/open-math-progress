import ABcharge
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


lemma all_lossBounds :
    ∃ C : ℝ, ∀ R : ℕ, ∑ r ∈ range (R+1), lossBound r ≤ C+86*blockUnit R := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 lossBound_est
  refine ⟨∑ r ∈ range N, lossBound r, fun R => ?_⟩
  have h (r : ℕ) (_hr : r ∈ range (R+1)) :
      lossBound r ≤ (if r ∈ range N then lossBound r else 0) + 43*blockUnit r := by
    split
    · exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (blockUnit_nonneg _))
    rename_i he
    rw [zero_add]
    exact hN r (le_of_not_gt (mt mem_range.mpr he))
  refine (sum_le_sum h).trans ?_
  rw [sum_add_distrib,←sum_filter,←mul_sum]
  exact add_le_add (sum_le_sum_of_subset_of_nonneg (fun _ hr => (mem_filter.mp hr).2)
    (fun r _ _ => lossBound_nn r)) (by linarith only [blockUnit_sum R])

lemma all_shareLoss :
    ∃ C : ℝ, ∀ R : ℕ, ∀ S ⊆ Nat.primesLE (sizeR R / 2),
      ∑ p ∈ S, shareLoss (scale p) p ≤ C+86*blockUnit R := by
  obtain ⟨C,hC⟩ := all_lossBounds
  refine ⟨C,fun R S hS => le_trans ?_ (hC R)⟩
  have h (p : ℕ) (hp : p ∈ S) :
      shareLoss (scale p) p =
        ∑ r ∈ range (R+1), if scale p = r then shareLoss r p else 0 := by
    have hp' := (Nat.mem_primesLE.mp (hS hp)).1
    have hs : scale p ≤ R := Nat.find_min' (find_scale p) (by omega : 2*p ≤ sizeR R)
    exact (sum_ite_eq_of_mem _ _ (fun r => shareLoss r p) (mem_range.mpr (by omega))).symm
  rw [sum_congr rfl h,sum_comm]
  apply sum_le_sum
  intro r _
  rw [←sum_filter]
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => shareLoss_nn _ _)
  intro p hp
  obtain ⟨hs,he⟩ := mem_filter.mp hp
  have ha := scale_le p
  rw [he] at ha
  exact Nat.mem_primesLE.mpr ⟨by omega,(Nat.mem_primesLE.mp (hS hs)).2⟩
#print axioms all_shareLoss

end OMA.A277312
