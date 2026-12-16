import Diagonal
namespace A270706.Pocket
open Finset Real Filter Smooth Average
noncomputable section
open scoped Classical

def power (D X B : ℕ) : ℝ :=
  4 * (X*(1+log (6*D:ℝ)+X*((1+12*penalty B)/B)))

lemma power_pos {D : ℕ} (hd : 0 < D) (X : ℕ) {B : ℕ} (hb : 2 ≤ B) : 0 ≤ power D X B := by
  have h := log_nonneg (show (1:ℝ) ≤ 6*D by exact_mod_cast (show 1 ≤ 6*D by omega))
  have := penalty_pos hb
  unfold power
  positivity

structure Scope (B X : ℕ) : Prop where
  hb : 2 ≤ B
  hB : Slow B
  hX : Flat X
  hl : B^2 ≤ X
  hx : 128 ≤ X

lemma power_bound {D d X B j : ℕ} (hd : d ∈ mid D) (hb : 0 < B) (hj : j ≤ X) (h : Scope B X) (Y : ℕ) :
    ∑ w ∈ band 1 B d, ‖coeff 1 d j 1 Y w‖^2 ≤ power D X B := by
  have hd' : d < 6*D := (mem_Ico.mp hd).2
  have hd0 : 0 < d := by have := (mem_Ico.mp hd).1;omega
  have hk : 2 ≤ 6*D := by omega
  let s := (denoms 1 d).filter (B < ·)
  let v := s.filter fun q => ¬2 ∣ q
  have hs : s ⊆ Icc (B+1) d := fun _ hq => mem_Icc.mpr
    ⟨(mem_filter.mp hq).2,(mem_den.mp (mem_filter.mp hq).1).1.2⟩
  have hv : v ⊆ Icc (B+1) d := (filter_subset ..).trans hs
  have ho : ∀ q ∈ v, ¬ 2 ∣ q := fun _ hq => (mem_filter.mp hq).2
  rw [band,sum_sigma]
  have h0 : ∑ q ∈ s, ∑ i ∈ nums q, ‖coeff 1 d j 1 Y ⟨q,i⟩‖^2 =
      ∑ q ∈ v, ∑ i ∈ nums q, ‖coeff 1 d j 1 Y ⟨q,i⟩‖^2 := by
    symm
    apply sum_subset (filter_subset ..)
    intro q hq h
    exact even_zero (by_contradiction fun e => h (mem_filter.mpr ⟨hq,e⟩)) d j Y
  rw [h0]
  apply (sum_le_sum (s := v) (fun q hq => energy_q
    (hb.trans (mem_Icc.mp (hv hq)).1) (mem_Icc.mp (hv hq)).2 j Y)).trans
  rw [←mul_sum,sum_comm]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (sum_le_sum (s := range j) fun _ hi => column_total h.hb h.hB h.hX h.hl h.hx hj v hv ho hi).trans
  rw [sum_const,card_range,nsmul_eq_mul]
  have hp := penalty_pos h.hb
  have hl := log_nonneg (show (1:ℝ) ≤ d by exact_mod_cast hd0)
  have hh : log d ≤ log (6*D:ℝ) := log_le_log (by positivity) (by exact_mod_cast hd'.le)
  gcongr

end
end A270706.Pocket
