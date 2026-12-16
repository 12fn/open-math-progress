import D94
import D87
namespace A239428.Explicit
open OMA.S_oeis_a239428 Sharp Chebyshev Finset
open Real (log)
open scoped Classical
noncomputable section
variable {n m t : ℕ}


open Scale

theorem count_good {x : ℕ} (hx : 2^24 ≤ x) (hu : x ≤ 2^m) :
    mass m x ≤ (good 0 x).card := by
  have he := endpoint_ge hx
  have hl := endpoint_le x
  have hp := levels he hl
  have hc := Batch.stage8385361.2
  have hh := Batch.finish.1
  rw [hh] at hp
  have hπ : Nat.primeCounting 513516 ≤ 87300 := by
    have := pi_upper 513516 13
    omega
  rw [Batch.good_split (he.trans hl)]
  exact (mass_le hx hu).trans (by omega)

theorem table_bound (hm : 27 ≤ m) {j : ℕ} (hj : j ≤ 7) :
    table m j ≤ (good 0 (j*2^(m-3))).card := by
  unfold table
  split
  · exact Nat.zero_le _
  · have he : 8*2^(m-3)=2^m := by
      rw [show 8=2^3 by decide,← pow_add,Nat.add_sub_of_le (by omega)]
    apply count_good
    · apply le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 24 ≤ m-3))
      exact Nat.le_mul_of_pos_left _ (by omega)
    · rw [← he]
      exact Nat.mul_le_mul_right _ (by omega)

theorem middle (hm : 27 ≤ m) (hm' : m < 52) (hn : 2^m ≤ n) (hu : n < 2^(m+1)) :
    9*5^(m-1) < F n (m+1)*2^(m-1) := by
  have hh := check_table ⟨m-27,by omega⟩
  dsimp only at hh
  rw [Nat.sub_add_cancel hm] at hh
  have he : 8*2^(m-3)=2^m := by
    rw [show 8=2^3 by decide,← pow_add,Nat.add_sub_of_le (by omega)]
  have hr := rectangles (r:=table m) (by simp [table])
    (fun j hj => hh.1 ⟨j,hj⟩) (fun _ hj => table_bound hm hj) (le_refl 7)
  exact hh.2.trans_le (Nat.mul_le_mul_right _ (region_bound hr (he.le.trans hn) hu))

theorem low (hn : 8389969 < n) (hm : m < 27) (hu : n < 2^(m+1)) :
    9*5^(m-1) < F n (m+1)*2^(m-1) := by
  have ht : 349933 ≤ (good 0 (n/2)).card := by
    apply Batch.stage4096849.2.trans
    exact card_le_card (filter_subset_filter _ (Ioc_subset_Ioc_right (by omega)))
  have hh : ∀ j : Fin 27, 9*5^(j.val-1) < 349933^2*2^(j.val-1) := by decide +kernel
  exact (hh ⟨m,hm⟩).trans_le (Nat.mul_le_mul_right _
    ((Nat.pow_le_pow_left ht 2).trans (top_sum hu)))

end

end A239428.Explicit
