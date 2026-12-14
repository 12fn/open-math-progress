import D97
namespace A239428.Explicit
open OMA.S_oeis_a239428 Sharp Chebyshev Finset
open Real (log)
open scoped Classical
noncomputable section
variable {n m t : ℕ}


open Scale

def bonus (m : ℕ) := 32+2^(m/2-13)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3000000 in
theorem check_bonus : ∀ i : Fin 173,
    let m := i.val+27
    (∀ j : Fin 7, table m j.val ≤ table m (j.val+1)) ∧
    (bonus m + 2)*9^(m+1) < area (table m) 7*4^(m+1) := by
  decide +kernel

theorem bonus_mid (hn : 8389969 < n) (hl : 2^m ≤ n) (hu : n < 2^(m+1))
    (hm' : m < 200) :
    (bonus m + 2)*9^(m+1) < F n (m+1)*4^(m+1) := by
  rcases lt_or_ge m 27 with hm|hm
  · have ht : 349933 ≤ (good 0 (n/2)).card := by
      apply Batch.stage4096849.2.trans
      exact card_le_card (filter_subset_filter _ (Ioc_subset_Ioc_right (by omega)))
    have hh : ∀ j : Fin 27, (bonus j.val + 2)*9^(j.val+1) < 349933^2*4^(j.val+1) := by
      decide +kernel
    exact (hh ⟨m,hm⟩).trans_le (Nat.mul_le_mul_right _
      ((Nat.pow_le_pow_left ht 2).trans (top_sum hu)))
  have hh := check_bonus ⟨m-27,by omega⟩
  dsimp only at hh
  rw [Nat.sub_add_cancel hm] at hh
  have he : 8*2^(m-3)=2^m := by
    rw [show 8=2^3 by decide,← pow_add,Nat.add_sub_of_le (by omega)]
  have hr := rectangles (r:=table m) (by simp [table])
    (fun j hj => hh.1 ⟨j,hj⟩) (fun _ hj => table_bound hm hj) (le_refl 7)
  exact hh.2.trans_le (Nat.mul_le_mul_right _ (region_bound hr (he.le.trans hl) hu))

theorem bonus_compare (j : ℕ) (h : 200 ≤ j) : 4096*j^4*27^j ≤ 32^j := by
  induction j, h using Nat.le_induction with
  | base => decide +kernel
  | succ j hj ih =>
    have hs : 27*(j+1)^4 ≤ 32*j^4 := by
      obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hj
      ring_nf
      gcongr <;> norm_num
    calc
      _ = 4096*(27*(j+1)^4)*27^j := by rw [pow_succ 27];ring
      _ ≤ 4096*(32*j^4)*27^j := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hs)
      _ = (4096*j^4*27^j)*32 := by ring
      _ ≤ _ := by rw [pow_succ 32];exact Nat.mul_le_mul_right _ ih

end

end A239428.Explicit
