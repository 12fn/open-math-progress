import Pre109
namespace A239428.Scale
open OMA.S_oeis_a239428 Nat Finset
open Triple (order)

theorem factor_ratio211 (J : ℕ) (hJ : 41 ≤ J) :
    8192*J^4*211^J ≤ 400^J := by
  induction J, hJ using Nat.le_induction with
  | base => decide +kernel
  | succ J hJ ih =>
    have hs : 211*(J+1)^4 ≤ 400*J^4 := by
      obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hJ
      ring_nf
      gcongr <;> norm_num
    calc
      _ = 8192*(211*(J+1)^4)*211^J := by rw [pow_succ 211];ring
      _ ≤ 8192*(400*J^4)*211^J := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hs)
      _ = (8192*J^4*211^J)*400 := by ring
      _ ≤ _ := by rw [pow_succ 400]; exact Nat.mul_le_mul_right _ ih

set_option maxRecDepth 4096 in
theorem middle_ratio211 : ∀ i : Fin 16,
    2*211^(i.val+24+1) < (estimate (i.val+24))^2*100^(i.val+24+1) := by
  decide +kernel

theorem low_ratio211 {m n : ℕ} (hn : 1000001 < n) (hp : 2^m ≤ n) (hm : m < 40) :
    2*211^(m+1) < (good 0 (n/2)).card^2*100^(m+1) := by
  by_cases hl : m ≤ 23
  · have hs : 12168 ≤ (good 0 (n/2)).card := by
      apply head_lower.trans
      apply card_le_card
      exact filter_subset_filter _ (Ioc_subset_Ioc_right (by omega))
    have h : ∀ j : Fin 24, 2*211^(j.val+1) < 12168^2*100^(j.val+1) := by decide +kernel
    exact lt_of_lt_of_le (h ⟨m,by omega⟩)
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hs _))
  have h := middle_ratio211 ⟨m-24,by omega⟩
  dsimp only at h
  rw [Nat.sub_add_cancel (by omega : 24 ≤ m)] at h
  exact lt_of_lt_of_le h
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (estimate_lower (by omega) hp) _))

end A239428.Scale
