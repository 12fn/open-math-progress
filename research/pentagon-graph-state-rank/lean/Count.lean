import Masks
/-! Relate the uncovered rows to the common odd support and count scores. -/
noncomputable section
namespace Pentagon
open Finset
open scoped Classical

def zeros (v : Col → ℂ) := univ.filter (fun i => v i = 0)
def covered (F : Col → Term) (v : Col → ℂ) :=
  univ.filter (fun j => ∃ i ∈ zeros v, evenR F j i ≠ 0)
def supportL (l : Pair → ℂ) := univ.filter (fun j => l j ≠ 0)

variable {F : Col → Term} {v : Col → ℂ} {l : Pair → ℂ}
  (fac : ∀ j i, oddR F j i = l j * v i)

include fac in
theorem inside (i : Col) (hi : i ∈ zeros v) :
    score (F i) = 4 ∧ ∀ j k, evenR F j i ≠ 0 → evenR F k i ≠ 0 → j = k := by
  apply (local_bounds F i).1
  rw [card_eq_zero, eq_empty_iff_forall_notMem]
  intro j
  simp [active_iff, fac, (mem_filter.mp hi).2]

include fac in
theorem outside (i : Col) (hi : i ∉ zeros v) : active (F i) = supportL l := by
  have hvi : v i ≠ 0 := by simpa [zeros] using hi
  ext j
  simp [active_iff, supportL, fac, hvi]

include fac in
theorem cover_bound : (covered F v).card ≤ (zeros v).card := by
  have hh (j) (hj : j ∈ covered F v) : ∃ i ∈ zeros v, evenR F j i ≠ 0 :=
    (mem_filter.mp hj).2
  choose! f hf hn using hh
  apply card_le_card_of_injOn f
  · exact fun j hj => hf j hj
  · intro j hj k hk heq
    apply (inside fac (f j) (hf j hj)).2 j k (hn j hj)
    rw [heq]
    exact hn k hk

theorem vanish {j : Pair} (hj : j ∉ covered F v) (i : Col) (hi : v i = 0) :
    evenR F j i = 0 := by
  by_contra ne
  exact hj (mem_filter.mpr ⟨mem_univ _, i, mem_filter.mpr ⟨mem_univ _, hi⟩, ne⟩)

include fac in
theorem missed (h : Represents F ring5) {j k : Pair}
    (hj : j ∉ covered F v) (hk : k ∉ covered F v) (ne : j ≠ k) : l j = 0 := by
  have eq : l j • evenR F j = l k • evenR F k := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul]
    by_cases hi : v i = 0
    · rw [vanish hj i hi, vanish hk i hi, mul_zero, mul_zero]
    apply mul_right_cancel₀ hi
    have he := antipodes F j k i
    rw [fac, fac, ← mul_assoc, ← mul_assoc, mul_comm (evenR F j i),
      mul_comm (evenR F k i)] at he
    exact he
  have read := congrFun (congrArg (decode F) eq) j
  simpa [map_smul, read_even h, ne] using read

include fac in
theorem few (h : Represents F ring5) (small : (zeros v).card ≤ 2) :
    (supportL l).card ≤ (zeros v).card := by
  have hcov := cover_bound fac
  have ht := card_sdiff_add_card_eq_card (subset_univ (covered F v))
  have size : (univ : Finset Pair).card = 4 := by decide +kernel
  have two : 1 < (univ \ covered F v).card := by omega
  obtain ⟨a, ha, b, hb, ne⟩ := one_lt_card.mp two
  apply le_trans _ hcov
  apply card_le_card
  intro j hj
  by_contra hmiss
  apply (mem_filter.mp hj).2
  by_cases ja : j = a
  · exact missed fac h hmiss (mem_sdiff.mp hb).2 (ja.symm ▸ ne)
  · exact missed fac h hmiss (mem_sdiff.mp ha).2 ja

def total (F : Col → Term) := ∑ i, score (F i)

include fac in
theorem subtotal (m : ℕ) (lower : ∀ i, i ∉ zeros v → m ≤ score (F i)) :
    (zeros v).card * 4 + (univ \ zeros v).card * m ≤ total F := by
  unfold total
  rw [← sum_sdiff (subset_univ (zeros v)), add_comm (∑ _i ∈ univ \ zeros v, _)]
  apply Nat.add_le_add
  · calc
      _ = ∑ _i ∈ zeros v, (4 : ℕ) := by simp
      _ ≤ _ := sum_le_sum fun i hi => le_of_eq (inside fac i hi).1.symm
  · calc
      _ = ∑ _i ∈ univ \ zeros v, m := by simp
      _ ≤ _ := sum_le_sum fun i hi => lower i (mem_sdiff.mp hi).2

theorem demand (h : Represents F ring5) : 11 ≤ total F := by
  obtain ⟨v,l,fac⟩ := odd_line h
  have ht := card_sdiff_add_card_eq_card (subset_univ (zeros v))
  have size : (univ : Finset Col).card = 5 := by decide +kernel
  by_cases big : 3 ≤ (zeros v).card
  · have hs := subtotal fac 0 (fun _ _ => Nat.zero_le _)
    omega
  have fews := few fac h (by omega)
  by_cases two : (zeros v).card = 2
  · have hs := subtotal fac 1 (by
      intro i hi
      apply (local_bounds F i).2.2
      rw [outside fac i hi]
      omega)
    omega
  by_cases one : (zeros v).card = 1
  · have hs := subtotal fac 2 (by
      intro i hi
      apply (local_bounds F i).2.1
      rw [outside fac i hi]
      omega)
    omega
  have hs := subtotal fac 4 (by
    intro i hi
    refine le_of_eq ((local_bounds F i).1 ?_).1.symm
    rw [outside fac i hi]
    omega)
  omega

end Pentagon
