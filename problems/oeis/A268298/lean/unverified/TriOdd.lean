import DySeven
open Finset OMA.S_oeis_a268298
namespace A268298


lemma even_anti {M : ℕ} (hs : ¬IsSquare M) : Even M.divisorsAntidiagonal.card := by
  let S := M.divisorsAntidiagonal
  change Even S.card
  let p : ℕ × ℕ → Prop := fun z => z.1 < z.2
  have flip (z : ℕ × ℕ) (hz : z ∈ S) : z.swap ∈ S ∧ z.1≠z.2 := by
    obtain ⟨h1,h2⟩ := Nat.mem_divisorsAntidiagonal.mp hz
    refine ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨(mul_comm _ _).trans h1,h2⟩,?_⟩
    intro h
    rw [h] at h1
    exact hs ⟨_,h1.symm⟩
  have h : (S.filter p).card = (S.filter (fun z => ¬p z)).card := by
    refine card_bij' (fun z _ => z.swap) (fun z _ => z.swap) ?_ ?_ ?_ ?_
    · intro z hz
      obtain ⟨h1,h2⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨(flip z h1).1,not_lt.mpr (le_of_lt h2)⟩
    · intro z hz
      obtain ⟨h1,h2⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨(flip z h1).1,lt_of_le_of_ne (le_of_not_gt h2) (flip z h1).2.symm⟩
    · intros;rfl
    · intros;rfl
  rw [← card_filter_add_card_filter_not (s:=S) p,h]
  exact ⟨_,rfl⟩

lemma odd_zero_reduce {α : Type*} [DecidableEq α] (w : α → ℤ) (S : Finset α)
    (hs : Odd S.card) (he : ∑ z ∈ S, w z=0) :
    ∃ T ⊆ S, Odd T.card ∧ ∑ z ∈ T, w z=0 ∧ ∀ i ∈ T, ∀ j ∈ T, i≠j → w i+w j≠0 := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : ∀ i ∈ S, ∀ j ∈ S, i≠j → w i+w j≠0
    · exact ⟨S,Subset.rfl,hs,he,h⟩
    push Not at h
    obtain ⟨i,hi,j,hj,hij,hij'⟩ := h
    have hj' := mem_erase.mpr ⟨Ne.symm hij,hj⟩
    have hodd : Odd ((S.erase i).erase j).card := by
      rw [card_erase_of_mem hj',card_erase_of_mem hi,Nat.odd_iff]
      rw [Nat.odd_iff] at hs
      have h1 := card_pos.mpr (show (S.erase i).Nonempty from ⟨j,hj'⟩)
      rw [card_erase_of_mem hi] at h1
      omega
    rw [← sum_erase_add _ _ hi,← sum_erase_add _ _ hj'] at he
    have hsub := Finset.ssubset_of_ssubset_of_subset (erase_ssubset hj') (erase_subset i S)
    obtain ⟨T,hT,hh⟩ := ih _ hsub hodd (by omega)
    exact ⟨T,Subset.trans hT hsub.1,hh⟩

