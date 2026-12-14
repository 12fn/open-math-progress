import R58
namespace A239428.Grid
open Finset

def solo (T : Finset Cell) (F : Cell → Finset ℕ) (i : Cell) :=
  F i \ (T.erase i).biUnion F

theorem solo_packing (T : Finset Cell) (F : Cell → Finset ℕ) :
    ∑ i ∈ T, (solo T F i).card ≤ (T.biUnion F).card := by
  have hd : Set.PairwiseDisjoint ↑T (solo T F) := by
    intro i hi j hj he
    rw [Function.onFun,disjoint_left]
    intro x hx h
    exact (mem_sdiff.mp hx).2 (mem_biUnion.mpr
      ⟨j,mem_erase.mpr ⟨Ne.symm he,hj⟩,(mem_sdiff.mp h).1⟩)
  rw [← card_biUnion hd]
  apply card_le_card
  intro x h
  obtain ⟨i,hi,h⟩ := mem_biUnion.mp h
  exact mem_biUnion.mpr ⟨i,hi,(mem_sdiff.mp h).1⟩

theorem solo_cover (T : Finset Cell) (F : Cell → Finset ℕ) (i : Cell) :
    (F i).card ≤ (solo T F i).card + ∑ j ∈ T.erase i, (F i ∩ F j).card := by
  have hc : F i ⊆ solo T F i ∪ (T.erase i).biUnion (fun j => F i ∩ F j) := by
    intro x hx
    by_cases he : x ∈ (T.erase i).biUnion F
    · obtain ⟨j,hj,h⟩ := mem_biUnion.mp he
      exact mem_union_right _ (mem_biUnion.mpr ⟨j,hj,mem_inter.mpr ⟨hx,h⟩⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hx,he⟩)
  exact (card_le_card hc).trans ((card_union_le ..).trans (Nat.add_le_add_left card_biUnion_le _))

noncomputable def charge (N : ℕ) (i j : Cell) :=
  2*err4 N + (if i.1 = j.1 then 2*err3 N else 0) + (if i.2 = j.2 then 2*err3 N else 0)

theorem charge_nonneg (N : ℕ) (i j : Cell) : 0 ≤ charge N i j := by
  have h₀ : 0 ≤ err3 N := Triple.error_nonneg ..
  have h₁ : 0 ≤ err4 N := by unfold err4 Four.error; positivity
  unfold charge
  split_ifs <;> positivity

theorem charge_sum {L R : Finset ℕ} {h : ℕ} (hl : L.card = h) (hr : R.card = h)
    {i : Cell} (hi : i ∈ L ×ˢ R) (N : ℕ) :
    ∑ j ∈ L ×ˢ R, charge N i j = (h:ℝ)^2*(2*err4 N)+4*h*err3 N := by
  obtain ⟨h₁,h₂⟩ := mem_product.mp hi
  simp only [charge,sum_add_distrib]
  rw [sum_const,card_product,nsmul_eq_mul,sum_product,sum_product]
  rw [sum_comm]
  simp [h₁,h₂,hl,hr]
  ring
end A239428.Grid
