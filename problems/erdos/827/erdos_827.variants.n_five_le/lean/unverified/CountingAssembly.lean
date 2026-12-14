import Mathlib.Tactic
import Mathlib.Data.Finset.Powerset

open Finset
open scoped Classical
namespace CircumradiusCount
variable {α : Type*} [DecidableEq α]

noncomputable def badA (X : Finset α) (R : Finset α → Finset α → Prop) : Finset (Finset α) :=
  (X.powersetCard 5).filter fun Y =>
    ∃ T ∈ Y.powersetCard 3, ∃ U ∈ Y.powersetCard 3,
      T ≠ U ∧ (T ∩ U).card = 1 ∧ R T U

noncomputable def bad4 (X : Finset α) (R : Finset α → Finset α → Prop) : Finset (Finset α) :=
  (X.powersetCard 4).filter fun D =>
    ∃ T ∈ D.powersetCard 3, ∃ U ∈ D.powersetCard 3, T ≠ U ∧ R T U

noncomputable def shadow (X : Finset α) (R : Finset α → Finset α → Prop) : Finset (Finset α) :=
  (bad4 X R).biUnion fun D => (X.powersetCard 5).filter (D ⊆ ·)

lemma shadow_le (X : Finset α) (hX : X.card = 37) (R : Finset α → Finset α → Prop) :
    (shadow X R).card ≤ 33 * (bad4 X R).card := by
  apply (card_biUnion_le).trans
  have hone (D : Finset α) (hD : D ∈ bad4 X R) :
      ((X.powersetCard 5).filter (D ⊆ ·)).card = 33 := by
    have hd := mem_powersetCard.mp (mem_filter.mp hD).1
    rw [card_filter_powersetCard_subset D X 5 hd.1 (by omega),hX,hd.2]
    decide
  calc
    ∑ D ∈ bad4 X R, ((X.powersetCard 5).filter (D ⊆ ·)).card =
        ∑ D ∈ bad4 X R, 33 := sum_congr rfl hone
    _ ≤ 33 * (bad4 X R).card := by simp [Nat.mul_comm]

lemma intersection_cases {Y T U : Finset α} (hY : Y.card = 5)
    (hTY : T ⊆ Y) (hUY : U ⊆ Y) (hT : T.card = 3) (hU : U.card = 3)
    (hne : T ≠ U) : (T ∩ U).card = 1 ∨ (T ∩ U).card = 2 := by
  have hUnion : (T ∪ U).card ≤ 5 := by
    simpa [hY] using card_le_card (union_subset hTY hUY)
  have hSum := card_union_add_card_inter T U
  have hInter : (T ∩ U).card ≤ 3 := by
    simpa [hT] using card_le_card (inter_subset_left : T ∩ U ⊆ T)
  have hNotThree : (T ∩ U).card ≠ 3 := by
    intro hh
    have heq : T ∩ U = T := eq_of_subset_of_card_le inter_subset_left (by omega)
    have hsub : T ⊆ U := by rwa [inter_eq_left] at heq
    exact hne (eq_of_subset_of_card_le hsub (by omega))
  omega

lemma bad_cover {X Y : Finset α} {R : Finset α → Finset α → Prop}
    (hY : Y ∈ X.powersetCard 5)
    (hbad : ∃ T ∈ Y.powersetCard 3, ∃ U ∈ Y.powersetCard 3, T ≠ U ∧ R T U) :
    Y ∈ badA X R ∪ shadow X R := by
  obtain ⟨T,hT,U,hU,hne,hR⟩ := hbad
  have hy := mem_powersetCard.mp hY
  have ht := mem_powersetCard.mp hT
  have hu := mem_powersetCard.mp hU
  rcases intersection_cases hy.2 ht.1 hu.1 ht.2 hu.2 hne with hOne | hTwo
  · exact mem_union_left _ (mem_filter.mpr ⟨hY,T,hT,U,hU,hne,hOne,hR⟩)
  · apply mem_union_right
    apply mem_biUnion.mpr
    have hUnion : (T ∪ U).card = 4 := by
      have := card_union_add_card_inter T U
      omega
    refine ⟨T ∪ U,?_,mem_filter.mpr ⟨hY,union_subset ht.1 hu.1⟩⟩
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨(union_subset ht.1 hu.1).trans hy.1,hUnion⟩,T,?_,U,?_,hne,hR⟩
    · exact mem_powersetCard.mpr ⟨subset_union_left,ht.2⟩
    · exact mem_powersetCard.mpr ⟨subset_union_right,hu.2⟩

lemma rainbow_of_bounds (X : Finset α) (hX : X.card = 37)
    (R : Finset α → Finset α → Prop)
    (hA : (badA X R).card ≤ 407925) (h4 : (bad4 X R).card ≤ 847) :
    ∃ Y ⊆ X, Y.card = 5 ∧
      ∀ T ∈ Y.powersetCard 3, ∀ U ∈ Y.powersetCard 3, T ≠ U → ¬ R T U := by
  by_contra h
  have hc : X.powersetCard 5 ⊆ badA X R ∪ shadow X R := by
    intro Y hY
    apply bad_cover hY
    by_contra hh
    apply h
    have hy := mem_powersetCard.mp hY
    refine ⟨Y,hy.1,hy.2,?_⟩
    intro T hT U hU hne hR
    exact hh ⟨T,hT,U,hU,hne,hR⟩
  have hCard : (X.powersetCard 5).card = 435897 := by
    rw [card_powersetCard,hX]
    decide
  have h1 := card_le_card hc
  have h2 := card_union_le (badA X R) (shadow X R)
  have h3 := shadow_le X hX R
  rw [hCard] at h1
  omega

#print axioms rainbow_of_bounds
end CircumradiusCount
