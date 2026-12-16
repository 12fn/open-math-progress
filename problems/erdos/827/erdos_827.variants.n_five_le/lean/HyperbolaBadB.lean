import HyperbolaFive

open EuclideanGeometry Finset HyperbolaBarrier HyperbolaFive
open CircumradiusBarrier (OnCircleOfRadius pt)
open scoped Classical
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
namespace HyperbolaBadB
noncomputable section

def pair (i : Fin 5) : Finset ℝ² := {point (i.val+2),point (-(i.val+2))}

lemma pair_card (i : Fin 5) : (pair i).card = 2 := by
  fin_cases i <;> norm_num [pair,point,pt]

lemma pair_union_card {i j : Fin 5} (hne : i ≠ j) : (pair i ∪ pair j).card = 4 := by
  fin_cases i <;> fin_cases j
  all_goals first | exact (hne rfl).elim | norm_num [pair,point,pt]

lemma pair_subset (i : Fin 5) : pair i ⊆ X := by
  fin_cases i
  all_goals intro p hp
  all_goals simp only [pair,mem_insert,mem_singleton] at hp
  all_goals rcases hp with rfl | rfl
  · exact mem_image.mpr ⟨5,by simp,by norm_num [indexed,param,paramZ,Fin.ext_iff]⟩
  · exact mem_image.mpr ⟨0,by simp,by norm_num [indexed,param,paramZ,Fin.ext_iff]⟩
  · exact mem_image.mpr ⟨6,by simp,by norm_num [indexed,param,paramZ,Fin.ext_iff]⟩
  · exact mem_image.mpr ⟨1,by simp,by norm_num [indexed,param,paramZ,Fin.ext_iff]⟩
  · exact mem_image.mpr ⟨7,by simp,by norm_num [indexed,param,paramZ,Fin.ext_iff]⟩
  · exact mem_image.mpr ⟨2,by simp,by norm_num [indexed,param,paramZ,Fin.ext_iff]⟩
  · exact mem_image.mpr ⟨8,by simp,by norm_num [indexed,param,paramZ,Fin.ext_iff]⟩
  · exact mem_image.mpr ⟨3,by simp,by norm_num [indexed,param,paramZ,Fin.ext_iff]⟩
  · exact mem_image.mpr ⟨9,by simp,by norm_num [indexed,param,paramZ,Fin.ext_iff]⟩
  · exact mem_image.mpr ⟨4,by simp,by norm_num [indexed,param,paramZ,Fin.ext_iff]⟩

def extensions (i : Fin 5) : Finset (Finset ℝ²) :=
  (X.powersetCard 5).filter (pair i ⊆ ·)

lemma extensions_card (i : Fin 5) : (extensions i).card = 6545 := by
  rw [extensions,card_filter_powersetCard_subset (pair i) X 5 (pair_subset i)
    (by rw [pair_card]; omega),X_card,pair_card]
  decide

lemma extensions_inter_card {i j : Fin 5} (hne : i ≠ j) :
    (extensions i ∩ extensions j).card = 33 := by
  have hEq : extensions i ∩ extensions j =
      (X.powersetCard 5).filter (pair i ∪ pair j ⊆ ·) := by
    ext Y
    simp only [extensions,mem_inter,mem_filter,union_subset_iff]
    tauto
  rw [hEq,card_filter_powersetCard_subset (pair i ∪ pair j) X 5
    (union_subset (pair_subset i) (pair_subset j))
    (by rw [pair_union_card hne]; omega),X_card,pair_union_card hne]
  decide

lemma inter_union_le {β : Type*} [DecidableEq β] (A B C : Finset β) :
    ((A ∪ B) ∩ C).card ≤ (A ∩ C).card + (B ∩ C).card := by
  rw [union_inter_distrib_right]
  exact card_union_le _ _

lemma five_union_lower {β : Type*} [DecidableEq β] (A : Fin 5 → Finset β)
    (hc : ∀ i, (A i).card = 6545)
    (hi : ∀ i j, i ≠ j → (A i ∩ A j).card ≤ 33) :
    32395 ≤ ((((A 0 ∪ A 1) ∪ A 2) ∪ A 3) ∪ A 4).card := by
  have h01 := card_union_add_card_inter (A 0) (A 1)
  have h012 := card_union_add_card_inter (A 0 ∪ A 1) (A 2)
  have h0123 := card_union_add_card_inter ((A 0 ∪ A 1) ∪ A 2) (A 3)
  have h01234 := card_union_add_card_inter (((A 0 ∪ A 1) ∪ A 2) ∪ A 3) (A 4)
  have hI2 := inter_union_le (A 0) (A 1) (A 2)
  have hI30 := inter_union_le (A 0) (A 1) (A 3)
  have hI3 := inter_union_le (A 0 ∪ A 1) (A 2) (A 3)
  have hI40 := inter_union_le (A 0) (A 1) (A 4)
  have hI41 := inter_union_le (A 0 ∪ A 1) (A 2) (A 4)
  have hI4 := inter_union_le ((A 0 ∪ A 1) ∪ A 2) (A 3) (A 4)
  have h02 := hi 0 2 (by decide)
  have h03 := hi 0 3 (by decide)
  have h04 := hi 0 4 (by decide)
  have h12 := hi 1 2 (by decide)
  have h13 := hi 1 3 (by decide)
  have h14 := hi 1 4 (by decide)
  have h23 := hi 2 3 (by decide)
  have h24 := hi 2 4 (by decide)
  have h34 := hi 3 4 (by decide)
  have h01' := hi 0 1 (by decide)
  have hc0 := hc 0
  have hc1 := hc 1
  have hc2 := hc 2
  have hc3 := hc 3
  have hc4 := hc 4
  omega

def badB : Finset (Finset ℝ²) :=
  (X.powersetCard 5).filter fun Y => ∃ T ∈ Y.powersetCard 3, ∃ U ∈ Y.powersetCard 3,
    T ≠ U ∧ (T ∩ U).card = 2 ∧ ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r

lemma inter_two {D T U : Finset ℝ²} (hD : D.card = 4)
    (hT : T ⊆ D) (hU : U ⊆ D) (hcT : T.card = 3) (hcU : U.card = 3)
    (hne : T ≠ U) : (T ∩ U).card = 2 := by
  have hunion : (T ∪ U).card ≤ 4 := by
    simpa [hD] using card_le_card (union_subset hT hU)
  have hsum := card_union_add_card_inter T U
  have hinter : (T ∩ U).card ≤ 3 := by simpa [hcT] using card_le_card (inter_subset_left : T ∩ U ⊆ T)
  have hnot : (T ∩ U).card ≠ 3 := by
    intro h
    have heq : T ∩ U = T := eq_of_subset_of_card_le inter_subset_left (by omega)
    have hsub : T ⊆ U := by rwa [inter_eq_left] at heq
    exact hne (eq_of_subset_of_card_le hsub (by omega))
  omega

lemma extensions_subset_badB (i : Fin 5) : extensions i ⊆ badB := by
  intro Y hY
  obtain ⟨hY,hPair⟩ := mem_filter.mp hY
  have hy := mem_powersetCard.mp hY
  obtain ⟨D,hPD,hDY,hD4⟩ := exists_subsuperset_card_eq hPair
    (by rw [pair_card]; omega : (pair i).card ≤ 4) (by omega : 4 ≤ Y.card)
  have hd : D ∈ X.powersetCard 4 := mem_powersetCard.mpr ⟨hDY.trans hy.1,hD4⟩
  have hdBad := pair_forces_bad4 (by have := i.isLt; positivity : (i.val:ℝ)+2 ≠ 0) hd hPD
  obtain ⟨_,T,hT,U,hU,hne,r,hr,hr'⟩ := mem_filter.mp hdBad
  have ht := mem_powersetCard.mp hT
  have hu := mem_powersetCard.mp hU
  apply mem_filter.mpr
  exact ⟨hY,T,mem_powersetCard.mpr ⟨ht.1.trans hDY,ht.2⟩,
    U,mem_powersetCard.mpr ⟨hu.1.trans hDY,hu.2⟩,hne,
    inter_two hD4 ht.1 hu.1 ht.2 hu.2 hne,r,hr,hr'⟩

lemma badB_lower : 32395 ≤ badB.card := by
  have h := five_union_lower extensions extensions_card
    (fun i j hij => le_of_eq (extensions_inter_card hij))
  have hs : ((((extensions 0 ∪ extensions 1) ∪ extensions 2) ∪ extensions 3) ∪ extensions 4) ⊆ badB :=
    union_subset (union_subset (union_subset (union_subset (extensions_subset_badB 0)
      (extensions_subset_badB 1)) (extensions_subset_badB 2)) (extensions_subset_badB 3))
      (extensions_subset_badB 4)
  exact h.trans (card_le_card hs)

#print axioms badB_lower
end
end HyperbolaBadB
