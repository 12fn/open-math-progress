import Fees
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {α β : Type} [DecidableEq β] {p : β} {P : α → ℕ → Finset β} {w : β → ℕ} {S T : Finset α}
variable {n j k d B : ℕ}

noncomputable def layerFee (P : α → ℕ → Finset β) (w : β → ℕ) (S : Finset α) (j : ℕ) : ℕ :=
  ∑ p ∈ S.biUnion (fun i => P i j), w p

noncomputable def totalFee (P : α → ℕ → Finset β) (w : β → ℕ) (S : Finset α) (n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range n, layerFee P w S j

lemma layerFee_mono (h : T ⊆ S) (P : α → ℕ → Finset β) (w : β → ℕ) (j : ℕ) :
    layerFee P w T j ≤ layerFee P w S j := by
  exact Finset.sum_le_sum_of_subset (fun _ hx => by
      obtain ⟨x,hx,he⟩ := Finset.mem_biUnion.mp hx
      exact Finset.mem_biUnion.mpr ⟨x,h hx,he⟩)

lemma layerFee_save (h : T ⊆ S) (hp : ∃ i ∈ S, p ∈ P i j)
    (ht : ∀ i ∈ T, p ∉ P i j) (w : β → ℕ) :
    w p + layerFee P w T j ≤ layerFee P w S j := by
  have hnot : p ∉ T.biUnion (fun i => P i j) := by
    rintro he
    obtain ⟨i,hi,he⟩ := Finset.mem_biUnion.mp he
    exact ht i hi he
  unfold layerFee
  rw [← Finset.sum_insert hnot]
  exact Finset.sum_le_sum_of_subset (Finset.insert_subset (Finset.mem_biUnion.mpr hp)
    (fun _ hx => by
      obtain ⟨x,hx,he⟩ := Finset.mem_biUnion.mp hx
      exact Finset.mem_biUnion.mpr ⟨x,h hx,he⟩))

lemma totalFee_save (h : T ⊆ S) (hj : j < n) (hp : ∃ i ∈ S, p ∈ P i j)
    (ht : ∀ i ∈ T, p ∉ P i j) (w : β → ℕ) :
    w p + totalFee P w T n ≤ totalFee P w S n := by
  have hmem := Finset.mem_range.mpr hj
  unfold totalFee
  rw [← Finset.add_sum_erase _ _ hmem,← Finset.add_sum_erase _ (layerFee P w S) hmem,
    ← add_assoc]
  exact Nat.add_le_add (layerFee_save h hp ht w)
    (Finset.sum_le_sum (fun j _ => layerFee_mono h P w j))

lemma totalFee_le (h : ∀ j < n, layerFee P w S j ≤ B) : totalFee P w S n ≤ n*B := by
  simpa [totalFee] using (Finset.sum_le_sum (s := Finset.range n)
    (fun j hj => h j (Finset.mem_range.mp hj)))

lemma prune_features (h : (d+1)*totalFee P w S n < S.card) :
    ∃ T ⊆ S, S.card - (d+1)*totalFee P w S n ≤ T.card ∧
      ∀ i ∈ T, ∀ j < n, ∀ p ∈ P i j, d*w p < (T.filter fun x => p ∈ P x j).card := by
  classical
  let score (T : Finset α) := T.card - (d+1)*totalFee P w T n
  obtain ⟨T,ht,hmax⟩ := Finset.exists_max_image S.powerset score
    ⟨S,Finset.mem_powerset.mpr (Finset.Subset.refl _)⟩
  have htop := hmax S (Finset.mem_powerset.mpr (Finset.Subset.refl _))
  have hpos : 0 < score T := (Nat.sub_pos_of_lt h).trans_le htop
  refine ⟨T,Finset.mem_powerset.mp ht,htop.trans (Nat.sub_le _ _),fun i hi j hj p hp => ?_⟩
  let U := T.filter (fun x => ¬p ∈ P x j)
  have hu : U ⊆ T := Finset.filter_subset _ _
  have ht' : U ⊆ S := hu.trans (Finset.mem_powerset.mp ht)
  have hm := hmax U (Finset.mem_powerset.mpr ht')
  have hs := totalFee_save hu hj (show ∃ x ∈ T, p ∈ P x j from ⟨i,hi,hp⟩)
    (fun x hx => (Finset.mem_filter.mp hx).2) w
  have hsave := Nat.mul_le_mul_left (d+1) hs
  rw [mul_add,add_mul,one_mul] at hsave
  have hsum : (T.filter fun x => p ∈ P x j).card + U.card = T.card :=
    Finset.card_filter_add_card_filter_not (s := T) (fun x => p ∈ P x j)
  have hne : 0 < (T.filter fun x => p ∈ P x j).card :=
    Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,hp⟩⟩
  unfold score at hpos hm
  by_cases hzero : w p = 0
  · rwa [hzero,mul_zero]
  omega

#print axioms prune_features

