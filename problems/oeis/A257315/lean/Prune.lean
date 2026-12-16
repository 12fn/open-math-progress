import Fallen
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {α : Type} {P : α → ℕ → ℕ} {w : ℕ → ℕ} {S T : Finset α}
variable {n p j k d B : ℕ}

noncomputable def col (P : α → ℕ → ℕ) (w : ℕ → ℕ) (S : Finset α) (j : ℕ) : ℕ :=
  ∑ p ∈ S.image (fun i => P i j), w p

noncomputable def bill (P : α → ℕ → ℕ) (w : ℕ → ℕ) (S : Finset α) (n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range n, col P w S j

lemma col_mono (h : T ⊆ S) (P : α → ℕ → ℕ) (w : ℕ → ℕ) (j : ℕ) :
    col P w T j ≤ col P w S j := by
  exact Finset.sum_le_sum_of_subset (Finset.image_subset_image h)

lemma col_save (h : T ⊆ S) (hp : ∃ i ∈ S, P i j = p)
    (ht : ∀ i ∈ T, P i j ≠ p) (w : ℕ → ℕ) :
    w p + col P w T j ≤ col P w S j := by
  have hnot : p ∉ T.image (fun i => P i j) := by
    rintro he
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp he
    exact ht i hi he
  unfold col
  rw [← Finset.sum_insert hnot]
  exact Finset.sum_le_sum_of_subset (Finset.insert_subset (Finset.mem_image.mpr hp)
    (Finset.image_subset_image h))

lemma bill_save (h : T ⊆ S) (hj : j < n) (hp : ∃ i ∈ S, P i j = p)
    (ht : ∀ i ∈ T, P i j ≠ p) (w : ℕ → ℕ) :
    w p + bill P w T n ≤ bill P w S n := by
  have hmem := Finset.mem_range.mpr hj
  unfold bill
  rw [← Finset.add_sum_erase _ _ hmem,← Finset.add_sum_erase _ (col P w S) hmem,
    ← add_assoc]
  exact Nat.add_le_add (col_save h hp ht w)
    (Finset.sum_le_sum (fun j _ => col_mono h P w j))

lemma bill_le (h : ∀ j < n, col P w S j ≤ B) : bill P w S n ≤ n*B := by
  simpa [bill] using (Finset.sum_le_sum (s := Finset.range n)
    (fun j hj => h j (Finset.mem_range.mp hj)))

lemma prune (h : (d+1)*bill P w S n < S.card) :
    ∃ T ⊆ S, S.card - (d+1)*bill P w S n ≤ T.card ∧
      ∀ i ∈ T, ∀ j < n, d*w (P i j) < (T.filter fun x => P x j = P i j).card := by
  classical
  let score (T : Finset α) := T.card - (d+1)*bill P w T n
  obtain ⟨T,ht,hmax⟩ := Finset.exists_max_image S.powerset score
    ⟨S,Finset.mem_powerset.mpr (Finset.Subset.refl _)⟩
  have htop := hmax S (Finset.mem_powerset.mpr (Finset.Subset.refl _))
  have hpos : 0 < score T := (Nat.sub_pos_of_lt h).trans_le htop
  refine ⟨T,Finset.mem_powerset.mp ht,htop.trans (Nat.sub_le _ _),fun i hi j hj => ?_⟩
  let U := T.filter (fun x => ¬P x j = P i j)
  have hu : U ⊆ T := Finset.filter_subset _ _
  have ht' : U ⊆ S := hu.trans (Finset.mem_powerset.mp ht)
  have hm := hmax U (Finset.mem_powerset.mpr ht')
  have hs := bill_save hu hj (show ∃ x ∈ T, P x j = P i j from ⟨i,hi,rfl⟩)
    (fun x hx => (Finset.mem_filter.mp hx).2) w
  have hsave := Nat.mul_le_mul_left (d+1) hs
  rw [mul_add,add_mul,one_mul] at hsave
  have hsum : (T.filter fun x => P x j = P i j).card + U.card = T.card :=
    Finset.card_filter_add_card_filter_not (s := T) (fun x => P x j = P i j)
  have hne : 0 < (T.filter fun x => P x j = P i j).card :=
    Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,rfl⟩⟩
  unfold score at hpos hm
  by_cases hzero : w (P i j) = 0
  · rwa [hzero,mul_zero]
  omega

#print axioms prune

