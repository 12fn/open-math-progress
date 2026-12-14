import MagFour
open Finset OMA.S_oeis_a268298
namespace A268298


lemma mag_asc {a b P : ℕ} (ha : 0 < a) (hab : a < b) (hb : 18*b^2 ≤ P) :
    mag P a < mag P b := by
  have h := single_le_sum (f:=mag P) (fun i _ => Nat.zero_le _) (show a ∈ Ico 1 b from mem_Ico.mpr ⟨ha,hab⟩)
  have h' := mag_total_four (by omega : 0 < b) hb
  omega

lemma mag_leader {α : Type*} [DecidableEq α] {P : ℕ} (S : Finset α)
    (z : α → ℕ) (w : α → ℤ) (hne : S.Nonempty) (hinj : Set.InjOn z ↑S)
    (hpos : ∀ i ∈ S, 0 < z i ∧ z i ≤ P ∧ 0 < |w i|)
    (hmag : ∀ i ∈ S, 18*(z i)^2 ≤ P → |w i| = (mag P (z i) : ℤ))
    (he : ∑ i ∈ S, w i = 0) :
    ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ P < 18*(max (z i) (z j))^2 ∧
      |w j| ≤ |w i| ∧ |w i| ≤ 2*P*|w j| := by
  obtain ⟨i,hi,hm⟩ := S.exists_max_image (fun i => |w i|) hne
  obtain ⟨hip,hiz,hwi⟩ := hpos i hi
  have hp : 0 < (P:ℤ) := by omega
  let T := (S.erase i).filter (fun j => 18*(max (z i) (z j))^2 ≤ P)
  have hsmall : 2*(∑ j ∈ T, |w j|) ≤ |w i| := by
    by_cases ht : 18*(z i)^2 ≤ P
    · have ht' (j : α) (hj : j ∈ T) : 18*(z j)^2 ≤ P :=
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (le_max_right _ _) _)).trans (mem_filter.mp hj).2
      have hs : T.image z ⊆ Ico 1 (z i) := by
        intro a ha
        obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
        obtain ⟨hji,hj'⟩ := mem_erase.mp (mem_filter.mp hj).1
        refine mem_Ico.mpr ⟨(hpos j hj').1,?_⟩
        by_contra! hn
        have h := mag_asc hip (hn.lt_of_ne (fun h => hji (hinj hi hj' h).symm)) (ht' j hj)
        have h' := hm j hj'
        rw [hmag i hi ht,hmag j hj' (ht' j hj)] at h'
        omega
      have h1 := sum_le_sum_of_subset_of_nonneg (f:=mag P) hs (fun _ _ _ => Nat.zero_le _)
      rw [sum_image (hinj.mono (show (T:Set α) ⊆ ↑S from fun _ h => mem_of_mem_erase (mem_filter.mp h).1))] at h1
      have h2 := mag_total_four hip ht
      rw [hmag i hi ht,sum_congr (s₂:=T) (g:=fun j => (mag P (z j):ℤ)) rfl
        (fun j hj => hmag j (mem_of_mem_erase (mem_filter.mp hj).1) (ht' j hj)),← Nat.cast_sum]
      omega
    have ht' : T=∅ := eq_empty_of_forall_notMem fun j hj => ht
      ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (le_max_left _ _) _)).trans (mem_filter.mp hj).2)
    rw [ht',sum_empty];omega
  by_contra! hn
  have hall (j : α) (hj : j ∈ S.erase i) :
      2*(P:ℤ)*|w j| ≤ 2*P*(if 18*(max (z i) (z j))^2 ≤ P then |w j| else 0) + (|w i|-1) := by
    obtain ⟨hne',hj'⟩ := mem_erase.mp hj
    split
    · omega
    next h =>
      have hh := hn i hi j hj' (Ne.symm hne') (by omega) (hm j hj')
      rw [mul_zero];omega
  have hcard : (↑(S.erase i).card:ℤ) ≤ P := by
    have h1 : (S.erase i).image z ⊆ Icc 1 P := by
      intro a ha
      obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
      have h := hpos j (mem_of_mem_erase hj)
      exact mem_Icc.mpr ⟨h.1,h.2.1⟩
    have h := card_le_card h1
    rw [card_image_of_injOn (hinj.mono (erase_subset i S)),Nat.card_Icc] at h
    omega
  have hsum := sum_le_sum hall
  rw [sum_add_distrib,← mul_sum,← mul_sum,← sum_filter,sum_const,nsmul_eq_mul] at hsum
  have ha := abs_sum_le_sum_abs w (S.erase i)
  have hh := sum_erase_add S w hi
  rw [he] at hh
  rw [eq_neg_of_add_eq_zero_left hh,abs_neg] at ha
  change 2*(P:ℤ)*_ ≤ 2*P*(∑ j ∈ T,|w j|) + _ at hsum
  nlinarith [mul_le_mul_of_nonneg_left hsmall hp.le,mul_le_mul_of_nonneg_left ha hp.le,
    mul_le_mul_of_nonneg_right hcard (show 0 ≤ |w i|-1 by omega)]

