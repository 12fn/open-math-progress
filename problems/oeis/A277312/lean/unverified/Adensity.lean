import Agap
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

open scoped Classical in
noncomputable def missed (a B j R : ℕ) : Finset ℕ :=
  (pool R).filter fun p => ¬ ∃ k < p^2, k - carmichael k = p ∧ Band a B j p k

lemma Negligible.subset {s t : ℕ → Finset ℕ} (h : Negligible t)
    (hs : ∀ᶠ R : ℕ in atTop, s R ⊆ t R) : Negligible s := by
  intro C hc
  filter_upwards [h C hc,hs,log_size_top.eventually (eventually_ge_atTop 0)] with R hh ht hl
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card ht))
    (mul_nonneg hc.le hl)).trans hh

lemma main_of_missed (a B j : ℕ) (h : ¬ Negligible (missed a B j)) :
    {n : ℕ | 1 ≤ n ∧ OMA.S_oeis_a277312.a n = prime n ^ 2}.Infinite := by
  classical
  by_contra hf
  rw [Set.not_infinite] at hf
  obtain ⟨N,hN⟩ := (hf.image prime).bddAbove
  obtain ⟨s,hs,ht⟩ := band_typical a B j (N+2)
  apply h
  apply hs.subset
  filter_upwards [ht] with R hr p hp
  obtain ⟨hm,hne⟩ := mem_filter.mp hp
  by_contra hpm
  obtain ⟨hlt,hpr,_,hk⟩ := hr p hm hpm
  have himg := index_of_clean hpr (by omega)
    (fun k h he => hne ⟨k,h,he,hk k h he⟩)
  have hu : p ≤ N := hN himg
  omega

#print axioms main_of_missed
