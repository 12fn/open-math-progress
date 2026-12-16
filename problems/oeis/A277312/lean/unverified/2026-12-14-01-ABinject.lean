import ABsingle
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


noncomputable def mangoldtTotal (X : ℕ) :=
  ∑ k ∈ cyclicInputs X, mangoldtWeight k

lemma witness_injection (X : ℕ) (S : Finset ℕ)
    (h : ∀ p ∈ S, ∃ k ∈ cyclicInputs X, p.Prime ∧ k < p^2 ∧ gapPrime k=p) :
    ∑ p ∈ S, logShare p ≤ mangoldtTotal X + ∑ p ∈ S, shareLoss (scale p) p := by
  classical
  choose! f hf hg using h
  have hi : Set.InjOn f (S:Set ℕ) := by
    intro p hp q hq he
    exact (hg p hp).2.2.symm.trans ((congrArg gapPrime he).trans (hg q hq).2.2)
  have hs : S.image f ⊆ cyclicInputs X := image_subset_iff.mpr hf
  have hh : ∑ p ∈ S, mangoldtWeight (f p) ≤ mangoldtTotal X := by
    rw [← sum_image hi]
    exact sum_le_sum_of_subset_of_nonneg hs (fun k _ _ => mangoldtWeight_nn k)
  refine le_trans ?_ (add_le_add_left hh _)
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro p hp
  obtain ⟨hp',hk,he⟩ := hg p hp
  exact witness_charge hp' hk he
#print axioms witness_injection

end OMA.A277312
