import Eomega
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

noncomputable def manyRoots (R Y : ℕ) :=
  ((avoidK ∅ R Y).image gapPrime).filter fun p =>
    R^3 < ((avoidK ∅ R Y).filter fun k => gapPrime k = p).card

lemma manyRoots_bound (R Y : ℕ) :
    (manyRoots R Y).card * R^3 ≤ (avoidK ∅ R Y).card := by
  let S := avoidK ∅ R Y
  have hh := sum_fiberwise_of_maps_to (s:=S) (g:=gapPrime) (t:=S.image gapPrime)
    (fun k hk => mem_image_of_mem _ hk) (fun _ => (1:ℕ))
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at hh
  rw [← smul_eq_mul,← sum_const]
  refine (sum_le_sum (g:=fun p => (S.filter fun k => gapPrime k = p).card)
    (fun p hp => (mem_filter.mp hp).2.le)).trans ?_
  exact (sum_le_sum_of_subset (filter_subset _ _)).trans_eq hh

lemma manyRoots_light : Light manyRoots := by
  intro C hc
  filter_upwards [ready_top,(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop (C*(countCost+1)))] with R hr hR Y hY hy
  have hr0 : 0 < R := by have := hr.hr; omega
  have hl := log_nat_nonneg (sizeR R)
  have hb := Nat.cast_le (α:=ℝ) |>.mpr (manyRoots_bound R Y)
  rw [Nat.cast_mul,Nat.cast_pow] at hb
  have h1 := (mul_le_mul_of_nonneg_left hb hl).trans (avoidK_empty hr hY hy)
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hr0 : 0 < (R:ℝ))
  linarith only [mul_le_mul_of_nonneg_left h1 hc.le,
    mul_le_mul_of_nonneg_right hR (Nat.cast_nonneg (α:=ℝ) Y)]

theorem multiplicity_regular :
    Regular fun R p => (belowSquare p).card ≤ R^3 := by
  refine ⟨manyRoots,manyRoots_light,?_⟩
  filter_upwards [ready_top] with R hr p hp hs Y hY hy hn
  have hsub : belowSquare p ⊆ (avoidK ∅ R Y).filter (fun k => gapPrime k = p) := by
    intro k hk
    obtain ⟨hk,he⟩ := mem_filter.mp hk
    exact mem_filter.mpr ⟨avoidK_mem hr.toHigh hs hp hY hy (mem_range.mp hk)
      he (by simp),he⟩
  by_contra! h
  obtain ⟨k,hk⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) h)
  obtain ⟨hm,he⟩ := mem_filter.mp (hsub hk)
  exact hn (mem_filter.mpr ⟨mem_image.mpr ⟨k,hm,he⟩,h.trans_le (card_le_card hsub)⟩)
#print axioms multiplicity_regular
end OMA.A277312
