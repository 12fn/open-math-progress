import Binc
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma independent_tail_estimate :
    ∃ B : ℕ, ∀ T : ℕ, ∀ S : Finset ℕ, Independent S →
      (∀ p ∈ S, scale p ≤ T ∧ B < p ∧ T.sqrt < p ∧ ∃ k < p^2, k - carmichael k = p) →
      mass S ≤ Real.log T + offsetCost := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp ready_top
  refine ⟨sizeR (N+8),?_⟩
  intro T
  induction T with
  | zero =>
    intro S hi h
    have he : S = ∅ := eq_empty_iff_forall_notMem.mpr (by
      intro p hp
      have h1 := (scale_le p).trans (size_mono ((h p hp).1.trans (Nat.zero_le (N+8))))
      have := (h p hp).2.1
      omega)
    simpa [he,mass] using offset_nonneg
  | succ t ih =>
    intro S hi h
    by_cases ht : t+1 ≤ N+8
    · have he : S = ∅ := eq_empty_iff_forall_notMem.mpr (by
        intro p hp
        have h1 := (scale_le p).trans (size_mono ((h p hp).1.trans ht))
        have := (h p hp).2.1
        omega)
      simpa [he,mass] using add_nonneg (log_nat_nonneg (t+1)) offset_nonneg
    by_cases hm : Real.log (t+1:ℕ) + offsetCost < mass S
    · have h1 := avoiding_step (hN (t+1) (by omega)) (by omega) hi
        (fun p hp => ⟨(h p hp).1,(h p hp).2.2⟩) hm
      have h2 := ih _ (hi.subset (filter_subset (fun p => ¬ scale p = t+1) S)) (by
        intro p hp
        obtain ⟨hm,hn⟩ := mem_filter.mp hp
        obtain ⟨h1,h2,h3,h4⟩ := h p hm
        have hle : t.sqrt ≤ (t+1).sqrt := Nat.le_sqrt.mpr
          ((Nat.sqrt_le t).trans (Nat.le_succ _))
        exact ⟨by omega,h2,hle.trans_lt h3,h4⟩)
      have h3 := sum_filter_add_sum_filter_not S (fun p => scale p = t+1) (fun p => 1 / (p:ℝ))
      have h4 := log_step_lb (show 2 ≤ t by omega)
      unfold mass at *
      linarith only [h1,h2,h3,h4]
    exact le_of_not_gt hm

def TailSet (T : ℕ) (S : Finset ℕ) :=
  Independent S ∧ ∀ p ∈ S, scale p ≤ T ∧ T.sqrt < p

theorem tail_upper (hf : {n : ℕ | 1 ≤ n ∧ a n = prime n ^ 2}.Finite) :
    ∀ᶠ T : ℕ in atTop, ∀ S : Finset ℕ, TailSet T S → mass S ≤ Real.log T + offsetCost := by
  obtain ⟨B,hB⟩ := independent_tail_estimate
  obtain ⟨M,hM⟩ := witness_if_finite hf
  filter_upwards [sqrt_top.eventually (eventually_ge_atTop (B+M))] with T ht S hs
  apply hB T S hs.1
  intro p hp
  obtain ⟨hs',h⟩ := hs.2 p hp
  exact ⟨hs',by omega,h,hM p (by omega) (hs.1 p hp).1⟩

theorem main_of_tail
    (h : ∃ᶠ T : ℕ in atTop, ∃ S : Finset ℕ, TailSet T S ∧ Real.log T + offsetCost < mass S) :
    {n : ℕ | 1 ≤ n ∧ a n = prime n ^ 2}.Infinite := by
  by_contra hf
  rw [Set.not_infinite] at hf
  obtain ⟨T,⟨S,hs,hm⟩,hu⟩ := (h.and_eventually (tail_upper hf)).exists
  exact hm.not_ge (hu S hs)
#print axioms main_of_tail
