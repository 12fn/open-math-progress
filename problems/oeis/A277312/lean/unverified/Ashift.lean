import Aextra
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma log_step_lb {T : ℕ} (h : 2 ≤ T) : Real.log T + 1/((T+1:ℕ):ℝ) ≤ Real.log (T+1:ℕ) := by
  have hpos : (1:ℝ) < T := by exact_mod_cast h
  have h2 := Real.log_le_sub_one_of_pos (show 0 < (T:ℝ)/((T+1:ℕ):ℝ) by positivity)
  rw [Real.log_div (by positivity) (by positivity)] at h2
  have h3 : (T:ℝ)/((T+1:ℕ):ℝ) - 1 = -(1/((T+1:ℕ):ℝ)) := by
    push_cast; field_simp; ring
  rw [h3] at h2
  linarith

theorem upper_shift (hf : {n : ℕ | 1 ≤ n ∧ a n = prime n ^ 2}.Finite) (D : ℝ) :
    ∀ᶠ T : ℕ in atTop, ∀ S : Finset ℕ, Independent S → (∀ p ∈ S, scale p ≤ T) →
      mass S ≤ front T - D := by
  obtain ⟨R₀,hR⟩ := eventually_atTop.mp (shifted_block hf D)
  let K := mass (Nat.primesLE (sizeR (R₀+3)))
  have hbound (T : ℕ) (ht : R₀ + 3 ≤ T) :
      ∀ S : Finset ℕ, Independent S → (∀ p ∈ S, scale p ≤ T) →
        mass S ≤ max (front T - D) (Real.log T + K) := by
    induction T, ht using Nat.le_induction with
    | base =>
      intro S hi h
      exact le_max_of_le_right ((mass_mono (hi.bounded h)).trans
        (le_add_of_nonneg_left (log_nat_nonneg _)))
    | succ t ht ih =>
      intro S hi h
      by_cases hm : front (t+1) - D < mass S
      · have h1 := hR (t+1) (by omega) S hi h hm
        have h2 := ih _ (hi.subset (filter_subset (fun p => ¬ scale p = t+1) S)) (by
          intro p hp
          obtain ⟨hm,hn⟩ := mem_filter.mp hp
          have := h p hm
          omega)
        have h3 := sum_filter_add_sum_filter_not S (fun p => scale p = t+1) (fun p => 1 / (p:ℝ))
        have h4 := front_step (show 2 ≤ t by omega)
        have h5 := log_step_lb (show 2 ≤ t by omega)
        unfold mass at *
        rcases le_max_iff.mp h2 with hh | hh
        · exact le_max_of_le_left (by linarith only [h1,hh,h3,h4])
        · exact le_max_of_le_right (by linarith only [h1,hh,h3,h5])
      · exact le_max_of_le_left (le_of_not_gt hm)
  have ht : Tendsto (fun T : ℕ => Real.log (Real.log T)) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop (R₀+3),ht.eventually (eventually_ge_atTop ((K+D)/3))]
    with T hT hl S hi h
  refine (hbound T hT S hi h).trans (max_le le_rfl ?_)
  unfold front
  linarith

theorem main_of_shift
    (h : ∃ D : ℝ, ∃ᶠ T : ℕ in atTop, ∃ S : Finset ℕ, Independent S ∧
      (∀ p ∈ S, scale p ≤ T) ∧ front T - D < mass S) :
    {n : ℕ | 1 ≤ n ∧ a n = prime n ^ 2}.Infinite := by
  by_contra hf
  rw [Set.not_infinite] at hf
  obtain ⟨D,hD⟩ := h
  obtain ⟨T,⟨S,hi,hp,hm⟩,ht⟩ := (hD.and_eventually (upper_shift hf D)).exists
  exact hm.not_ge (ht S hi hp)

#print axioms main_of_shift
