import salvage

namespace HeightSwitch
open OMA.S_oeis_a259899

/-- The existential law through row 10^200. -/
theorem law_through_200 :
    ∃ K q r : ℝ, K ∈ Set.Ioi (0 : ℝ) ∧ IsMaxOn heightDensity (Set.Ioi 0) K ∧
      ∀ n : ℕ, 1 ≤ n → n ≤ 10^200 → 0 ≤ K ^ 2 * n + q ∧
        (modalHeight n : ℤ) = ⌊Real.sqrt (K ^ 2 * n + q) + r⌋ := by
  obtain ⟨K, ⟨hk, hm⟩, _⟩ := scale_unique
  refine ⟨K, shiftQ (K^2), -1, hk, hm, fun n hn hu => ?_⟩
  simpa only [sub_eq_add_neg] using Lattice.certified_200 hk hm n hn hu

theorem law_iff_test :
    Law ↔ ∀ K : ℝ, 0 < K → IsMaxOn heightDensity (Set.Ioi 0) K →
      ∀ h : ℕ, 18*10^99 < h+2 →
        Threshold.cutoff (-2) < grid (K^2) h ∧
          (grid (K^2) h < Threshold.cutoff 2 → lateTest (K^2) h) := by
  constructor
  · exact fun hl _ hk hm => (Threshold.exact_test hk hm).mp hl
  · intro ht
    obtain ⟨K, ⟨hk, hm⟩, _⟩ := scale_unique
    exact (Threshold.exact_test hk hm).mpr (ht K hk hm)
end HeightSwitch
#print axioms HeightSwitch.law_through_200
#print axioms HeightSwitch.law_iff_test
