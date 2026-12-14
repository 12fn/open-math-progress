import salvage

namespace HeightSwitch
open OMA.S_oeis_a259899 Real
noncomputable section

theorem empirical_example {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    modalHeight 277257 = 860 ∧ ⌊√(K^2*277257+3.6)-1⌋ = 861 := by
  obtain ⟨hs,hu⟩ := precise_scale hk hm
  obtain ⟨hl,hq⟩ := precise_shift hk hm
  unfold sLo at hs
  unfold sHi at hu
  unfold qLo at hl
  unfold qHi at hq
  obtain ⟨hn,he⟩ := Lattice.certified_200 hk hm 277257 (by decide) (by norm_num)
  have eq (y : ℝ) (a : ℕ) (hy : 0 ≤ y)
      (h₁ : ((a:ℝ)+1)^2 ≤ y) (h₂ : y < ((a:ℝ)+2)^2) : ⌊√y-1⌋ = (a:ℤ) := by
    rw [Int.floor_eq_iff]
    push_cast
    constructor
    · linarith [(Real.le_sqrt (by positivity) hy).mpr h₁]
    · linarith [(Real.sqrt_lt' (by positivity)).mpr h₂]
  push_cast at hn he
  constructor
  · rw [eq _ 860 hn (by push_cast; linarith) (by push_cast; linarith)] at he
    exact_mod_cast he
  · exact eq _ 861 (by positivity) (by push_cast; linarith) (by push_cast; linarith)
end
end HeightSwitch
#print axioms HeightSwitch.empirical_example
