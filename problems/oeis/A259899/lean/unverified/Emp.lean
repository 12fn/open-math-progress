import salvage

namespace HeightSwitch
open OMA.S_oeis_a259899 Real
noncomputable section
theorem empirical_shift_fails {K r : ℝ} (hk : 0<K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    ¬ Formula (K^2) 3.6 r := by
  intro hf
  have hr := forced_r hk hm hf
  subst r
  obtain ⟨hs,hu⟩ := precise_scale hk hm
  have hq := (precise_shift hk hm).2
  unfold sLo at hs
  unfold sHi at hu
  unfold qHi at hq
  have hw : (860:ℕ) < modalHeight 277257 := by
    rw [formula_cross hf (by decide) (by norm_num)]
    push_cast
    linarith
  obtain ⟨hn, he⟩ := Lattice.certified_200 hk hm 277257 (by decide) (by norm_num)
  have hh : ((860:ℕ):ℤ) < (modalHeight 277257:ℤ) := by exact_mod_cast hw
  rw [he, ← floor_boundary (sq_pos_of_pos hk) 277257 860 hn, boundary_le (sq_pos_of_pos hk)] at hh
  push_cast at hh
  linarith
end
end HeightSwitch
#print axioms HeightSwitch.empirical_shift_fails
