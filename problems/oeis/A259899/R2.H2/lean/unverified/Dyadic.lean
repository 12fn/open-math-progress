import Line
namespace HeightSwitch.Discrete
open Real Endpoints OMA.S_oeis_a259899

theorem h2_iff_endpoint_tests : OMA.R_oeis_a259899_R2.H2 ↔ EndpointTests := by
  obtain ⟨K,⟨hk,hm⟩,_⟩ := scale_unique
  constructor
  · intro H r h n he hc t u v ht hu hv
    have hh := (Finset.mem_filter.mp he.1).2.1
    exact (h2_iff_arithmetic.mp H) h t n u v (by omega) ht hc hu hv
  · intro H
    apply law_iff_h2.mp
    apply (law_iff_late hk hm).mpr
    intro h hh
    rcases le_or_gt 1000 h with hh'|hh'
    · obtain ⟨n,hc⟩ := cross_exists hk hm hh
      have hle : x (K^2) h ≤ (n:ℝ)+1 := by
        by_contra! he
        have hu := block_safe hk hm H hh' (early_close hk hm hh' hc he)
        exact he.not_ge (sub_nonpos.mp hu)
      have hb := (upper_iff hk h n).mp hle
      have hv := (before_boundary hk hm hh).2
      have he := cross_region hk hm hh hc
      have hprev : previous (K^2) h = n := by unfold SwitchRow at he; omega
      unfold lateTest
      rw [hprev]
      exact hc.2.1
    · apply (late_bounds hk hm hh).2
      exact Lattice.grid_prefix hk hm h hh ((by omega : h+2 ≤ 18*10^99).trans_lt Lattice.covered)

end HeightSwitch.Discrete
#print axioms HeightSwitch.Discrete.h2_iff_endpoint_tests
