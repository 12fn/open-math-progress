import Combined

theorem OMA.solution : OMA.R_oeis_a259899_R2.H2 := by
  obtain ⟨K,⟨hk,hm⟩,_⟩ := HeightSwitch.scale_unique
  apply (HeightSwitch.Last.criterion hk hm).mpr
  intro m hden hr j hj
  have hlarge := hj.1.1.1
  apply (HeightSwitch.late_iff hk hm (by omega : 100 < j)).mpr
