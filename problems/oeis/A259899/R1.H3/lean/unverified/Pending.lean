import All
theorem OMA.solution : OMA.R_oeis_a259899_R1.H3 := by
  obtain ⟨K,hk,hm,_⟩ := HeightSwitch.scale_exists
  apply (HeightSwitch.Wide.integer_test hk hm).mpr
  intro h hh
