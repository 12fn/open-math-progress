
set_option maxRecDepth 24000 in
set_option maxHeartbeats 700000 in
theorem index_count : intervalCount 100001 = 8392 := by
  have hv : Seg.Verified 50001 4459 :=
    ⟨by decide,midpoint,fun _ h l => through_100000 h (by omega)⟩
  have h₁ : intervalCount 95001 = 8013 :=
    (Seg.extend hv (by decide) Seg.cert50001).2.1
  have hp : ∀ i < 200003, (sieve 200003 18 446).testBit i = true ↔ i.Prime :=
    fun _ hi => sieve_spec hi (by decide) (by decide)
  have hh := scanC_correct (j := 5000) hp (by decide : 1 ≤ 95001) (by decide)
  rw [h₁, show 95001+5000 = 100001 by decide] at hh
  exact hh.symm.trans (by decide +kernel)
