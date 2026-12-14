
set_option maxHeartbeats 0 in
theorem big_prime_lifts :
    80464 < (88607 : ℕ) ∧ Prim 38480 88607 ∧
    ¬ 88607^2 ∣ (2^38480-38480 : ℕ) ∧ 88607^2 ∣ (2^80464-80464 : ℕ) ∧
    ¬ 88607^3 ∣ (2^80464-80464 : ℕ) := by
  refine ⟨by decide,?_,by decide +kernel,by decide +kernel,by decide +kernel⟩
  apply prim_by_scan (d := 16)
  · norm_num
  · decide +kernel
  · decide
  · decide +kernel
