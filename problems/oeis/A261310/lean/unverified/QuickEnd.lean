import QuickProof
namespace ZeroSpacing
set_option maxHeartbeats 15000000 in
theorem more_short : prune moreAlpha 13 [] = true := by
  apply quick_valid
  change checks moreAlpha = true
  have he : ∀ r ∈ moreAlpha, r ∈ cuts := by
    intro r hr
    have ho : moreAlpha.all (fun x => cuts.contains x) = true := by decide +kernel
    simpa using List.all_eq_true.mp ho r hr
  have hc : checks cuts = true := by
    unfold cuts
    exact combine_checks checks_0 ( combine_checks checks_1 ( combine_checks checks_2 ( combine_checks checks_3 ( combine_checks checks_4 ( combine_checks checks_5 ( combine_checks checks_6 ( combine_checks checks_7 ( combine_checks checks_8 ( combine_checks checks_9 ( combine_checks checks_10 ( combine_checks checks_11 ( combine_checks checks_12 ( combine_checks checks_13 ( combine_checks checks_14 ( combine_checks checks_15 ( combine_checks checks_16 (checks_17)))))))))))))))))
  exact List.all_eq_true.mpr (fun r hr => List.all_eq_true.mp hc r (he r hr))
end ZeroSpacing
