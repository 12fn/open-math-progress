import Waits
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
def tchecks (l : List ℕ) := l.all (fun r => timePrune moreAlpha 10 [r])
theorem combine_tchecks {l u : List ℕ} (hl : tchecks l = true) (hu : tchecks u = true) :
    tchecks (l++u) = true := by
  simpa only [tchecks,List.all_append,Bool.and_eq_true] using And.intro hl hu

set_option maxHeartbeats 18000000 in
theorem tchecks_0 : tchecks [3, 143, 1573, 1911, 14157, 95823, 63063, 3006003] = true := by decide +kernel
set_option maxHeartbeats 18000000 in
theorem tchecks_1 : tchecks [7, 147, 1859, 2079, 14553, 127413, 81081, 3864861] = true := by decide +kernel
set_option maxHeartbeats 18000000 in
theorem tchecks_2 : tchecks [9, 189, 3267, 2457, 16731, 143143, 99099, 6243237] = true := by decide +kernel
set_option maxHeartbeats 18000000 in
theorem tchecks_3 : tchecks [11, 297, 3969, 2541, 17199, 150579, 117117, 7378371] = true := by decide +kernel
set_option maxHeartbeats 18000000 in
theorem tchecks_4 : tchecks [13, 351, 4563, 3549, 17787, 160083, 189189, 9018009] = true := by decide +kernel
set_option maxHeartbeats 18000000 in
theorem tchecks_5 : tchecks [27, 363, 5929, 3861, 22869, 184041, 231231, 11594583] = true := by decide +kernel
set_option maxHeartbeats 18000000 in
theorem tchecks_6 : tchecks [49, 441, 8281, 4719, 24843, 223587, 273273, 27054027] = true := by decide +kernel
set_option maxHeartbeats 18000000 in
theorem tchecks_7 : tchecks [81, 507, 9801, 4851, 31941, 480249, 297297, 81162081] = true := by decide +kernel
set_option maxHeartbeats 18000000 in
theorem tchecks_8 : tchecks [121, 539, 13689, 5577, 42471, 552123, 351351] = true := by decide +kernel
set_option maxHeartbeats 18000000 in
theorem tchecks_9 : tchecks [169, 567, 20449, 5733, 43659, 670761, 429429] = true := by decide +kernel
set_option maxHeartbeats 18000000 in
theorem tchecks_10 : tchecks [21, 637, 231, 6237, 50193, 1002001, 567567] = true := by decide +kernel
set_option maxHeartbeats 18000000 in
theorem tchecks_11 : tchecks [33, 847, 273, 7007, 51597, 1656369, 693693] = true := by decide +kernel
set_option maxHeartbeats 18000000 in
theorem tchecks_12 : tchecks [39, 891, 429, 7371, 53361, 3003, 819819] = true := by decide +kernel
set_option maxHeartbeats 18000000 in
theorem tchecks_13 : tchecks [63, 1053, 693, 7623, 61347, 9009, 891891] = true := by decide +kernel
set_option maxHeartbeats 18000000 in
theorem tchecks_14 : tchecks [77, 1089, 819, 10647, 68607, 21021, 1054053] = true := by decide +kernel
set_option maxHeartbeats 18000000 in
theorem tchecks_15 : tchecks [91, 1183, 1001, 11011, 74529, 27027, 1288287] = true := by decide +kernel
set_option maxHeartbeats 18000000 in
theorem tchecks_16 : tchecks [99, 1323, 1287, 11583, 77077, 33033, 2081079] = true := by decide +kernel
set_option maxHeartbeats 18000000 in
theorem tchecks_17 : tchecks [117, 1521, 1617, 13013, 91091, 39039, 2459457] = true := by decide +kernel
end ZeroSpacing
namespace ZeroSpacing
set_option maxHeartbeats 15000000 in
theorem timed_short : timePrune moreAlpha 11 [] = true := by
  change tchecks moreAlpha = true
  have he : ∀ r ∈ moreAlpha, r ∈ cuts := by
    intro r hr
    have ho : moreAlpha.all (fun x => cuts.contains x) = true := by decide +kernel
    simpa using List.all_eq_true.mp ho r hr
  have hc :=
    combine_tchecks tchecks_0 ( combine_tchecks tchecks_1 ( combine_tchecks tchecks_2 ( combine_tchecks tchecks_3 ( combine_tchecks tchecks_4 ( combine_tchecks tchecks_5 ( combine_tchecks tchecks_6 ( combine_tchecks tchecks_7 ( combine_tchecks tchecks_8 ( combine_tchecks tchecks_9 ( combine_tchecks tchecks_10 ( combine_tchecks tchecks_11 ( combine_tchecks tchecks_12 ( combine_tchecks tchecks_13 ( combine_tchecks tchecks_14 ( combine_tchecks tchecks_15 ( combine_tchecks tchecks_16 (tchecks_17)))))))))))))))))
  exact List.all_eq_true.mpr (fun r hr => List.all_eq_true.mp hc r (he r hr))
end ZeroSpacing
