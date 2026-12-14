import QuickCheck
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
def moreChoices : List ℕ := ([1,3,9,27,81] : List ℕ).flatMap fun x =>
  ([1,7,49] : List ℕ).flatMap fun y => ([1,11,121] : List ℕ).flatMap fun z =>
    ([1,13,169] : List ℕ).map fun w => x*y*z*w
def moreAlpha := moreChoices.filter fun r => 1 < r


def checks (l : List ℕ) := l.all (fun r => quick moreAlpha 12 [r])
theorem combine_checks {l u : List ℕ} (hl : checks l = true) (hu : checks u = true) :
    checks (l++u) = true := by
  simpa only [checks,List.all_append,Bool.and_eq_true] using And.intro hl hu

def cuts : List ℕ := [3, 143, 1573, 1911, 14157, 95823, 63063, 3006003] ++ [7, 147, 1859, 2079, 14553, 127413, 81081, 3864861] ++ [9, 189, 3267, 2457, 16731, 143143, 99099, 6243237] ++ [11, 297, 3969, 2541, 17199, 150579, 117117, 7378371] ++ [13, 351, 4563, 3549, 17787, 160083, 189189, 9018009] ++ [27, 363, 5929, 3861, 22869, 184041, 231231, 11594583] ++ [49, 441, 8281, 4719, 24843, 223587, 273273, 27054027] ++ [81, 507, 9801, 4851, 31941, 480249, 297297, 81162081] ++ [121, 539, 13689, 5577, 42471, 552123, 351351] ++ [169, 567, 20449, 5733, 43659, 670761, 429429] ++ [21, 637, 231, 6237, 50193, 1002001, 567567] ++ [33, 847, 273, 7007, 51597, 1656369, 693693] ++ [39, 891, 429, 7371, 53361, 3003, 819819] ++ [63, 1053, 693, 7623, 61347, 9009, 891891] ++ [77, 1089, 819, 10647, 68607, 21021, 1054053] ++ [91, 1183, 1001, 11011, 74529, 27027, 1288287] ++ [99, 1323, 1287, 11583, 77077, 33033, 2081079] ++ [117, 1521, 1617, 13013, 91091, 39039, 2459457]
theorem more_short (hc : checks cuts = true) : prune moreAlpha 13 [] = true := by
  apply quick_valid
  change checks moreAlpha = true
  have he : ∀ r ∈ moreAlpha, r ∈ cuts := by
    intro r hr
    have ho : moreAlpha.all (fun x => cuts.contains x) = true := by decide +kernel
    simpa using List.all_eq_true.mp ho r hr
  exact List.all_eq_true.mpr (fun r hr => List.all_eq_true.mp hc r (he r hr))
end ZeroSpacing


