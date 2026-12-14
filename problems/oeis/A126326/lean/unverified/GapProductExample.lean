namespace A126326GapProduct
open A126326Certificate OMA.S_oeis_a126326
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem uncovered_cert (L : List ℕ) (xs : List (ℕ×ℕ)) (n : ℕ)
    (hS : ∀ m, SumReach L.toFinset m ↔ InIntervals m xs)
    (hn : 1<n) (hpos : ∀ x∈L,0<x) (hmiss : ¬InIntervals n xs)
    (hprod : ∀ S∈(divisorsIn L n).powerset,∏ x∈S,x≠n)
    (hpow : ∀ x∈L,x=1 ∨ stripCheck (Nat.log2 n+1) x n=true) : ¬Covered L n := by
  rintro (⟨S,hS',hne,hs | hp⟩ | ⟨x,hx,k,hk,hpow'⟩)
  · exact hmiss ((hS n).mp ⟨S,hS',hs⟩)
  · exact product_ne_of_subsets L n hprod S hS' hp
  · exact power_ne_of_stripCheck L n _ hn hpos hpow x hx k hpow'

def pref1 : List ℕ := [1]
def iv1 : List (ℕ×ℕ) := [(0,1)]
theorem sums1 : ∀ m, SumReach pref1.toFinset m ↔ InIntervals m iv1 := intervals_initial

def pref2 : List ℕ := [1,2]
def iv2 : List (ℕ×ℕ) := [(0,3)]
theorem unc2 : ¬Covered pref1 2 :=
  uncovered_cert pref1 iv1 2 sums1 (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem sums2 : ∀ m, SumReach pref2.toFinset m ↔ InIntervals m iv2 := by
  have h := interval_step pref1.toFinset iv1 sums1 2 (by decide +kernel)
  have he : unionFast iv1 (shiftIntervals 2 iv1)=iv2 := by decide +kernel
  rw [he] at h
  have hs : pref2.toFinset=insert 2 pref1.toFinset := by decide +kernel
  simpa only [hs] using h

def pref3 : List ℕ := [1,2,10]
def iv3 : List (ℕ×ℕ) := [(0,3),(10,13)]
theorem unc3 : ¬Covered pref2 10 :=
  uncovered_cert pref2 iv2 10 sums2 (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem sums3 : ∀ m, SumReach pref3.toFinset m ↔ InIntervals m iv3 := by
  have h := interval_step pref2.toFinset iv2 sums2 10 (by decide +kernel)
  have he : unionFast iv2 (shiftIntervals 10 iv2)=iv3 := by decide +kernel
  rw [he] at h
  have hs : pref3.toFinset=insert 10 pref2.toFinset := by decide +kernel
  simpa only [hs] using h

def pref4 : List ℕ := [1,2,10,15]
def iv4 : List (ℕ×ℕ) := [(0,3),(10,13),(15,18),(25,28)]
theorem unc4 : ¬Covered pref3 15 :=
  uncovered_cert pref3 iv3 15 sums3 (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem sums4 : ∀ m, SumReach pref4.toFinset m ↔ InIntervals m iv4 := by
  have h := interval_step pref3.toFinset iv3 sums3 15 (by decide +kernel)
  have he : unionFast iv3 (shiftIntervals 15 iv3)=iv4 := by decide +kernel
  rw [he] at h
  have hs : pref4.toFinset=insert 15 pref3.toFinset := by decide +kernel
  simpa only [hs] using h

def pref5 : List ℕ := [1,2,10,15,22]
def iv5 : List (ℕ×ℕ) := [(0,3),(10,13),(15,18),(22,28),(32,35),(37,40),(47,50)]
theorem unc5 : ¬Covered pref4 22 :=
  uncovered_cert pref4 iv4 22 sums4 (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem sums5 : ∀ m, SumReach pref5.toFinset m ↔ InIntervals m iv5 := by
  have h := interval_step pref4.toFinset iv4 sums4 22 (by decide +kernel)
  have he : unionFast iv4 (shiftIntervals 22 iv4)=iv5 := by decide +kernel
  rw [he] at h
  have hs : pref5.toFinset=insert 22 pref4.toFinset := by decide +kernel
  simpa only [hs] using h

def pref6 : List ℕ := [1,2,10,15,22,42]
def iv6 : List (ℕ×ℕ) := [(0,3),(10,13),(15,18),(22,28),(32,35),(37,40),(42,45),(47,50),(52,55),(57,60),(64,70),(74,77),(79,82),(89,92)]
theorem unc6 : ¬Covered pref5 42 :=
  uncovered_cert pref5 iv5 42 sums5 (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem sums6 : ∀ m, SumReach pref6.toFinset m ↔ InIntervals m iv6 := by
  have h := interval_step pref5.toFinset iv5 sums5 42 (by decide +kernel)
  have he : unionFast iv5 (shiftIntervals 42 iv5)=iv6 := by decide +kernel
  rw [he] at h
  have hs : pref6.toFinset=insert 42 pref5.toFinset := by decide +kernel
  simpa only [hs] using h

def pref7 : List ℕ := [1,2,10,15,22,42,56]
def iv7 : List (ℕ×ℕ) := [(0,3),(10,13),(15,18),(22,28),(32,35),(37,40),(42,45),(47,50),(52,60),(64,84),(88,96),(98,101),(103,106),(108,111),(113,116),(120,126),(130,133),(135,138),(145,148)]
theorem unc7 : ¬Covered pref6 56 :=
  uncovered_cert pref6 iv6 56 sums6 (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem sums7 : ∀ m, SumReach pref7.toFinset m ↔ InIntervals m iv7 := by
  have h := interval_step pref6.toFinset iv6 sums6 56 (by decide +kernel)
  have he : unionFast iv6 (shiftIntervals 56 iv6)=iv7 := by decide +kernel
  rw [he] at h
  have hs : pref7.toFinset=insert 56 pref6.toFinset := by decide +kernel
  simpa only [hs] using h

def pref8 : List ℕ := [1,2,10,15,22,42,56,61]
def iv8 : List (ℕ×ℕ) := [(0,3),(10,13),(15,18),(22,28),(32,35),(37,40),(42,45),(47,50),(52,96),(98,101),(103,106),(108,111),(113,157),(159,162),(164,167),(169,172),(174,177),(181,187),(191,194),(196,199),(206,209)]
theorem unc8 : ¬Covered pref7 61 :=
  uncovered_cert pref7 iv7 61 sums7 (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem sums8 : ∀ m, SumReach pref8.toFinset m ↔ InIntervals m iv8 := by
  have h := interval_step pref7.toFinset iv7 sums7 61 (by decide +kernel)
  have he : unionFast iv7 (shiftIntervals 61 iv7)=iv8 := by decide +kernel
  rw [he] at h
  have hs : pref8.toFinset=insert 61 pref7.toFinset := by decide +kernel
  simpa only [hs] using h

def pref9 : List ℕ := [1,2,10,15,22,42,56,61,97]
def iv9 : List (ℕ×ℕ) := [(0,3),(10,13),(15,18),(22,28),(32,35),(37,40),(42,45),(47,50),(52,101),(103,203),(205,254),(256,259),(261,264),(266,269),(271,274),(278,284),(288,291),(293,296),(303,306)]
theorem unc9 : ¬Covered pref8 97 :=
  uncovered_cert pref8 iv8 97 sums8 (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem sums9 : ∀ m, SumReach pref9.toFinset m ↔ InIntervals m iv9 := by
  have h := interval_step pref8.toFinset iv8 sums8 97 (by decide +kernel)
  have he : unionFast iv8 (shiftIntervals 97 iv8)=iv9 := by decide +kernel
  rw [he] at h
  have hs : pref9.toFinset=insert 97 pref8.toFinset := by decide +kernel
  simpa only [hs] using h

def pref10 : List ℕ := [1,2,10,15,22,42,56,61,97,102]
def iv10 : List (ℕ×ℕ) := [(0,3),(10,13),(15,18),(22,28),(32,35),(37,40),(42,45),(47,50),(52,203),(205,356),(358,361),(363,366),(368,371),(373,376),(380,386),(390,393),(395,398),(405,408)]
theorem unc10 : ¬Covered pref9 102 :=
  uncovered_cert pref9 iv9 102 sums9 (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem sums10 : ∀ m, SumReach pref10.toFinset m ↔ InIntervals m iv10 := by
  have h := interval_step pref9.toFinset iv9 sums9 102 (by decide +kernel)
  have he : unionFast iv9 (shiftIntervals 102 iv9)=iv10 := by decide +kernel
  rw [he] at h
  have hs : pref10.toFinset=insert 102 pref9.toFinset := by decide +kernel
  simpa only [hs] using h

def pref11 : List ℕ := [1,2,10,15,22,42,56,61,97,102,357]
def iv11 : List (ℕ×ℕ) := [(0,3),(10,13),(15,18),(22,28),(32,35),(37,40),(42,45),(47,50),(52,203),(205,361),(363,376),(379,386),(389,402),(404,560),(562,713),(715,718),(720,723),(725,728),(730,733),(737,743),(747,750),(752,755),(762,765)]
theorem unc11 : ¬Covered pref10 357 :=
  uncovered_cert pref10 iv10 357 sums10 (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem sums11 : ∀ m, SumReach pref11.toFinset m ↔ InIntervals m iv11 := by
  have h := interval_step pref10.toFinset iv10 sums10 357 (by decide +kernel)
  have he : unionFast iv10 (shiftIntervals 357 iv10)=iv11 := by decide +kernel
  rw [he] at h
  have hs : pref11.toFinset=insert 357 pref10.toFinset := by decide +kernel
  simpa only [hs] using h

def pref12 : List ℕ := [1,2,10,15,22,42,56,61,97,102,357,362]
def iv12 : List (ℕ×ℕ) := [(0,3),(10,13),(15,18),(22,28),(32,35),(37,40),(42,45),(47,50),(52,203),(205,402),(404,723),(725,922),(924,1075),(1077,1080),(1082,1085),(1087,1090),(1092,1095),(1099,1105),(1109,1112),(1114,1117),(1124,1127)]
theorem unc12 : ¬Covered pref11 362 :=
  uncovered_cert pref11 iv11 362 sums11 (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem sums12 : ∀ m, SumReach pref12.toFinset m ↔ InIntervals m iv12 := by
  have h := interval_step pref11.toFinset iv11 sums11 362 (by decide +kernel)
  have he : unionFast iv11 (shiftIntervals 362 iv11)=iv12 := by decide +kernel
  rw [he] at h
  have hs : pref12.toFinset=insert 362 pref11.toFinset := by decide +kernel
  simpa only [hs] using h

def pref13 : List ℕ := [1,2,10,15,22,42,56,61,97,102,357,362,403]
def iv13 : List (ℕ×ℕ) := [(0,3),(10,13),(15,18),(22,28),(32,35),(37,40),(42,45),(47,50),(52,203),(205,1325),(1327,1478),(1480,1483),(1485,1488),(1490,1493),(1495,1498),(1502,1508),(1512,1515),(1517,1520),(1527,1530)]
theorem unc13 : ¬Covered pref12 403 :=
  uncovered_cert pref12 iv12 403 sums12 (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem sums13 : ∀ m, SumReach pref13.toFinset m ↔ InIntervals m iv13 := by
  have h := interval_step pref12.toFinset iv12 sums12 403 (by decide +kernel)
  have he : unionFast iv12 (shiftIntervals 403 iv12)=iv13 := by decide +kernel
  rw [he] at h
  have hs : pref13.toFinset=insert 403 pref12.toFinset := by decide +kernel
  simpa only [hs] using h

def pref14 : List ℕ := [1,2,10,15,22,42,56,61,97,102,357,362,403,1326]
def iv14 : List (ℕ×ℕ) := [(0,3),(10,13),(15,18),(22,28),(32,35),(37,40),(42,45),(47,50),(52,203),(205,2651),(2653,2804),(2806,2809),(2811,2814),(2816,2819),(2821,2824),(2828,2834),(2838,2841),(2843,2846),(2853,2856)]
theorem unc14 : ¬Covered pref13 1326 :=
  uncovered_cert pref13 iv13 1326 sums13 (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem sums14 : ∀ m, SumReach pref14.toFinset m ↔ InIntervals m iv14 := by
  have h := interval_step pref13.toFinset iv13 sums13 1326 (by decide +kernel)
  have he : unionFast iv13 (shiftIntervals 1326 iv13)=iv14 := by decide +kernel
  rw [he] at h
  have hs : pref14.toFinset=insert 1326 pref13.toFinset := by decide +kernel
  simpa only [hs] using h

def pref15 : List ℕ := [1,2,10,15,22,42,56,61,97,102,357,362,403,1326,2805]
def iv15 : List (ℕ×ℕ) := [(0,3),(10,13),(15,18),(22,28),(32,35),(37,40),(42,45),(47,50),(52,203),(205,2651),(2653,2809),(2811,2824),(2827,2834),(2837,2850),(2852,3008),(3010,5456),(5458,5609),(5611,5614),(5616,5619),(5621,5624),(5626,5629),(5633,5639),(5643,5646),(5648,5651),(5658,5661)]
theorem unc15 : ¬Covered pref14 2805 :=
  uncovered_cert pref14 iv14 2805 sums14 (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem sums15 : ∀ m, SumReach pref15.toFinset m ↔ InIntervals m iv15 := by
  have h := interval_step pref14.toFinset iv14 sums14 2805 (by decide +kernel)
  have he : unionFast iv14 (shiftIntervals 2805 iv14)=iv15 := by decide +kernel
  rw [he] at h
  have hs : pref15.toFinset=insert 2805 pref14.toFinset := by decide +kernel
  simpa only [hs] using h

def pref16 : List ℕ := [1,2,10,15,22,42,56,61,97,102,357,362,403,1326,2805,2810]
def iv16 : List (ℕ×ℕ) := [(0,3),(10,13),(15,18),(22,28),(32,35),(37,40),(42,45),(47,50),(52,203),(205,2651),(2653,2850),(2852,5619),(5621,5818),(5820,8266),(8268,8419),(8421,8424),(8426,8429),(8431,8434),(8436,8439),(8443,8449),(8453,8456),(8458,8461),(8468,8471)]
theorem unc16 : ¬Covered pref15 2810 :=
  uncovered_cert pref15 iv15 2810 sums15 (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem sums16 : ∀ m, SumReach pref16.toFinset m ↔ InIntervals m iv16 := by
  have h := interval_step pref15.toFinset iv15 sums15 2810 (by decide +kernel)
  have he : unionFast iv15 (shiftIntervals 2810 iv15)=iv16 := by decide +kernel
  rw [he] at h
  have hs : pref16.toFinset=insert 2810 pref15.toFinset := by decide +kernel
  simpa only [hs] using h

def pref17 : List ℕ := [1,2,10,15,22,42,56,61,97,102,357,362,403,1326,2805,2810,2851]
def iv17 : List (ℕ×ℕ) := [(0,3),(10,13),(15,18),(22,28),(32,35),(37,40),(42,45),(47,50),(52,203),(205,2651),(2653,8669),(8671,11117),(11119,11270),(11272,11275),(11277,11280),(11282,11285),(11287,11290),(11294,11300),(11304,11307),(11309,11312),(11319,11322)]
theorem unc17 : ¬Covered pref16 2851 :=
  uncovered_cert pref16 iv16 2851 sums16 (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem sums17 : ∀ m, SumReach pref17.toFinset m ↔ InIntervals m iv17 := by
  have h := interval_step pref16.toFinset iv16 sums16 2851 (by decide +kernel)
  have he : unionFast iv16 (shiftIntervals 2851 iv16)=iv17 := by decide +kernel
  rw [he] at h
  have hs : pref17.toFinset=insert 2851 pref16.toFinset := by decide +kernel
  simpa only [hs] using h

def pref18 : List ℕ := [1,2,10,15,22,42,56,61,97,102,357,362,403,1326,2805,2810,2851,8670]
def iv18 : List (ℕ×ℕ) := [(0,3),(10,13),(15,18),(22,28),(32,35),(37,40),(42,45),(47,50),(52,203),(205,2651),(2653,17339),(17341,19787),(19789,19940),(19942,19945),(19947,19950),(19952,19955),(19957,19960),(19964,19970),(19974,19977),(19979,19982),(19989,19992)]
theorem unc18 : ¬Covered pref17 8670 :=
  uncovered_cert pref17 iv17 8670 sums17 (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem sums18 : ∀ m, SumReach pref18.toFinset m ↔ InIntervals m iv18 := by
  have h := interval_step pref17.toFinset iv17 sums17 8670 (by decide +kernel)
  have he : unionFast iv17 (shiftIntervals 8670 iv17)=iv18 := by decide +kernel
  rw [he] at h
  have hs : pref18.toFinset=insert 8670 pref17.toFinset := by decide +kernel
  simpa only [hs] using h

theorem all_uncovered (i : Fin 18) : ¬ Covered (pref18.take i.val) (pref18[i.val]!) := by
  fin_cases i
  · simp [pref18,Covered]
  · exact unc2
  · exact unc3
  · exact unc4
  · exact unc5
  · exact unc6
  · exact unc7
  · exact unc8
  · exact unc9
  · exact unc10
  · exact unc11
  · exact unc12
  · exact unc13
  · exact unc14
  · exact unc15
  · exact unc16
  · exact unc17
  · exact unc18

def H (z : ℤ) : Prop := z∈({4,5,6,7,8,9,14,19,20,21,29,30,31,36,41,46,51,204,2652} : Finset ℤ)
theorem has_geometry : A126326Gaps.geometry 8670 2652 204 H := by
  norm_num [A126326Gaps.geometry,H]

theorem sum_pattern (n : ℕ) : SumReach pref18.toFinset n ↔
    A126326Gaps.pattern 19992 H (n:ℤ) := by
  rw [sums18]
  simp [iv18,InIntervals,A126326Gaps.pattern,H]
  omega

theorem candidate_product : ∃ S⊆pref18.toFinset,S.Nonempty ∧ (∏ x∈S,x)=19788 := by
  exact ⟨{2,97,102},by decide,by decide,by norm_num⟩

end A126326GapProduct
