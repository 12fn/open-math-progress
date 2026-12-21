-- Translated from cert4.json and cert5.json by lean/translate.py.
import Upper
import Jobs
import Tests
namespace OrdinalSched
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem lower4 {s : Schedule 4} {r : ℝ} (ok : achieves s r) : 49/34 ≤ r := by
  by_contra! lt
  have small : r < (↑(49:ℕ) : ℝ) / ↑(34:ℕ) := by norm_num; exact lt
  have start := test ok small (by decide) (by decide) 4 4 4 4 1 0 0 0 1
    ![1,1,1,1] ![1,1,1,1] ![1,1,1,1] ![1,1,1,1]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨e,he⟩ := relabel s (by intro i; specialize start i; omega)
  have tot (k : ℕ) : s.c (e 0) k + s.c (e 1) k + s.c (e 2) k + s.c (e 3) k = k := by
    have hh := (Equiv.sum_comp e (fun i => s.c i k)).trans (s.total k)
    simp only [Fin.sum_univ_succ, Finset.sum_empty, Finset.univ_eq_empty,
      add_zero, ← add_assoc] at hh
    exact hh
  have first0 : 1 ≤ s.c (e 0) 1 := he 0
  have first1 : 1 ≤ s.c (e 1) 2 := he 1
  have first2 : 1 ≤ s.c (e 2) 3 := he 2
  have first3 : 1 ≤ s.c (e 3) 4 := he 3
  have early_0 := test ok small (by decide) (by decide) 3 5 5 5 1 1 0 0 2
    ![1,1,1,0] ![1,1,1,2] ![1,1,1,2] ![1,1,1,2]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (e 0)
  have inc0 := s.mono (e 0) (by decide : 1 ≤ 3)
  have early_1 := test ok small (by decide) (by decide) 3 5 5 5 1 1 0 0 2
    ![1,1,1,0] ![1,1,1,2] ![1,1,1,2] ![1,1,1,2]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (e 1)
  have inc1 := s.mono (e 1) (by decide : 2 ≤ 3)
  have early_2 := test ok small (by decide) (by decide) 3 5 5 5 1 1 0 0 2
    ![1,1,1,0] ![1,1,1,2] ![1,1,1,2] ![1,1,1,2]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (e 2)
  have inc2 := s.mono (e 2) (by decide : 3 ≤ 3)
  have tpair := tot 5
  have pairPick : 2 ≤ s.c (e 3) 5 := by omega
  have tall := tot 60000
  have tail1_0 := test ok small (by decide) (by decide) 1 60000 60000 60000 59997 3 0 0 60000
    ![1,0,0,0] ![1,19999,20000,20000] ![1,19999,20000,20000] ![1,19999,20000,20000]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (e 0)
  have cap0at60000 : s.c (e 0) 60000 ≤ 8824 := by clear * - tail1_0 first0; omega
  have tail2_1 := test ok small (by decide) (by decide) 2 60000 60000 60000 59998 2 0 0 60000
    ![1,1,0,0] ![1,1,29998,30000] ![1,1,29998,30000] ![1,1,29998,30000]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (e 1)
  have cap1at60000 : s.c (e 1) 60000 ≤ 13236 := by clear * - tail2_1 first1; omega
  have tail0_2 := test ok small (by decide) (by decide) 60000 60000 60000 60000 4 0 0 0 60000
    ![15000,15000,15000,15000] ![15000,15000,15000,15000] ![15000,15000,15000,15000] ![15000,15000,15000,15000]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (e 2)
  have cap2at60000 : s.c (e 2) 60000 ≤ 21617 := by clear * - tail0_2 ; omega
  have tail4_3 := test ok small (by decide) (by decide) 5 60000 60000 60000 59997 3 0 0 120000
    ![2,1,1,1] ![2,19996,20001,20001] ![2,19996,20001,20001] ![2,19996,20001,20001]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (e 3)
  have cap3at60000 : s.c (e 3) 60000 ≤ 17649 := by clear * - tail4_3 pairPick; omega
  have low0 : 7400 ≤ s.c (e 0) 60000 := by clear * - tall cap1at60000 cap2at60000 cap3at60000; omega
  have low1 : 11900 ≤ s.c (e 1) 60000 := by clear * - tall cap0at60000 cap2at60000 cap3at60000; omega
  have low2 : 20200 ≤ s.c (e 2) 60000 := by clear * - tall cap0at60000 cap1at60000 cap3at60000; omega
  have low3 : 16300 ≤ s.c (e 3) 60000 := by clear * - tall cap0at60000 cap1at60000 cap2at60000; omega
  have eleven1_0 := test ok small (by decide) (by decide) 1 11 60000 60000 180000 59998 2 0 240000
    ![1,0,0,0] ![1,4,3,3] ![1,4,29992,30003] ![1,4,29992,30003]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (e 0)
  have eleven0_2 := test ok small (by decide) (by decide) 11 60000 60000 60000 59999 1 0 0 180000
    ![3,3,3,2] ![3,3,3,59991] ![3,3,3,59991] ![3,3,3,59991]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (e 2)
  have eleven4_3 := test ok small (by decide) (by decide) 5 11 11 11 1 1 0 0 4
    ![2,1,1,1] ![2,3,3,3] ![2,3,3,3] ![2,3,3,3]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (e 3)
  have cap0at11 : s.c (e 0) 11 ≤ 2 := by clear * - eleven1_0 first0; omega
  have cap2at11 : s.c (e 2) 11 ≤ 3 := by clear * - eleven0_2 low2; omega
  have cap3at11 : s.c (e 3) 11 ≤ 3 := by clear * - eleven4_3 pairPick; omega
  have t11 := tot 11
  have third : 3 ≤ s.c (e 1) 11 := by clear * - t11 cap0at11 cap2at11 cap3at11; omega
  have k35split_1 := test ok small (by decide) (by decide) 2 11 35 35 96 23 1 0 120
    ![1,1,0,0] ![1,1,5,4] ![1,1,5,28] ![1,1,5,28]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (e 1)
  have k35flat_2 := test ok small (by decide) (by decide) 35 60000 60000 60000 59999 1 0 0 540000
    ![9,9,9,8] ![9,9,9,59973] ![9,9,9,59973] ![9,9,9,59973]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (e 2)
  have k35half_3 := test ok small (by decide) (by decide) 5 35 35 35 9 1 0 0 20
    ![2,1,1,1] ![2,11,11,11] ![2,11,11,11] ![2,11,11,11]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (e 3)
  have cap1at35 : s.c (e 1) 35 ≤ 7 := by clear * - k35split_1 third first1; omega
  have cap2at35 : s.c (e 2) 35 ≤ 12 := by clear * - k35flat_2 low2; omega
  have cap3at35 : s.c (e 3) 35 ≤ 10 := by clear * - k35half_3 pairPick low3; omega
  have t35 := tot 35
  have need35 : 6 ≤ s.c (e 0) 35 := by clear * - t35 cap1at35 cap2at35 cap3at35; omega
  have k69split_1 := test ok small (by decide) (by decide) 2 11 69 69 232 57 1 0 290
    ![1,1,0,0] ![1,1,5,4] ![1,1,5,62] ![1,1,5,62]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (e 1)
  have k69flat_2 := test ok small (by decide) (by decide) 69 60000 60000 60000 59997 3 0 0 1080000
    ![18,17,17,17] ![18,19948,20017,20017] ![18,19948,20017,20017] ![18,19948,20017,20017]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (e 2)
  have k69half_3 := test ok small (by decide) (by decide) 5 69 60000 60000 1260000 59998 2 0 2640000
    ![2,1,1,1] ![2,23,22,22] ![2,23,29953,30022] ![2,23,29953,30022]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (e 3)
  have cap1at69 : s.c (e 1) 69 ≤ 14 := by clear * - k69split_1 third first1; omega
  have cap2at69 : s.c (e 2) 69 ≤ 24 := by clear * - k69flat_2 low2; omega
  have cap3at69 : s.c (e 3) 69 ≤ 20 := by clear * - k69half_3 pairPick low3; omega
  have t69 := tot 69
  have need69 : 11 ≤ s.c (e 0) 69 := by clear * - t69 cap1at69 cap2at69 cap3at69; omega
  have both_0 := test ok small (by decide) (by decide) 1 35 69 69 32 1 1 0 34
    ![1,0,0,0] ![1,12,11,11] ![1,22,23,23] ![1,22,23,23]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (e 0)
  clear * - first0 need35 need69 both_0
  omega

theorem exact4 : IsLeast {r : ℝ | ∃ s : Schedule 4, achieves s r} (49/34) :=
  ⟨upper4, fun _ ⟨_,ok⟩ => lower4 ok⟩

theorem optimal4 : IsLeast {r : ℝ | ∃ a : ℕ → Fin 4, competitive a r} (49/34) := by
  rw [feasible]
  exact exact4

#print axioms optimal4

theorem lower5 {s : Schedule 5} {r : ℝ} (ok : achieves s r) : 73/50 ≤ r := by
  by_contra! lt
  have small : r < (↑(73:ℕ) : ℝ) / ↑(50:ℕ) := by norm_num; exact lt
  have start := test ok small (by decide) (by decide) 5 5 5 5 1 0 0 0 1
    ![1,1,1,1,1] ![1,1,1,1,1] ![1,1,1,1,1] ![1,1,1,1,1]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨e,he⟩ := relabel s (by intro i; specialize start i; omega)
  have tot (k : ℕ) : s.c (e 0) k + s.c (e 1) k + s.c (e 2) k + s.c (e 3) k + s.c (e 4) k = k := by
    have hh := (Equiv.sum_comp e (fun i => s.c i k)).trans (s.total k)
    simp only [Fin.sum_univ_succ, Finset.sum_empty, Finset.univ_eq_empty,
      add_zero, ← add_assoc] at hh
    exact hh
  have first0 : 1 ≤ s.c (e 0) 1 := he 0
  have first1 : 1 ≤ s.c (e 1) 2 := he 1
  have first2 : 1 ≤ s.c (e 2) 3 := he 2
  have first3 : 1 ≤ s.c (e 3) 4 := he 3
  have first4 : 1 ≤ s.c (e 4) 5 := he 4
  have early_0 := test ok small (by decide) (by decide) 4 6 6 6 1 1 0 0 2
    ![1,1,1,1,0] ![1,1,1,1,2] ![1,1,1,1,2] ![1,1,1,1,2]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (e 0)
  have inc0 := s.mono (e 0) (by decide : 1 ≤ 4)
  have early_1 := test ok small (by decide) (by decide) 4 6 6 6 1 1 0 0 2
    ![1,1,1,1,0] ![1,1,1,1,2] ![1,1,1,1,2] ![1,1,1,1,2]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (e 1)
  have inc1 := s.mono (e 1) (by decide : 2 ≤ 4)
  have early_2 := test ok small (by decide) (by decide) 4 6 6 6 1 1 0 0 2
    ![1,1,1,1,0] ![1,1,1,1,2] ![1,1,1,1,2] ![1,1,1,1,2]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (e 2)
  have inc2 := s.mono (e 2) (by decide : 3 ≤ 4)
  have early_3 := test ok small (by decide) (by decide) 4 6 6 6 1 1 0 0 2
    ![1,1,1,1,0] ![1,1,1,1,2] ![1,1,1,1,2] ![1,1,1,1,2]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (e 3)
  have inc3 := s.mono (e 3) (by decide : 4 ≤ 4)
  have tpair := tot 6
  have pairPick : 2 ≤ s.c (e 4) 6 := by omega
  have twice_1 := test ok small (by decide) (by decide) 10 10 10 10 1 0 0 0 2
    ![2,2,2,2,2] ![2,2,2,2,2] ![2,2,2,2,2] ![2,2,2,2,2]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (e 1)
  have twice_2 := test ok small (by decide) (by decide) 10 10 10 10 1 0 0 0 2
    ![2,2,2,2,2] ![2,2,2,2,2] ![2,2,2,2,2] ![2,2,2,2,2]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (e 2)
  have twice_3 := test ok small (by decide) (by decide) 10 10 10 10 1 0 0 0 2
    ![2,2,2,2,2] ![2,2,2,2,2] ![2,2,2,2,2] ![2,2,2,2,2]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (e 3)
  have twice_4 := test ok small (by decide) (by decide) 10 10 10 10 1 0 0 0 2
    ![2,2,2,2,2] ![2,2,2,2,2] ![2,2,2,2,2] ![2,2,2,2,2]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (e 4)
  have t10 := tot 10
  have second : 2 ≤ s.c (e 0) 10 := by omega
  have tall := tot 60000
  have tail1_0 := test ok small (by decide) (by decide) 1 60000 60000 60000 59996 4 0 0 60000
    ![1,0,0,0,0] ![1,14999,15000,15000,15000] ![1,14999,15000,15000,15000] ![1,14999,15000,15000,15000]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (e 0)
  have cap0at60000 : s.c (e 0) 60000 ≤ 6900 := by clear * - tail1_0 first0; omega
  have tail2_1 := test ok small (by decide) (by decide) 2 60000 60000 60000 59997 3 0 0 60000
    ![1,1,0,0,0] ![1,1,19998,20000,20000] ![1,1,19998,20000,20000] ![1,1,19998,20000,20000]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (e 1)
  have cap1at60000 : s.c (e 1) 60000 ≤ 9200 := by clear * - tail2_1 first1; omega
  have tail3_2 := test ok small (by decide) (by decide) 3 60000 60000 60000 59998 2 0 0 60000
    ![1,1,1,0,0] ![1,1,1,29997,30000] ![1,1,1,29997,30000] ![1,1,1,29997,30000]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (e 2)
  have cap2at60000 : s.c (e 2) 60000 ≤ 13800 := by clear * - tail3_2 first2; omega
  have tail0_3 := test ok small (by decide) (by decide) 60000 60000 60000 60000 5 0 0 0 60000
    ![12000,12000,12000,12000,12000] ![12000,12000,12000,12000,12000] ![12000,12000,12000,12000,12000] ![12000,12000,12000,12000,12000]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (e 3)
  have cap3at60000 : s.c (e 3) 60000 ≤ 17519 := by clear * - tail0_3 ; omega
  have tail5_4 := test ok small (by decide) (by decide) 6 60000 60000 60000 59996 4 0 0 120000
    ![2,1,1,1,1] ![2,14995,15001,15001,15001] ![2,14995,15001,15001,15001] ![2,14995,15001,15001,15001]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (e 4)
  have cap4at60000 : s.c (e 4) 60000 ≤ 13801 := by clear * - tail5_4 pairPick; omega
  have low0 : 5600 ≤ s.c (e 0) 60000 := by clear * - tall cap1at60000 cap2at60000 cap3at60000 cap4at60000; omega
  have low1 : 7900 ≤ s.c (e 1) 60000 := by clear * - tall cap0at60000 cap2at60000 cap3at60000 cap4at60000; omega
  have low2 : 12500 ≤ s.c (e 2) 60000 := by clear * - tall cap0at60000 cap1at60000 cap3at60000 cap4at60000; omega
  have low3 : 16250 ≤ s.c (e 3) 60000 := by clear * - tall cap0at60000 cap1at60000 cap2at60000 cap4at60000; omega
  have low4 : 12500 ≤ s.c (e 4) 60000 := by clear * - tall cap0at60000 cap1at60000 cap2at60000 cap3at60000; omega
  have k27i2_1 := test ok small (by decide) (by decide) 2 27 60000 60000 480000 59998 2 0 540000
    ![1,1,0,0,0] ![1,1,9,8,8] ![1,1,9,29981,30008] ![1,1,9,29981,30008]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (e 1)
  have k27i3_2 := test ok small (by decide) (by decide) 3 27 27 27 11 1 0 0 12
    ![1,1,1,0,0] ![1,1,1,12,12] ![1,1,1,12,12] ![1,1,1,12,12]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (e 2)
  have k27i0_3 := test ok small (by decide) (by decide) 27 60000 60000 60000 59997 3 0 0 360000
    ![6,6,5,5,5] ![6,6,19978,20005,20005] ![6,6,19978,20005,20005] ![6,6,19978,20005,20005]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (e 3)
  have k27i5_4 := test ok small (by decide) (by decide) 6 27 60000 60000 300000 59997 3 0 720000
    ![2,1,1,1,1] ![2,7,6,6,6] ![2,7,19979,20006,20006] ![2,7,19979,20006,20006]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (e 4)
  have cap1at27 : s.c (e 1) 27 ≤ 4 := by clear * - k27i2_1 first1 low1; omega
  have cap2at27 : s.c (e 2) 27 ≤ 6 := by clear * - k27i3_2 first2 low2; omega
  have cap3at27 : s.c (e 3) 27 ≤ 7 := by clear * - k27i0_3 low3; omega
  have cap4at27 : s.c (e 4) 27 ≤ 6 := by clear * - k27i5_4 pairPick low4; omega
  have t27 := tot 27
  have fourth : 4 ≤ s.c (e 0) 27 := by clear * - t27 cap1at27 cap2at27 cap3at27 cap4at27; omega
  have splitRow_0 := test ok small (by decide) (by decide) 1 10 27 60000 1740000 60000 299999 1 2100000
    ![1,0,0,0,0] ![1,5,4,0,0] ![1,6,6,7,7] ![1,6,59979,7,7]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (e 0)
  have splitCap : s.c (e 0) 60000 ≤ 6003 := by clear * - first0 second fourth splitRow_0; omega
  have strong : 17100 ≤ s.c (e 3) 60000 := by clear * - tall splitCap cap1at60000 cap2at60000 cap4at60000; omega
  have k106i2_1 := test ok small (by decide) (by decide) 2 106 60000 60000 2040000 59999 1 0 2100000
    ![1,1,0,0,0] ![1,1,35,35,34] ![1,1,35,35,59928] ![1,1,35,35,59928]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (e 1)
  have k106i3_2 := test ok small (by decide) (by decide) 3 106 60000 60000 3060000 59999 1 0 3120000
    ![1,1,1,0,0] ![1,1,1,52,51] ![1,1,1,52,59945] ![1,1,1,52,59945]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (e 2)
  have k106i0_3 := test ok small (by decide) (by decide) 106 60000 60000 60000 59996 4 0 0 1320000
    ![22,21,21,21,21] ![22,14915,15021,15021,15021] ![22,14915,15021,15021,15021] ![22,14915,15021,15021,15021]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (e 3)
  have k106i5_4 := test ok small (by decide) (by decide) 6 106 106 106 24 1 0 0 50
    ![2,1,1,1,1] ![2,26,26,26,26] ![2,26,26,26,26] ![2,26,26,26,26]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (e 4)
  have cap1at106 : s.c (e 1) 106 ≤ 16 := by clear * - k106i2_1 first1 low1; omega
  have cap2at106 : s.c (e 2) 106 ≤ 24 := by clear * - k106i3_2 first2 low2; omega
  have cap3at106 : s.c (e 3) 106 ≤ 30 := by clear * - k106i0_3 strong; omega
  have cap4at106 : s.c (e 4) 106 ≤ 24 := by clear * - k106i5_4 pairPick low4; omega
  have t106 := tot 106
  have twelfth : 12 ≤ s.c (e 0) 106 := by clear * - t106 cap1at106 cap2at106 cap3at106 cap4at106; omega
  have lastRow_0 := test ok small (by decide) (by decide) 1 10 27 106 2291 79 394 1 2765
    ![1,0,0,0,0] ![1,5,4,0,0] ![1,6,6,7,7] ![1,6,85,7,7]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (e 0)
  clear * - first0 second fourth twelfth lastRow_0
  omega

theorem exact5 : IsLeast {r : ℝ | ∃ s : Schedule 5, achieves s r} (73/50) :=
  ⟨upper5, fun _ ⟨_,ok⟩ => lower5 ok⟩

theorem optimal5 : IsLeast {r : ℝ | ∃ a : ℕ → Fin 5, competitive a r} (73/50) := by
  rw [feasible]
  exact exact5

#print axioms optimal5
end OrdinalSched
