namespace A280443
lemma first_drop (E c : ℕ → ℚ) (hE0 : E 0 = 1)
    (hE : ∀ n : ℕ, 1 ≤ n →
      ∑ k ∈ Finset.range (n+1), ((Nat.choose (2*n) (2*k):ℕ):ℚ) * E k = 0)
    (hc0 : c 0 = 1)
    (hc : ∀ n : ℕ, 1 ≤ n →
      (n:ℚ) * c n = ∑ k ∈ Finset.Icc 1 n,
        (k:ℚ) * ((-1)^k * E k / (2*k:ℚ)) * c (n-k)) :
    ratio (c 7) (2*7).factorial = 11 ∧ ratio (c 8) (2*8).factorial = 1 := by
  have he1 : E 1 = -1 := by
    have h := hE 1 (by omega)
    norm_num [Finset.sum_range_succ, Nat.choose, hE0] at h
    linarith
  have he2 : E 2 = 5 := by
    have h := hE 2 (by omega)
    norm_num [Finset.sum_range_succ, Nat.choose, hE0, he1] at h
    linarith
  have he3 : E 3 = -61 := by
    have h := hE 3 (by omega)
    norm_num [Finset.sum_range_succ, Nat.choose, hE0, he1, he2] at h
    linarith
  have he4 : E 4 = 1385 := by
    have h := hE 4 (by omega)
    norm_num [Finset.sum_range_succ, Nat.choose, hE0, he1, he2, he3] at h
    linarith
  have he5 : E 5 = -50521 := by
    have h := hE 5 (by omega)
    norm_num [Finset.sum_range_succ, Nat.choose, hE0, he1, he2, he3, he4] at h
    linarith
  have he6 : E 6 = 2702765 := by
    have h := hE 6 (by omega)
    norm_num [Finset.sum_range_succ, Nat.choose, hE0, he1, he2, he3, he4, he5] at h
    linarith
  have he7 : E 7 = -199360981 := by
    have h := hE 7 (by omega)
    norm_num [Finset.sum_range_succ, Nat.choose, hE0, he1, he2, he3, he4, he5, he6] at h
    linarith
  have he8 : E 8 = 19391512145 := by
    have h := hE 8 (by omega)
    norm_num [Finset.sum_range_succ, Nat.choose, hE0, he1, he2, he3, he4, he5, he6, he7] at h
    linarith
  have hc1 : c 1 = 1/2 := by
    have h := c_recurrence E c hc 0
    norm_num [Finset.sum_range_succ, hc0, he1] at h
    linarith
  have hc2 : c 2 = 11/8 := by
    have h := c_recurrence E c hc 1
    norm_num [Finset.sum_range_succ, hc0, he1, he2, hc1] at h
    linarith
  have hc3 : c 3 = 173/16 := by
    have h := c_recurrence E c hc 2
    norm_num [Finset.sum_range_succ, hc0, he1, he2, he3, hc1, hc2] at h
    linarith
  have hc4 : c 4 = 22931/128 := by
    have h := c_recurrence E c hc 3
    norm_num [Finset.sum_range_succ, hc0, he1, he2, he3, he4, hc1, hc2, hc3] at h
    linarith
  have hc5 : c 5 = 1319183/256 := by
    have h := c_recurrence E c hc 4
    norm_num [Finset.sum_range_succ, hc0, he1, he2, he3, he4, he5, hc1, hc2, hc3, hc4] at h
    linarith
  have hc6 : c 6 = 233526463/1024 := by
    have h := c_recurrence E c hc 5
    norm_num [Finset.sum_range_succ, hc0, he1, he2, he3, he4, he5, he6, hc1, hc2, hc3, hc4, hc5] at h
    linarith
  have hc7 : c 7 = 29412432709/2048 := by
    have h := c_recurrence E c hc 6
    norm_num [Finset.sum_range_succ, hc0, he1, he2, he3, he4, he5, he6, he7, hc1, hc2, hc3, hc4, hc5, hc6] at h
    linarith
  have hc8 : c 8 = 39959591850371/32768 := by
    have h := c_recurrence E c hc 7
    norm_num [Finset.sum_range_succ, hc0, he1, he2, he3, he4, he5, he6, he7, he8, hc1, hc2, hc3, hc4, hc5, hc6, hc7] at h
    linarith
  norm_num [ratio, hc7, hc8, Nat.factorial]
end A280443
