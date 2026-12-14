import Fast
namespace HeightSwitch.Extend.Fast
open Real Finset OMA.S_oeis_a259899 Data
open HeightSwitch.Lattice (threat_of_small)
noncomputable section
variable [Data] [Precision]
variable (hv : Valid) (fuel : ℕ)
include hv

lemma grid_prefix {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (h : ℕ) (hh : 100 < h) (hu : (h+2)^2 < (limit fuel)) : 0.18 ≤ grid (K^2) h := by
  obtain ⟨hs,hq⟩ := fine_bounds hv hk hm
  unfold limit at hu
  have hl : 103 ≤ h+2 := Nat.add_le_add_right (show 101 ≤ h from hh) 2
  exact le_of_not_gt (fun ht => scan_safe hs hq initial (103^2) fuel (h+2)
    (by decide) (Nat.pow_le_pow_left hl 2) hu (threat_of_small hk hm h hh ht))

lemma known_prefix {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {h : ℕ} (hh : 1 ≤ h) (hu : (h+2)^2 < (limit fuel)) {n : ℕ} (hn : h < n)
    (hwin : dyckHeightCount n h < dyckHeightCount n (h+1)) :
    boundary (K^2) (shiftQ (K^2)) h ≤ n := by
  by_cases ht : h ≤ 100
  · exact (win_of_check hk hm n h hh hn (verified_prefix h hh ht)).mp hwin
  have hl : 100 < h := lt_of_not_ge ht
  have he := (late_iff hk hm hl).mp ((late_bounds hk hm hl).2 (grid_prefix hv fuel hk hm h hl hu))
  by_contra! hlt
  have hf : n ≤ previous (K^2) h := by unfold previous; exact Nat.le_sub_one_of_lt hlt
  exact (higher_later n _ h hh hn hf hwin).not_ge he

theorem long_prefix {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n : ℕ) (hn : 1 ≤ n) (hu : K^2*(n+1:ℕ)+shiftQ (K^2) < ((limit fuel):ℝ)) :
    (modalHeight n:ℤ) = guess (K^2) n := by
  have hp := sq_pos_of_pos hk
  have hq := shift_range hk hm
  have hq' : 0 < shiftQ (K^2) := by linarith
  obtain ⟨hl,hr⟩ := all_rows hk hm n hn
  refine le_antisymm ?_ hl
  obtain ⟨ha,hb,_⟩ := mode_spec n hn
  let h := modalHeight n - 1
  have he : (h:ℤ) < modalHeight n := by unfold h; omega
  have hf := floor_boundary (q := shiftQ (K^2)) hp n h (by positivity)
  have hg := (floor_boundary (q := shiftQ (K^2)) hp (n+1) h (by positivity)).mpr (he.trans_le hr)
  have hs := ((boundary_le hp _ _).mp hg).trans_lt hu
  have hlim : (h+2)^2 < limit fuel := by exact_mod_cast hs
  have hd : boundary (K^2) (shiftQ (K^2)) h ≤ n := by
    by_cases ht : 1 ≤ h
    · have ht' : h < modalHeight n := by exact_mod_cast he
      have hh := mode_strict n h hn ht ht'
      rw [show modalHeight n = h+1 by unfold h; omega] at hh
      exact known_prefix hv fuel hk hm ht hlim (ht'.trans_le hb) hh
    · rw [boundary_le hp]
      have hz : (h:ℝ) = 0 := by exact_mod_cast (by omega : h = 0)
      have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
      rw [hz]
      nlinarith [(scale_bounds hk hm).1]
  have ht : (h:ℤ) < guess (K^2) n := hf.mp hd
  unfold h at ht
  omega

theorem certify {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {N : ℕ} (hc : 3*N+7 < (limit fuel))
    (n : ℕ) (hn : 1 ≤ n) (hu : n ≤ N) :
    0 ≤ K^2*n + shiftQ (K^2) ∧ (modalHeight n : ℤ) = ⌊√(K^2*n+shiftQ (K^2)) - 1⌋ := by
  have hq := shift_range hk hm
  have hq' : 0 < shiftQ (K^2) := by linarith
  refine ⟨by positivity,long_prefix hv fuel hk hm n hn ?_⟩
  have he := mul_le_mul_of_nonneg_right (scale_bounds hk hm).2 (Nat.cast_nonneg (α := ℝ) (n+1))
  have hx : 3*(N:ℝ)+7 < (limit fuel:ℝ) := by exact_mod_cast hc
  have ht : (n:ℝ) ≤ N := by exact_mod_cast hu
  rw [Nat.cast_succ] at he ⊢
  linarith only [ht,hx,he,hq.2]
end
end HeightSwitch.Extend.Fast
