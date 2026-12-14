import DBT
import DS
open OMA.S_oeis_a259899 OMA.R_oeis_a259899_R1 Finset Real Filter Topology
namespace HeightSwitch.Wide
noncomputable section
namespace Lattice
open _root_.HeightSwitch.Wide.Bounds

lemma grid_prefix {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (h : ℕ) (hh : 100 < h) (hu : h+2 < limit) : 0.18 ≤ grid (K^2) h := by
  obtain ⟨hs,hq⟩ := fine_bounds hk hm
  have hl : 103 ≤ h+2 := Nat.add_le_add_right (show 101 ≤ h from hh) 2
  have H : Safe (h+2) 0 8023 :=
    Safe.join (block_safe band0 (h+2)) (Safe.join (block_safe band300 (h+2)) (Safe.join (block_safe band600 (h+2)) (Safe.join (block_safe band900 (h+2)) (Safe.join (block_safe band1200 (h+2)) (Safe.join (block_safe band1500 (h+2)) (Safe.join (block_safe band1800 (h+2)) (Safe.join (block_safe band2100 (h+2)) (Safe.join (block_safe band2400 (h+2)) (Safe.join (block_safe band2700 (h+2)) (Safe.join (block_safe band3000 (h+2)) (Safe.join (block_safe band3300 (h+2)) (Safe.join (block_safe band3600 (h+2)) (Safe.join (block_safe band3900 (h+2)) (Safe.join (block_safe band4200 (h+2)) (Safe.join (block_safe band4500 (h+2)) (Safe.join (block_safe band4800 (h+2)) (Safe.join (block_safe band5100 (h+2)) (Safe.join (block_safe band5400 (h+2)) (Safe.join (block_safe band5700 (h+2)) (Safe.join (block_safe band6000 (h+2)) (Safe.join (block_safe band6300 (h+2)) (Safe.join (block_safe band6600 (h+2)) (Safe.join (block_safe band6900 (h+2)) (Safe.join (block_safe band7200 (h+2)) (Safe.join (block_safe band7500 (h+2)) (block_safe band7800 (h+2)))))))))))))))))))))))))))
  have hl' : start 0 ≤ (h+2)^2 := Nat.pow_le_pow_left hl 2
  have hu' := (Nat.pow_le_pow_left (by omega : h+2 ≤ limit-1) 2).trans_lt cover_end
  exact le_of_not_gt (fun ht => H hl' hu' _ _ hs hq (threat_of_small hk hm h hh ht))

lemma known_prefix {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {h : ℕ} (hh : 1 ≤ h) (hu : h+2 < limit) {n : ℕ} (hn : h < n)
    (hwin : dyckHeightCount n h < dyckHeightCount n (h+1)) :
    boundary (K^2) (shiftQ (K^2)) h ≤ n := by
  by_cases ht : h ≤ 100
  · exact (win_of_check hk hm n h hh hn (verified_prefix h hh ht)).mp hwin
  have hl : 100 < h := lt_of_not_ge ht
  have he := (late_iff hk hm hl).mp ((late_bounds hk hm hl).2 (grid_prefix hk hm h hl hu))
  by_contra! hlt
  have hf : n ≤ previous (K^2) h := by unfold previous; exact Nat.le_sub_one_of_lt hlt
  exact (higher_later n _ h hh hn hf hwin).not_ge he

theorem long_prefix {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n : ℕ) (hn : 1 ≤ n) (hu : K^2*(n+1:ℕ)+shiftQ (K^2) < (limit:ℝ)^2) :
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
  have hlim : h+2 < limit := by
    have ht : (h:ℝ)+2 < limit := lt_of_pow_lt_pow_left₀ 2 (Nat.cast_nonneg _) hs
    exact_mod_cast ht
  have hd : boundary (K^2) (shiftQ (K^2)) h ≤ n := by
    by_cases ht : 1 ≤ h
    · have ht' : h < modalHeight n := by exact_mod_cast he
      have hh := mode_strict n h hn ht ht'
      rw [show modalHeight n = h+1 by unfold h; omega] at hh
      exact known_prefix hk hm ht hlim (ht'.trans_le hb) hh
    · rw [boundary_le hp]
      have hz : (h:ℝ) = 0 := by exact_mod_cast (by omega : h = 0)
      have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
      rw [hz]
      nlinarith only [hn',(scale_bounds hk hm).1,hq.1]
  have ht : (h:ℤ) < guess (K^2) n := hf.mp hd
  unfold h at ht
  omega
set_option exponentiation.threshold 1200 in
theorem certified_1000 {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n : ℕ) (hn : 1 ≤ n) (hu : n ≤ (10^200)^5) :
    0 ≤ K^2*n + shiftQ (K^2) ∧ (modalHeight n : ℤ) = ⌊√(K^2*n+shiftQ (K^2)) - 1⌋ := by
  have hq := shift_range hk hm
  have hq' : 0 < shiftQ (K^2) := by linarith
  refine ⟨by positivity,long_prefix hk hm n hn ?_⟩
  have hh : (18:ℝ)*(10^249)^2*10 ≤ limit := by exact_mod_cast covered.le
  have hl : (n:ℝ) ≤ (10^200)^5 := by exact_mod_cast hu
  have he := mul_le_mul_of_nonneg_right (scale_bounds hk hm).2 (Nat.cast_nonneg (α := ℝ) (n+1))
  have h1 := pow_le_pow_left₀ (by norm_num) hh 2
  rw [Nat.cast_succ] at he ⊢

  have ht : (3:ℝ)*(10^200)^5+7 < (18*(10^249)^2*10)^2 := by norm_num
  have ht' := ht.trans_le (pow_le_pow_left₀ (by norm_num) hh 2)
  linarith only [ht',hl,he,hq.2]

set_option exponentiation.threshold 4500 in
theorem certified_4096 {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n : ℕ) (hn : 1 ≤ n) (hu : n ≤ (10^128)^32) :
    0 ≤ K^2*n + shiftQ (K^2) ∧ (modalHeight n : ℤ) = ⌊√(K^2*n+shiftQ (K^2)) - 1⌋ := by
  have hq := shift_range hk hm
  have hq' : 0 < shiftQ (K^2) := by linarith
  refine ⟨by positivity,long_prefix hk hm n hn ?_⟩
  have hh : (18:ℝ)*(10^204)^10*10^7 ≤ limit := by exact_mod_cast deep.le
  have hl : (n:ℝ) ≤ (10^128)^32 := by exact_mod_cast hu
  have he := mul_le_mul_of_nonneg_right (scale_bounds hk hm).2 (Nat.cast_nonneg (α := ℝ) (n+1))
  have h1 := pow_le_pow_left₀ (by norm_num) hh 2
  rw [Nat.cast_succ] at he ⊢

  have ht : (3:ℝ)*(10^128)^32+7 < (18*(10^204)^10*10^7)^2 := by norm_num
  have ht' := ht.trans_le (pow_le_pow_left₀ (by norm_num) hh 2)
  linarith only [ht',hl,he,hq.2]

end Lattice
end
end HeightSwitch.Wide
