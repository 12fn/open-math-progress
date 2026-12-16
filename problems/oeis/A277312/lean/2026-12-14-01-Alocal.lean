import Alight
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma Light.of_bound (s : ℕ → ℕ → Finset ℕ) (D : ℝ) (hd : 0 < D)
    (hs : ∀ R Y : ℕ, 2 ≤ Y →
      (threshold R:ℝ) * (s R Y).card ≤ D * Y * (1 + Real.log Y)^2) : Light s := by
  intro C hc
  filter_upwards [log_size_upper,scale_poly (C := 4*C*D) (by positivity),
    log_size_top.eventually (eventually_ge_atTop 1),eventually_ge_atTop 1] with
    R hu ht h1 hR Y hY hy
  let L := Real.log (sizeR R)
  have h0 : 0 < L := lt_of_lt_of_le zero_lt_one h1
  have hpow : L^4 ≤ threshold R := by
    refine (pow_le_pow_left₀ h0.le hu _).trans ?_
    unfold threshold
    rw [← pow_mul,show 5*R*4 = 20*R by omega,Nat.cast_pow,Nat.cast_ofNat]
  have hy2 : 2 ≤ Y := by have := block_lower hR; have := level_ge R; omega
  have hbound : L^4 * ((s R Y).card:ℝ) ≤ D * Y * (2*L)^2 := by
    refine (mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg _)).trans ((hs R Y hy2).trans ?_)
    have hlog : Real.log Y ≤ L := Real.log_le_log (by positivity) (by exact_mod_cast hy)
    have hl : 1+Real.log Y ≤ 2*L := by unfold L at *; linarith
    have hl' := Real.log_nonneg (by exact_mod_cast (show 1 ≤ Y by omega) : (1:ℝ) ≤ Y)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hl _) (by positivity)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < L^3)
  change 4*C*D*(R:ℝ)^2 ≤ L at ht
  change L^3*(C*(R:ℝ)^2*L*((s R Y).card:ℝ)) ≤ _
  nlinarith only [mul_le_mul_of_nonneg_left hbound (show 0 ≤ C*(R:ℝ)^2 by positivity),
    mul_le_mul_of_nonneg_right ht (show 0 ≤ (Y:ℝ)*L^2 by positivity)]

lemma overlap_light : Light (fun R Y => overlap Y (threshold R)) := by
  apply Light.of_bound _ 1 (by norm_num)
  intro R Y _
  rw [one_mul,mul_comm]
  exact (le_div_iff₀ (by unfold threshold; positivity)).mp
    (overlap_count (by unfold threshold; positivity) _)

lemma crowded_light : Light (fun R Y => crowded Y R) := by
  apply Light.of_bound _ (Real.exp 4 ^ 2) (by positivity)
  intro R Y hx
  have ht : (threshold R:ℝ) ≤ (2:ℝ)^(40*R) := by
    unfold threshold
    exact_mod_cast Nat.pow_le_pow_right (show 0 < 2 by decide) (show 20*R ≤ 40*R by omega)
  exact (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _)).trans
    ((crowded_count hx R).trans (le_of_eq (by ring)))

lemma gap_regular (j : ℕ) :
    Regular fun _ p => ∀ k < p^2, k - carmichael k = p → p^j < (k-p)^(j+1) := by
  refine ⟨_,(crowded_light.union overlap_light).image (fun k => k - carmichael k),?_⟩
  filter_upwards [eventual_exponent j,eventually_ge_atTop 1] with
    R he hr p hpr hsc Y h2p hy hout k hk heq
  have hv := scale_prime hsc hr
  have h2 := (level_ge R).trans_lt hv
  obtain ⟨hpk,ho,hs,hn⟩ := witness_shape hpr (by omega) hk heq
  have hl := two_lam_lt (by omega) ho hs hn
  have hnot : k ∉ crowded Y R ∪ overlap Y (threshold R) :=
    fun hm => hout (mem_image.mpr ⟨k,hm,heq⟩)
  rw [mem_union,not_or] at hnot
  have hg := gap_lower (X := Y) hr hs ho (by omega) hnot.1 hnot.2
  rw [show k-p = carmichael k by omega]
  apply Nat.lt_of_mul_lt_mul_right (a := p)
  have hpos := pow_pos (lam_pos (show 0 < k by omega)) (j+1)
  calc
    p^j*p = p^(j+1) := (pow_succ ..).symm
    _ ≤ (2^(32040*R^3) * carmichael k)^(j+1) := Nat.pow_le_pow_left (hpk.le.trans hg) _
    _ = (carmichael k)^(j+1) * (2^(32040*R^3))^(j+1) := by rw [mul_pow,mul_comm]
    _ < _ := Nat.mul_lt_mul_of_pos_left (he.trans hv) hpos

#print axioms gap_regular
