import Alocal
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

theorem band_regular (a B j N : ℕ) :
    Regular fun _ p => p > N ∧ p.Prime ∧
      ∀ k < p^2, k - carmichael k = p → Band a B j p k := by
  obtain ⟨S,hS,hmass⟩ := primes_mass (10*((a+1:ℕ):ℝ)+2)
  let T := S ∪ Nat.primesLE B
  have hT : ∀ l ∈ T, Nat.Prime l := by
    intro l hl
    rcases mem_union.mp hl with h|h
    · exact hS l h
    · exact (Nat.mem_primesLE.mp h).2
  obtain ⟨s,hs,htyp⟩ := (many_regular T hT).and (gap_regular j)
  refine ⟨s,hs,?_⟩
  filter_upwards [eventually_gt_atTop S.card,
    level_tendsto.eventually (eventually_ge_atTop (B+N+16)),
    htyp,log_size_upper,eventually_ge_atTop 1] with R hr hb hh hu hR p hpr hsc Y h2p hy hnot
  obtain ⟨h,hgap⟩ := hh p hpr hsc Y h2p hy hnot
  have hp := scale_prime hsc hR
  have ht := (Real.log_le_log (by exact_mod_cast hpr.pos : 0 < (p:ℝ))
    (by exact_mod_cast (show p ≤ sizeR R by omega) : (p:ℝ) ≤ sizeR R)).trans hu
  refine ⟨by omega,hpr,?_⟩
  intro k hk he
  have hc := h k hk he
  obtain ⟨hpk,ho,hs,hn⟩ := witness_shape hpr (by omega) hk he
  have hkl := two_lam_lt (by omega) ho hs hn
  have hdiff : k-p = carmichael k := by omega
  have hdiff' : (k:ℝ)-p = carmichael k := by
    rw [← Nat.cast_sub hpk.le, hdiff]
  refine ⟨hpk,ho,hs,hgap k hk he,?_,?_⟩
  · have h2 : 2 ≤ Real.log p := by
      have hx := Real.log_le_log (by norm_num : (0:ℝ) < 2^4)
        (by exact_mod_cast (show 2^4 ≤ p by omega) : (2:ℝ)^4 ≤ p)
      rw [Real.log_pow] at hx; norm_num at hx
      linarith [Real.log_two_gt_d9]
    have hl := log_loss_large hS hmass hr (k := k) fun l hl => hc l (mem_union_left _ hl)
    have hk2 : (k:ℝ) < 2*p := by exact_mod_cast (show k < 2*p by omega)
    have hlep : (loss S k:ℝ)*carmichael k ≤ k := by exact_mod_cast loss_le hs ho hS
    have hd : 2 * Real.log p ^ a < (loss S k:ℝ) := calc
      _ ≤ Real.log p * Real.log p ^ a :=
        mul_le_mul_of_nonneg_right h2 (pow_nonneg (by linarith) _)
      _ = Real.log p ^ (a+1) := (pow_succ' ..).symm
      _ ≤ ((2:ℝ)^(5*R))^(a+1) := pow_le_pow_left₀ (by linarith) ht _
      _ < _ := hl
    rw [hdiff']
    linarith only [mul_le_mul_of_nonneg_right hd.le (Nat.cast_nonneg (α:=ℝ) (carmichael k)),hlep,hk2]
  · intro l hl hprl
    have h1 := hc l (mem_union_right _ (Nat.mem_primesLE.mpr ⟨hl,hprl⟩))
    have hcnt : 0 < cnt l k := by
      by_contra! hz
      rw [show cnt l k = 0 by omega,mul_zero] at h1
      omega
    have hd := divides_lam ho hprl hcnt
    refine ⟨hdiff.symm ▸ hd,fun hd' => ?_⟩
    have heq := (Nat.prime_dvd_prime_iff_eq hprl hpr).mp (show l ∣ p from he ▸ Nat.dvd_sub hd' hd)
    omega


theorem band_summable (a B j N : ℕ) :
    Summable (badWeight fun _ p => p > N ∧ p.Prime ∧
      ∀ k < p^2, k - carmichael k = p → Band a B j p k) :=
  (band_regular a B j N).summable

#print axioms band_summable
