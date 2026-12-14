import J96
namespace A239428.Thin
open OMA.S_oeis_a239428 Finset Sift Frequency Translates Partial Filter Asymmetric Collision
open Triple (order base)
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C L M J q a₀ s K v Z R : ℕ} {A U B T E : Finset ℕ}

open Moment

theorem no_collision (hd : v < d) (hy : d ≤ Y) :
    Moment.rest (4*Y) Z (Moment.allowed (4*Y) Z d v) = 1 := by
  have he : primes (4*Y) Z \ Moment.allowed (4*Y) Z d v = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro p hp
    obtain ⟨hp,hq⟩ := mem_sdiff.mp hp
    have hl := (prime_info.mp hp).2.1
    apply hq
    refine mem_sdiff.mpr ⟨hp,?_⟩
    intro ha
    simp only [Moment.excluded,mem_union,mem_inter] at ha
    rcases ha with ((⟨_,h⟩|⟨_,h⟩)|⟨_,h⟩) <;>
      have := Nat.le_of_dvd (by omega) (Nat.mem_primeFactors.mp h).2.1 <;> omega
  rw [Moment.rest,he,prod_empty]

theorem base_lower (hy : 8 ≤ 4*Y) (hk : order Y = k) :
    1 ≤ 2000*((k:ℝ)+1)*base (4*Y) := by
  have hh := Sift.factor_lower hy
  rw [← Triple.base_sq,← Triple.base_sq,Coarse.base_eight] at hh
  have ht : 1+10*log (↑(4*Y:ℕ)) ≤ 100*((k:ℝ)+1) := by
    have hp : 0 < Y := by omega
    have h := Partial.weight_upper (show 1 ≤ Y by omega)
    rw [hk] at h
    refine le_trans ?_ h
    unfold Frequency.weight
    gcongr
    · unfold Triple.large;omega
  have hg := Triple.base_pos (4*Y)
  have hl := Real.log_natCast_nonneg (4*Y)
  have hb : (8:ℝ)/35 ≤ 4*(1+10*log (↑(4*Y:ℕ)))*base (4*Y) := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
    linarith only [hh]
  linarith only [hb,mul_le_mul_of_nonneg_right ht hg.le]

theorem row_uniform (hg : Moment.Gate A N Z v) (hy : 8 ≤ 4*Y) (hz : 4*Y ≤ Z)
    (hn : Z^160 ≤ N) (hd : v < d) (hu : d ≤ Y) (hk : order Y = k)
    (hm : (H:ℝ) ≤ (1000*log Z)^2) :
    (Moment.rows A d).card*H^2 ≤ 2^90*N*(k+1)^4 := by
  have he := Moment.rows_le hg hy hz hn (by omega) hd
  rw [no_collision hd hu,mul_one] at he
  have ht := base_lower hy hk
  have hp := Real.log_natCast_nonneg Z
  have hl : (H:ℝ)^2 ≤ (2^21*((k:ℝ)+1))^4 * (base (4*Y)*log Z)^4 := by
    have hb : (1000:ℝ)*log Z ≤ 2^21*((k:ℝ)+1)*(base (4*Y)*log Z) := by
      linarith only [mul_le_mul_of_nonneg_right ht hp,hp]
    rw [← mul_pow]
    exact (pow_le_pow_left₀ (by positivity) hm 2).trans
      (by rw [← pow_mul];exact pow_le_pow_left₀ (by positivity) hb 4)
  have hf : ((Moment.rows A d).card:ℝ)*H^2 ≤ 2^90*N*((k:ℝ)+1)^4 := by
    linarith only [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) (Moment.rows A d).card),
      mul_le_mul_of_nonneg_left he (show 0 ≤ (2^21*((k:ℝ)+1))^4 by positivity),
      show 0 ≤ (N:ℝ)*((k:ℝ)+1)^4 by positivity]
  exact_mod_cast hf

end
end A239428.Thin
