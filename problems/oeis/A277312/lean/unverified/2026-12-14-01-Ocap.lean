import Orare
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


def superRich (R Y : ℕ) := (Nat.primesLE Y).filter fun q => 300*R < cardFactors (q-1)

lemma super_bound : ∀ᶠ R : ℕ in atTop, ∀ Y ≤ sizeR R,
    Real.exp (10*R) * mass (superRich R Y) ≤ 1 := by
  obtain ⟨A,hA,ha⟩ := ap_mass_exists
  filter_upwards [ha,prime_mass_scale,eventually_ge_atTop 1,
    log_error (c:=1) one_pos (Real.log A + (1/10+(1/10)^2)*(7+costOffset))]
      with R hb hp hr he Y hy
  have hs : superRich R Y ⊆ Nat.primesLE (sizeR R) := by
    intro q hq
    obtain ⟨h,hp⟩ := Nat.mem_primesLE.mp (mem_filter.mp hq).1
    exact Nat.mem_primesLE.mpr ⟨h.trans hy,hp⟩
  have hh : ∀ q ∈ superRich R Y, (300:ℝ)*R ≤ cardFactors (q-1) :=
    fun q hq => by exact_mod_cast (mem_filter.mp hq).2.le
  refine (mul_le_mul_of_nonneg_left (omega_tail (t:=1/10) (by norm_num) (by norm_num)
    (by positivity) hb hs hh) (Real.exp_pos _).le).trans ?_
  rw [← Real.log_le_log_iff (by positivity) one_pos,Real.log_mul (by positivity)
    (by positivity),Real.log_exp,Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_exp,Real.log_one]
  change primeRank (sizeR R) ≤ _ at hp
  linarith [log_nat_nonneg R,Nat.cast_nonneg (α:=ℝ) R]

lemma superRich_light : Light fun R Y => (superRich R Y).biUnion (mults Y) := by
  intro C hc
  filter_upwards [light_factor hc,super_bound] with R hf ht Y _ hy
  have hh : (((superRich R Y).biUnion (mults Y)).card:ℝ) ≤ Y * mass (superRich R Y) := by
    refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
    rw [Nat.cast_sum,mass,mul_sum]
    apply sum_le_sum
    intro q hq
    have hp := (Nat.mem_primesLE.mp (mem_filter.mp hq).1).2.pos
    have hc : (mults Y q).card ≤ Y / q := card_image_le.trans (Nat.card_multiples ..).le
    rw [mul_one_div,le_div_iff₀ (by positivity)]
    exact_mod_cast (Nat.le_div_iff_mul_le hp).mp hc
  refine (mul_le_mul hf hh (by positivity) (Real.exp_pos _).le).trans ?_
  rw [mul_left_comm]
  exact mul_le_of_le_one_right (by positivity) (ht Y hy)
#print axioms superRich_light
lemma omega_cap :
    Regular fun R p => ∀ k < p^2, k - carmichael k = p →
      ∀ q ∈ k.primeFactors, cardFactors (q-1) ≤ 300*R := by
  refine ⟨_,superRich_light.image gapPrime,?_⟩
  filter_upwards [eventually_ge_atTop 1] with R hr p hp hs Y hY hy hout k hk he q hq
  have h2 := (level_ge R).trans_lt (scale_prime hs hr)
  obtain ⟨hpk,ho,hsq,hn⟩ := witness_shape hp h2.ne' hk he
  have ht := two_lam_lt (by omega) ho hsq hn
  by_contra! h
  have hle : q ≤ Y := (Nat.le_of_mem_primeFactors hq).trans (by omega)
  refine hout (mem_image.mpr ⟨k,mem_biUnion.mpr ⟨q,mem_filter.mpr
    ⟨Nat.mem_primesLE.mpr ⟨hle,Nat.prime_of_mem_primeFactors hq⟩,h⟩,?_⟩,he⟩)
  refine mem_image.mpr ⟨k-1,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩,by omega⟩
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k)]
  exact Nat.dvd_of_mem_primeFactors hq


#print axioms omega_cap
end OMA.A277312
