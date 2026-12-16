import Imult
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


lemma high_omega_count {S : Finset ℕ} {X : ℕ} {z H : ℝ} (hs : S ⊆ Icc 1 X)
    (hz : 0 ≤ z) (hh : ∀ n ∈ S, H ≤ (n.primeFactors.card : ℝ)) :
    Real.exp (H*Real.log (1+z) - z*primeRank X) * S.card ≤ X := by
  have hc := divisor_moment hs (fun _ => z) (fun _ => hz)
  have he : ∑ _n ∈ S, Real.exp (H*Real.log (1+z)) ≤
      ∑ n ∈ S, ∏ _p ∈ n.primeFactors, (1+z) := by
    apply sum_le_sum
    intro n hn
    rw [prod_const,← Real.le_log_iff_exp_le (by positivity),Real.log_pow]
    exact mul_le_mul_of_nonneg_right (hh n hn) (Real.log_nonneg (by linarith))
  rw [sum_const,nsmul_eq_mul,mul_comm] at he
  have hh' : ∑ p ∈ Nat.primesLE X, z / p = z * primeRank X := by
    unfold primeRank mass
    rw [mul_sum]
    simp only [mul_one_div]
  rw [hh'] at hc
  rw [Real.exp_sub,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  exact he.trans hc

noncomputable def sparseOffsets (ε : ℝ) (p : ℕ) :=
  (Icc 1 p).filter fun j =>
    (1/2-ε)*(Real.log (Real.log p))^2 ≤ (j.primeFactors.card:ℝ)

lemma sparse_count {p : ℕ} (hp : p.Prime) {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1/2)
    (hL : 10 ≤ Real.log (Real.log p))
    (hε : 2 ≤ ε * Real.log (Real.log (Real.log p))) :
    let L := Real.log (Real.log p)
    Real.exp ((1/2-2*ε)*L^2 * Real.log L) * (sparseOffsets ε p).card ≤ p := by
  let L := Real.log (Real.log p)
  have h0 : 0 < L := by unfold L; linarith
  have h1 := high_omega_count (S:=sparseOffsets ε p) (X:=p) (filter_subset _ _) h0.le
    (H:=(1/2-ε)*L^2) (fun _ h => (mem_filter.mp h).2)
  refine le_trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
    (Nat.cast_nonneg _)) h1
  have hu : primeRank p ≤ 2*L := by unfold L; linarith [rank_upper hp]
  have h2 := Real.log_le_log h0 (le_add_of_nonneg_left zero_le_one)
  change 2 ≤ ε * Real.log L at hε
  change (1/2-2*ε)*L^2 * Real.log L ≤ _
  linarith only [mul_le_mul_of_nonneg_left h2 (mul_nonneg (sub_nonneg.mpr he') (sq_nonneg L)),
    mul_le_mul_of_nonneg_right hε (sq_nonneg L),mul_le_mul_of_nonneg_left hu h0.le]

lemma sparse_mem {ε : ℝ} (he : 0 < ε) :
    Regular fun _ p => ∀ k < p^2, k - carmichael k = p → k-p ∈ sparseOffsets ε p := by
  apply (gap_many_primes he).imp
  filter_upwards [eventually_ge_atTop 1] with R hr p hp hs hh k hk hkp
  have hp2 := (level_ge R).trans_lt (scale_prime hs hr)
  obtain ⟨hpk,ho,hsq,hn⟩ := witness_shape hp hp2.ne' hk hkp
  have hl := two_lam_lt (by omega) ho hsq hn
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩,hh k hk hkp⟩
#print axioms sparse_count
#print axioms sparse_mem

end OMA.A277312
