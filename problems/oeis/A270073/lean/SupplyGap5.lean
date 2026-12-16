import SupplyMass5
namespace FourSquareRefinement.Window
open Finset Real Weight Chebyshev
open scoped ArithmeticFunction
variable {M N q L : ℕ}

lemma other_sum (hN : 0<N) :
    M*(∑ d∈Ioc M N with ¬ Nat.Prime d, both d) ≤ 4*√N*log N := by
  rw [mul_sum]
  have he : (Ioc M N).filter (fun q => ¬ Nat.Prime q)⊆
      (Ioc 0 N).filter (fun q => ¬ Nat.Prime q) :=
    filter_subset_filter _ (Ioc_subset_Ioc (Nat.zero_le M) le_rfl)
  have ht := Chebyshev.psi_sub_theta_le (x:=(N:ℝ)) (by exact_mod_cast hN)
  rw [psi_sub_theta_eq_sum_not_prime,Nat.floor_natCast] at ht
  have hh := (sum_le_sum_of_subset_of_nonneg (f:=fun q => Λ q) he
    (fun q _ _ => ArithmeticFunction.vonMangoldt_nonneg)).trans ht
  apply (sum_le_sum (fun d hd => lump_one (mem_Ioc.mp (mem_filter.mp hd).1).1.le)).trans
  rw [← mul_sum]
  linarith only [hh]

lemma pool_lower (hM : 0<M) (hm : M≤N) :
    M*(log N-log M-29) ≤ (pool M N).card*(2*log N)+4*√N*log N := by
  have hu := lump hM hm
  rw [← sum_filter_add_sum_filter_not (Ioc M N) Nat.Prime] at hu
  have hv := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α:=ℝ) M)
  rw [mul_add] at hv
  exact hv.trans (add_le_add (prime_sum hM hm) (other_sum (hM.trans_le hm)))

lemma pool_count (hl : 1000≤L) (hl' : 100≤log L) :
    L^23≤(pool (L^24) (L^28)).card := by
  have hp : 0<L := by omega
  have hu := pool_lower (M:=L^24) (N:=L^28) (by positivity) (Nat.pow_le_pow_right hp (by decide))
  rw [Nat.cast_pow,Nat.cast_pow,log_pow,log_pow,show (L:ℝ)^28=((L:ℝ)^14)^2 by ring,
    Real.sqrt_sq (by positivity)] at hu
  norm_num at hu
  have ha : (1000:ℝ)≤L := by exact_mod_cast hl
  have hb : (L:ℝ)^14≤(L:ℝ)^23 := pow_le_pow_right₀ (by linarith) (by decide)
  have hd := mul_le_mul_of_nonneg_right hb (show 0≤log L by linarith)
  have he := mul_le_mul_of_nonneg_left (show 3*log L≤28*log L-24*log L-29 by linarith)
    (show 0≤(L:ℝ)^24 by positivity)
  have hf := mul_le_mul_of_nonneg_right ha (show 0≤(L:ℝ)^23*log L by exact mul_nonneg (by positivity) (by linarith))
  suffices (L:ℝ)^23≤(pool (L^24) (L^28)).card by exact_mod_cast this
  apply le_of_mul_le_mul_right _ (show 0<log L by linarith)
  linarith only [hu,he,hd,hf,show 0≤(L:ℝ)^23*log L by exact mul_nonneg (by positivity) (by linarith)]

end FourSquareRefinement.Window
