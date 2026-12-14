import WindowGap5
namespace FourSquareRefinement.Window
open Finset Real Weight Chebyshev
open scoped ArithmeticFunction
variable {M N q L : ℕ}

noncomputable def pool (M N : ℕ) := (Ioc M N).filter (fun q : ℕ => q.Prime ∧ q%4≠3)

lemma pool_spec : q∈pool M N ↔ M<q ∧ q≤N ∧ q.Prime ∧ q%4≠3 := by
  simp only [pool,mem_filter,mem_Ioc,and_assoc]

lemma lump (hM : 0<M) (hm : M≤N) :
    log N-log M-29≤∑ d∈Ioc M N, both d := by
  have hv : Ioc M N=Icc 1 N \ Icc 1 M := by
    ext d;simp only [mem_sdiff,mem_Ioc,mem_Icc];omega
  have hs := sum_sdiff (Icc_subset_Icc (le_refl 1) hm) (f:=both)
  rw [both_sum,both_sum] at hs
  rw [hv]
  have hN := hM.trans_le hm
  linarith only [hs,(abs_le.mp (twist_bound hM)).2,(abs_le.mp (twist_bound hN)).1,
    (mass_estimate hM).2,(mass_estimate hN).1]

lemma zero_three (he : q%4=3) : both q=0 := by
  rw [both,coeff,chi,ZMod.χ₄_nat_three_mod_four he]
  push_cast
  ring

lemma lump_one (hm : M≤q) : M*both q≤2*Λ q := by
  by_cases hq : q=0
  · simp [hq,show M=0 by omega]
  have h := mul_le_mul_of_nonneg_right (show (M:ℝ)≤q by exact_mod_cast hm) (both_nonneg q)
  apply h.trans
  have ha := mul_le_mul_of_nonneg_left (abs_le.mp (chi_abs q)).2
    (ArithmeticFunction.vonMangoldt_nonneg (n:=q))
  rw [both,coeff]
  have hh : (q:ℝ)≠0 := by positivity
  field_simp
  linarith

lemma prime_sum (hM : 0<M) (hm : M≤N) :
    M*(∑ d∈Ioc M N with Nat.Prime d, both d)≤(pool M N).card*(2*log N) := by
  have hv : ∑ d∈Ioc M N with Nat.Prime d, both d=∑ d∈pool M N, both d := by
    symm
    apply sum_subset
    · exact fun d hd => mem_filter.mpr ⟨mem_Ioc.mpr
        ⟨(pool_spec.mp hd).1,(pool_spec.mp hd).2.1⟩,(pool_spec.mp hd).2.2.1⟩
    intro d hd hn
    obtain ⟨hh,hp⟩ := mem_filter.mp hd
    exact zero_three (Classical.byContradiction (fun he => hn (mem_filter.mpr ⟨hh,hp,he⟩)))
  rw [hv,mul_sum,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro d hd
  obtain ⟨hl,hu,_⟩ := pool_spec.mp hd
  apply (lump_one hl.le).trans
  have h := hM.trans hl
  exact mul_le_mul_of_nonneg_left (ArithmeticFunction.vonMangoldt_le_log.trans
    (log_le_log (by positivity) (by exact_mod_cast hu))) (by norm_num)

end FourSquareRefinement.Window
