import Twisted4
namespace FourSquareRefinement.Weight
open Finset Real
open scoped ArithmeticFunction
variable {N M d : ℕ}

noncomputable def both (d : ℕ) := Λ d/d+Λ d*coeff d

lemma both_nonneg (d : ℕ) : 0≤both d := by
  have h : 0≤1+chi d := by linarith [(abs_le.mp (chi_abs d)).1]
  rw [both,coeff,show Λ d/d+Λ d*(chi d/d)=Λ d*(1+chi d)/d by ring]
  exact div_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg h) (by positivity)

lemma both_prime (hp : d.Prime) (hg : 2<d) (hs : IsSquare (-1:ZMod d)) :
    both d=2*log d/d := by
  have : Fact d.Prime := ⟨hp⟩
  have he : d%4=1 := by
    have ht := ZMod.exists_sq_eq_neg_one_iff.mp hs
    have ho := hp.eq_two_or_odd
    omega
  rw [both,coeff,chi,ZMod.χ₄_nat_one_mod_four he,ArithmeticFunction.vonMangoldt_apply_prime hp]
  push_cast; ring

lemma both_sum (N : ℕ) : ∑ d ∈ Icc 1 N, both d=mass N+twist N := by
  simp only [both,sum_add_distrib,mass,twist]

theorem split_interval {s : Finset ℕ} (hM : 2≤M) (hm : M≤N)
    (hs : ∀ q ∈ s, q.Prime ∧ IsSquare (-1:ZMod q) ∧ M<q ∧ q≤N) :
    ∑ q ∈ s, 2*log q/q ≤ log N-log M+29 := by
  have hm' : Icc 1 M ⊆ Icc 1 N := Icc_subset_Icc le_rfl hm
  have hsub : s ⊆ Icc 1 N \ Icc 1 M := by
    intro q hq
    obtain ⟨_,_,h1,h2⟩ := hs q hq
    simp only [mem_sdiff,mem_Icc]; omega
  have hv : ∑ q ∈ s, 2*log q/q=∑ q ∈ s, both q := by
    apply sum_congr rfl
    intro q hq
    obtain ⟨hp,he,hl,_⟩ := hs q hq
    exact (both_prime hp (by omega) he).symm
  rw [hv]
  have h1 : 0<M := by omega
  have h2 : 0<N := by omega
  apply (sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => both_nonneg q)).trans
  have ht := sum_sdiff hm' (f:=both)
  rw [both_sum,both_sum] at ht
  linarith only [ht,(abs_le.mp (twist_bound h1)).1,(abs_le.mp (twist_bound h2)).2,
    (mass_estimate h1).1,(mass_estimate h2).2]


end FourSquareRefinement.Weight
