import CoverSet4
namespace FourSquareRefinement.Sieve
open Finset BoxCount
variable {p : ℕ} [Fact p.Prime] {q Y : ℕ}

open Real
omit [Fact p.Prime] in
lemma factor_sum (p : ℕ) : ∑ q ∈ factors p, log q ≤ 5*(p:ℝ)/3 := by
  have hs : factors p ⊆ (Icc 0 (top p)).filter Nat.Prime := by
    intro q hq
    obtain ⟨⟨hp,_,_⟩,ht⟩ := factor_iff.mp hq
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,ht⟩,hp⟩
  have he := Chebyshev.theta_le_log4_mul_x (x:=(top p:ℝ)) (by positivity)
  rw [Chebyshev.theta_eq_sum_Icc,Nat.floor_natCast] at he
  have hl : log 4 ≤ 10/7 := by
    rw [show (4:ℝ)=2^2 by norm_num,log_pow]; norm_num; linarith [log_two_lt_d9]
  have hv : 6*(top p:ℝ)≤7*p := by
    exact_mod_cast (show 6*top p≤7*p by unfold top; omega)
  have ht : 0≤(top p:ℝ) := by positivity
  apply (sum_le_sum_of_subset_of_nonneg hs ?_).trans
  · linarith only [mul_le_mul_of_nonneg_right hl ht,hv,he]
  intro q hq _
  exact log_nonneg (by exact_mod_cast (mem_filter.mp hq).2.pos)

lemma weight_lower (hp : p%4=3) (hy : 2≤Y) (h : ∀ q ∈ factors p, Y<q) :
    (p:ℝ)*log Y ≤
      3*p*(∑ q ∈ factors p, 2*log q/q)+24*(∑ q ∈ factors p, log q) := by
  have hl := mul_le_mul_of_nonneg_right (grid_lower hp)
    (log_nonneg (show (1:ℝ)≤Y by exact_mod_cast (show 1≤Y by omega)))
  apply hl.trans
  rw [mul_assoc,Finset.sum_mul,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro q hq
  have hh := log_le_log (by positivity : 0<(Y:ℝ)) (show (Y:ℝ)≤q by exact_mod_cast (h q hq).le)
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh
    (show 0≤3*(p:ℝ)/q+12 by positivity)) (show (0:ℝ)≤2 by norm_num)).trans
  exact le_of_eq (by ring)


end FourSquareRefinement.Sieve
