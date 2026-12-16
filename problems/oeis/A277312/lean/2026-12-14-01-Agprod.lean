import Agavg
namespace OMA.A277312
open OMA.TotientPrimePairs Finset Real Nat ArithmeticFunction

lemma increment_bound {p : ℕ} (hp : p.Prime) :
    increment p / (p:ℝ) ≤ 8 * (1 / ((p:ℝ)*p)) := by
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h0 : (0:ℝ) < p := by linarith
  have h1 : (0:ℝ) < (p:ℝ)-1 := by linarith
  unfold increment primeEulerFactor
  rw [show (1 - (p:ℝ)⁻¹) = ((p:ℝ)-1)/p by field_simp,inv_div]
  field_simp
  nlinarith [sq_nonneg ((p:ℝ)-2)]

theorem avg_ratio_uniform {L : ℕ} (hL : 0 < L) :
    ∑ g ∈ L.divisors, ratio g ^ 2 * (g:ℝ)⁻¹ ≤ ratio L * Real.exp 8 := by
  apply (avg_ratio hL).trans
  apply mul_le_mul_of_nonneg_left _ (ratio_pos L).le
  have hs : L.primeFactors ⊆ Icc 2 L := fun p hp => mem_Icc.mpr
    ⟨(Nat.prime_of_mem_primeFactors hp).two_le,Nat.le_of_mem_primeFactors hp⟩
  have hu := (sum_le_sum_of_subset_of_nonneg hs (f:=fun x : ℕ => 1/((x:ℝ)*x))
    (fun _ _ _ => by positivity)).trans (sum_inv_sq_Icc_le (by decide : 2 ≤ 2))
  norm_num only [Nat.cast_ofNat,show (2:ℝ)-1 = 1 by norm_num,div_one] at hu
  calc
    _ ≤ ∏ p ∈ L.primeFactors, Real.exp (8 * (1 / ((p:ℝ)*p))) := by
      apply prod_le_prod
      · intro p hp
        have := increment_nn (Nat.prime_of_mem_primeFactors hp)
        positivity
      intro p hp
      rw [add_comm]
      exact (add_le_add_left (increment_bound (Nat.prime_of_mem_primeFactors hp)) 1).trans
        (Real.add_one_le_exp _)
    _ ≤ Real.exp 8 := by
      rw [← Real.exp_sum,← mul_sum]
      apply Real.exp_le_exp.mpr
      linarith
#print axioms avg_ratio_uniform
