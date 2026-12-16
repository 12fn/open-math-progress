import Yratio
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


lemma support_price {Z n : ℕ} (hz : 2 ≤ Z) (hn : 0 < n) (hnz : Real.log n ≤ Z) :
    ∑ r ∈ n.primeFactors, logShare r ≤ 2*Real.log Z + 10 := by
  rw [← sum_filter_add_sum_filter_not n.primeFactors (· ≤ Z)]
  have h1 : ∑ r ∈ n.primeFactors.filter (· ≤ Z), logShare r ≤ 2*Real.log Z + 9 := by
    have hsub : n.primeFactors.filter (· ≤ Z) ⊆ Nat.primesLE Z :=
      fun r hr => Nat.mem_primesLE.mpr ⟨(mem_filter.mp hr).2,
        Nat.prime_of_mem_primeFactors (mem_filter.mp hr).1⟩
    have h := (sum_le_sum_of_subset_of_nonneg (f:=logShare) hsub
      (fun r _ _ => logShare_nn r)).trans (logShare_upper hz)
    have hh := Real.log_le_sub_one_of_pos
      (add_pos_of_pos_of_nonneg one_pos (log_nat_nonneg Z))
    linarith
  have h2 : ∑ r ∈ n.primeFactors.filter (fun r => ¬r ≤ Z), logShare r ≤ 1 := by
    have hz0 : (0:ℝ) < Z := by positivity
    refine le_trans (b:=(∑ r ∈ n.primeFactors, Real.log r)/(Z:ℝ)) ?_ ?_
    · rw [sum_div]
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
        (filter_subset (fun r => ¬ r ≤ Z) n.primeFactors)
        (fun r _ _ => div_nonneg (log_nat_nonneg _) hz0.le))
      refine sum_le_sum fun r hr => ?_
      have := (mem_filter.mp hr).2
      exact div_le_div_of_nonneg_left (log_nat_nonneg _) hz0
        (Nat.cast_le.mpr (by omega : Z ≤ r-1))
    · rw [div_le_iff₀ hz0,one_mul]
      refine le_trans ?_ hnz
      rw [← Real.log_prod (fun p hp => by
        have := (Nat.prime_of_mem_primeFactors hp).pos
        positivity),← Nat.cast_prod]
      have h := Nat.prod_primeFactors_dvd n
      exact Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_dvd_of_pos h hn))
        (Nat.cast_le.mpr (Nat.le_of_dvd hn h))
  linarith only [h1,h2]

lemma cost_le_scale {R n : ℕ} (hr : 1 ≤ R) (hn : 0 < n) (h : n ≤ sizeR R)
    (hx : Real.log (sizeR R) ≤ (2:ℝ)^(5*R)) :
    ∑ r ∈ n.primeFactors, logShare r ≤ 20*R := by
  have h1 := (Real.log_le_log (by positivity : (0:ℝ)<n) (Nat.cast_le.mpr h)).trans hx
  have he := support_price (Z:=2^(5*R)) (Nat.le_self_pow (by omega) _) hn (by simpa using h1)
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,Nat.cast_mul,Nat.cast_ofNat] at he
  have h2 : (1:ℝ) ≤ R := by exact_mod_cast hr
  nlinarith only [h2,he,Real.log_two_lt_d9]
#print axioms cost_le_scale
end OMA.A277312
