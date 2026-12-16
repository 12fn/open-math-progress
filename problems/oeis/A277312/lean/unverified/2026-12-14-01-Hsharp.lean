import Hchar
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


lemma pow_compare {s : ℝ} {q : ℕ} (hq : q.Prime) :
    (1:ℝ)/q ≤ (q:ℝ)^(-(1+s)) + s * (Real.log q / q) := by
  have hq0 : 0 < (q:ℝ) := by exact_mod_cast hq.pos
  rw [neg_add,Real.rpow_add hq0,Real.rpow_neg_one,Real.rpow_def_of_pos hq0,one_div,
    div_eq_mul_inv,mul_comm (q:ℝ)⁻¹,← mul_assoc,← add_mul]
  exact le_mul_of_one_le_left (by positivity)
    (by linarith [Real.add_one_le_exp (Real.log q * -s)])

lemma log_add_le {y : ℝ} (hy : 1 ≤ y) : Real.log (1+y) ≤ 1 + Real.log y := by
  have hy0 : 0 < y := by linarith
  have h := Real.log_le_log (by positivity : 0 < 1+y) (by linarith : 1+y ≤ 2*y)
  rw [Real.log_mul (by norm_num) hy0.ne'] at h
  linarith [Real.log_two_lt_d9]

lemma ap_refined {X l : ℕ} (hl : l.Prime) (hX : 1 ≤ Real.log X) :
    mass (apPrimes X l) ≤ Real.log (Real.log X) / ((l-1:ℕ):ℝ) + Real.log l + 3 := by
  have hx : 0 < Real.log X := by linarith
  let s := 1 / Real.log X
  have hs : 0 < s := by unfold s; positivity
  have h1 := char_ap (X:=X) hl (show 1 < 1+s by linarith)
  rw [add_sub_cancel_left,show 1/s = Real.log X by unfold s; rw [one_div_one_div]] at h1
  have h2 : 1 ≤ ((l-1:ℕ):ℝ) := by
    exact_mod_cast (show 1 ≤ l-1 by have := hl.two_le; omega)
  have h3 : 0 < ((l-1:ℕ):ℝ) := by linarith
  have hh : ∑ q ∈ apPrimes X l, (q:ℝ)^(-(1+s)) ≤
      Real.log (Real.log X) / ((l-1:ℕ):ℝ) + Real.log l + 1 := by
    apply le_of_mul_le_mul_left _ h3
    rw [mul_add,mul_add,mul_div_cancel₀ _ h3.ne']
    linarith only [h1,log_add_le hX,h2]
  refine (sum_le_sum (s:=apPrimes X l) (fun q hq =>
    pow_compare (s:=s) (Nat.mem_primesLE.mp (mem_filter.mp hq).1).2)).trans ?_
  rw [sum_add_distrib,← mul_sum]
  have he : ∑ q ∈ apPrimes X l, Real.log q / q ≤ 2*Real.log X :=
    le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun q _ _ => div_nonneg (log_nat_nonneg _) (by positivity)))
        (OMA.TotientPrimePairs.sum_log_prime_div_le X)
  have h4 : s * (2 * Real.log X) = 2 := by unfold s; field_simp
  linarith only [hh,mul_le_mul_of_nonneg_left he hs.le,h4]
#print axioms ap_refined

end OMA.A277312
