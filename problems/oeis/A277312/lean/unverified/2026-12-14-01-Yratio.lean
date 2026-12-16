import Yharm
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


open OMA.TotientPrimePairs
lemma smoothRatio_step {r : ℕ} {S : Finset ℕ} (hr : r.Prime) (hs : r ∉ S) :
    primeEulerFactor r * smoothRatio (insert r S) = smoothRatio S ∧
    (r:ℝ)⁻¹*Real.log r*smoothRatio (insert r S) = smoothRatio S * logShare r := by
  have h0 := (primeEulerFactor_bounds hr).1
  have h1 := hr.one_lt
  have he : (r:ℝ) * primeEulerFactor r = ↑(r-1:ℕ) := by
    rw [primeEulerFactor,mul_sub,mul_one,mul_inv_cancel₀ (by positivity),
      Nat.cast_sub h1.le,Nat.cast_one]
  unfold smoothRatio
  rw [prod_insert hs]
  constructor
  · rw [← mul_assoc,mul_inv_cancel₀ h0.ne',one_mul]
  · rw [logShare,← he,div_eq_mul_inv,mul_inv]
    ring

lemma smooth_bounds {M : ℕ} (hm : 0 < M) (S : Finset ℕ) (hp : ∀ r ∈ S, Nat.Prime r) :
    smoothMass M S ≤ smoothRatio S ∧
    smoothRatio S*(Real.log M - ∑ r ∈ S, logShare r) ≤ smoothMargin M S := by
  induction S using Finset.induction_on with
  | empty => simp [smoothMass,smoothRatio,smoothMargin,smoothPart_one hm]
  | @insert r S hs ih =>
    obtain ⟨hu,hl⟩ := ih (fun q hq => hp q (mem_insert_of_mem hq))
    have hr := hp r (mem_insert_self ..)
    obtain ⟨h1,h2⟩ := smoothRatio_step hr hs
    have hr0 := (primeEulerFactor_bounds hr).1
    have h3 : smoothMass M (insert r S) ≤ smoothRatio (insert r S) := by
      apply le_of_mul_le_mul_left _ hr0
      rw [h1]
      exact (mass_step M hr hs).trans hu
    refine ⟨h3,?_⟩
    apply le_of_mul_le_mul_left _ hr0
    refine le_trans ?_ (margin_step hm hr hs)
    rw [← mul_assoc,h1,sum_insert hs]
    have hh := log_nat_nonneg r
    linarith only [hl,h2,mul_le_mul_of_nonneg_left h3
      (show 0 ≤ (r:ℝ)⁻¹*Real.log r by positivity)]

lemma smooth_approx {M n : ℕ} (hm : 0 < M) :
    ratio n * (Real.log M - ∑ r ∈ n.primeFactors, logShare r) ≤
      smoothMass M n.primeFactors * Real.log M := by
  refine (smooth_bounds hm _ (fun _ => Nat.prime_of_mem_primeFactors)).2.trans ?_
  rw [smoothMass,sum_mul]
  apply sum_le_sum
  intro d hd
  rw [mul_comm _ (Real.log M)]
  exact mul_le_mul_of_nonneg_right (sub_le_self _ (log_nat_nonneg _)) (by positivity)
#print axioms smooth_approx
end OMA.A277312
