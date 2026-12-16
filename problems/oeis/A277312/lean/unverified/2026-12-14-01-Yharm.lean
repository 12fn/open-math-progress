import Ysplit
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


open OMA.TotientPrimePairs
noncomputable def smoothMass (M : ℕ) (S : Finset ℕ) :=
  ∑ d ∈ smoothPart M S, (d:ℝ)⁻¹
noncomputable def smoothMargin (M : ℕ) (S : Finset ℕ) :=
  ∑ d ∈ smoothPart M S, (Real.log M - Real.log d) * (d:ℝ)⁻¹
noncomputable def smoothRatio (S : Finset ℕ) :=
  ∏ p ∈ S, (primeEulerFactor p)⁻¹

lemma smooth_split_sum (f : ℕ → ℝ) (M : ℕ) {r : ℕ} {S : Finset ℕ}
    (hr : r.Prime) (hs : r ∉ S) :
    ∑ d ∈ smoothPart M (insert r S), f d = (∑ d ∈ smoothPart M S, f d) +
      ∑ d ∈ (smoothPart M (insert r S)).filter (fun d => r*d ≤ M), f (r*d) := by
  obtain ⟨he,hd⟩ := smoothPart_split (M:=M) hr hs
  exact (congrArg (fun s => ∑ d ∈ s, f d) he).trans
    ((sum_union hd).trans (congrArg ((∑ d ∈ smoothPart M S, f d) + ·)
      (sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hr.pos h))))

lemma mass_step (M : ℕ) {r : ℕ} {S : Finset ℕ} (hr : r.Prime) (hs : r ∉ S) :
    primeEulerFactor r * smoothMass M (insert r S) ≤ smoothMass M S := by
  have h1 := smooth_split_sum (fun d => (d:ℝ)⁻¹) M hr hs
  simp only [Nat.cast_mul,mul_inv,← mul_sum] at h1
  have h2 : ∑ d ∈ (smoothPart M (insert r S)).filter (fun d => r*d ≤ M), (d:ℝ)⁻¹ ≤
      smoothMass M (insert r S) :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
  unfold primeEulerFactor smoothMass at *
  linarith only [h1,mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ (r:ℝ)⁻¹ by positivity)]

lemma margin_step {M r : ℕ} {S : Finset ℕ} (hm : 0 < M) (hr : r.Prime) (hs : r ∉ S) :
    smoothMargin M S - (r:ℝ)⁻¹*Real.log r*smoothMass M (insert r S) ≤
      primeEulerFactor r * smoothMargin M (insert r S) := by
  let f := fun d : ℕ => (Real.log M-Real.log d)*(d:ℝ)⁻¹
  let T := smoothPart M (insert r S)
  have h1 := smooth_split_sum f M hr hs
  have h2 : ∑ d ∈ T, f (r*d) ≤ ∑ d ∈ T.filter (fun d => r*d ≤ M), f (r*d) := by
    rw [← neg_le_neg_iff,← sum_neg_distrib,← sum_neg_distrib]
    refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_
    intro d hd hn
    have hlt : M < r*d := lt_of_not_ge fun h => hn (mem_filter.mpr ⟨hd,h⟩)
    apply neg_nonneg.mpr
    exact mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (Real.log_le_log (by positivity) (Nat.cast_le.mpr hlt.le))) (by positivity)
  have h3 : ∑ d ∈ T, f (r*d) = (r:ℝ)⁻¹*smoothMargin M (insert r S) -
      (r:ℝ)⁻¹*Real.log r*smoothMass M (insert r S) := by
    unfold smoothMargin smoothMass
    rw [mul_sum,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro d hd
    have := (smoothPart_spec.mp hd).1.1
    have := hr.pos
    unfold f
    rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity),mul_inv]
    ring
  unfold primeEulerFactor smoothMargin smoothMass T f at *
  linarith only [h1,h2,h3]
#check Aux.log_add_one_le_sum_inv
#print axioms margin_step
end OMA.A277312
