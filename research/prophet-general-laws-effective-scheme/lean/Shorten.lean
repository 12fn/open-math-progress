import Mathlib.Probability.Independence.Integration
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace Shorten
open MeasureTheory ProbabilityTheory
variable {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- C is the contribution of an item to the original top k.
    F is its contribution with one competitor zeroed. A is the event
    that this competitor is positive. -/
theorem one_loss {A : Set Ω} {C F : Ω → ℝ} (ha : MeasurableSet A)
    (hc : Integrable C μ) (hf : Integrable F μ) (hle : C ≤ F)
    (hoff : ∀ w ∉ A, C w = F w)
    (hind : IndepFun (Aᶜ.indicator (1 : Ω → ℝ)) F μ) :
    (∫ w, A.indicator C w ∂μ) ≤ μ.real A * (∫ w, C w ∂μ) := by
  have heq : ∀ w, Aᶜ.indicator (1 : Ω → ℝ) w * F w = Aᶜ.indicator C w := by
    intro w
    by_cases h : w ∈ A
    · simp [h]
    · simp [h, hoff w h]
  have h := hind.integral_fun_mul_eq_mul_integral
    (((integrable_const (1 : ℝ)).indicator ha.compl).aestronglyMeasurable)
    hf.aestronglyMeasurable
  simp_rw [heq] at h
  rw [integral_indicator_one ha.compl, integral_indicator ha.compl] at h
  have cmp := mul_le_mul_of_nonneg_left (integral_mono hc hf hle)
    (measureReal_nonneg (μ := μ) (s := Aᶜ))
  rw [← h, measureReal_compl ha] at cmp
  simp only [probReal_univ] at cmp
  rw [integral_indicator ha]
  linarith [integral_add_compl ha hc]

variable [Fintype I]

/-- pre i lists earlier competitors in the same block.
    L is the loss in realized prophet sum. -/
theorem collision (A : I → Set Ω) (pre : I → Finset I) (C : I → Ω → ℝ)
    (F : I → I → Ω → ℝ) (L : Ω → ℝ) (δ : ℝ)
    (ha : ∀ j, MeasurableSet (A j)) (hc : ∀ i, Integrable (C i) μ)
    (hp : ∀ i, 0 ≤ C i)
    (hf : ∀ i, ∀ j ∈ pre i, Integrable (F i j) μ)
    (hle : ∀ i, ∀ j ∈ pre i, C i ≤ F i j)
    (hoff : ∀ i, ∀ j ∈ pre i, ∀ w ∉ A j, C i w = F i j w)
    (hind : ∀ i, ∀ j ∈ pre i, IndepFun ((A j)ᶜ.indicator (1 : Ω → ℝ)) (F i j) μ)
    (hmass : ∀ i, ∑ j ∈ pre i, μ.real (A j) ≤ δ)
    (hl : Integrable L μ)
    (hcover : ∀ w, L w ≤ ∑ i, ∑ j ∈ pre i, (A j).indicator (C i) w) :
    (∫ w, L w ∂μ) ≤ δ * ∫ w, ∑ i, C i w ∂μ := by
  have hi (i : I) (j : I) (_ : j ∈ pre i) := (hc i).indicator (ha j)
  have hs (i : I) (_ : i ∈ Finset.univ) := integrable_finsetSum (pre i) (hi i)
  apply le_trans (integral_mono hl (integrable_finsetSum Finset.univ hs) hcover)
  rw [integral_finsetSum _ hs, integral_finsetSum _ (fun i _ => hc i), Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [integral_finsetSum _ (hi i)]
  apply le_trans _ (mul_le_mul_of_nonneg_right (hmass i) (integral_nonneg (hp i)))
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun j hj =>
    one_loss (ha j) (hc i) (hf i j hj) (hle i j hj) (hoff i j hj) (hind i j hj)

lemma prod_bound (p : I → ℝ) (k m : ℕ) (hp : ∀ i, 0 ≤ 1-p i/2)
    (hs : ∑ i, p i = 2*((k : ℝ)+m)) :
    ∏ i, (1-p i/2) ≤ (1/2 : ℝ)^(k+m) := by
  calc
    _ ≤ ∏ i, Real.exp (-(p i/2)) := by
      refine Finset.prod_le_prod (fun i _ => hp i) fun i _ => ?_
      linarith [Real.add_one_le_exp (-(p i/2))]
    _ = Real.exp (-1)^(k+m) := by
      rw [← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.sum_div, hs, ← Real.exp_nat_mul]
      push_cast
      congr 1
      ring
    _ ≤ _ := by
      apply pow_le_pow_left₀ (Real.exp_pos _).le
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp 1])

/-- Capacity is l+1. The random variables B are independent zero-one counts. -/
theorem lower_tail (B : I → Ω → ℕ) (l m : ℕ)
    (hb : ∀ i w, B i w ≤ 1) (hm : ∀ i, Measurable (B i))
    (hi : iIndepFun B μ)
    (hs : ∑ i, (∫ w, (B i w : ℝ) ∂μ) = 2*((↑(l+1 : ℕ) : ℝ)+m)) :
    μ.real {w | ∑ i, B i w ≤ l} ≤ (1/2 : ℝ)^(m+1) := by
  let T := {w | ∑ i, B i w ≤ l}
  let H : ℕ → ℝ := fun x => (1/2 : ℝ)^x
  let Z := fun i => H ∘ B i
  have hH : Measurable H := measurable_of_countable _
  have hz (i : I) : Measurable (Z i) := hH.comp (hm i)
  have hn (i : I) (w : Ω) : 0 ≤ Z i w := by unfold Z H; simp only [Function.comp_apply]; positivity
  have ht : MeasurableSet T := measurableSet_le
    (Finset.measurable_fun_sum _ (fun i _ => hm i)) measurable_const
  have hp : Integrable (fun w => ∏ i, Z i w) μ := by
    apply (integrable_const (1 : ℝ)).mono'
      (Finset.measurable_fun_prod _ (fun i _ => hz i)).aestronglyMeasurable
    refine Filter.Eventually.of_forall fun w => ?_
    rw [Real.norm_of_nonneg (Finset.prod_nonneg (fun i _ => hn i w))]
    exact Finset.prod_le_one (fun i _ => hn i w)
      (fun i _ => pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num))
  have markov : μ.real T * H l ≤ ∫ w, ∏ i, Z i w ∂μ := by
    have cmp : T.indicator (fun _ => H l) ≤ fun w => ∏ i, Z i w := by
      intro w
      by_cases he : w ∈ T
      · rw [Set.indicator_of_mem he]
        change H l ≤ ∏ i, (1/2 : ℝ)^(B i w)
        rw [Finset.prod_pow_eq_pow_sum]
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) he
      · rw [Set.indicator_of_notMem he]
        exact Finset.prod_nonneg fun i _ => hn i w
    simpa [integral_indicator_const _ ht] using
      integral_mono ((integrable_const (H l)).indicator ht) hp cmp
  have hi' : iIndepFun Z μ := hi.comp (fun _ => H) (fun _ => hH)
  rw [hi'.integral_fun_prod_eq_prod_integral (fun i => (hz i).aestronglyMeasurable)] at markov
  have ei (i : I) :
      (∫ w, Z i w ∂μ) = 1 - (∫ w, (B i w : ℝ) ∂μ)/2 := by
    have ib : Integrable (fun w => (B i w : ℝ)) μ := by
      apply (integrable_const (1 : ℝ)).mono'
        ((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp (hm i)).aestronglyMeasurable
      refine Filter.Eventually.of_forall fun w => ?_
      change ‖(B i w : ℝ)‖ ≤ 1
      rw [Real.norm_of_nonneg (by positivity)]
      exact_mod_cast hb i w
    have hz' (w : Ω) : Z i w = 1 - (1/2 : ℝ)*(B i w : ℝ) := by
      have : B i w = 0 ∨ B i w = 1 := by have := hb i w; omega
      rcases this with h|h <;> norm_num [Z, H, h]
    simp_rw [hz']
    rw [integral_sub (integrable_const _) (ib.const_mul _), integral_const_mul]
    simp
    ring
  simp_rw [ei] at markov
  have aux (i : I) : 0 ≤ 1 - (∫ w, (B i w : ℝ) ∂μ)/2 := by
    rw [← ei]
    exact integral_nonneg (hn i)
  have bound := markov.trans (prod_bound _ (l+1) m aux hs)
  rw [show l+1+m=l+(m+1) by omega, pow_add, mul_comm] at bound
  exact le_of_mul_le_mul_left bound (by unfold H; positivity)

/-- T stands for k times the cut value and q for the lower-tail probability. -/
theorem cut_loss {T q e P Y : ℝ} (ht : 0 ≤ T) (he : 0 ≤ e) (heu : e ≤ 1)
    (hq : q ≤ e/16) (hp : T*(1-q) ≤ P) (hl : P-Y ≤ T*q) :
    (1-e/8)*P ≤ Y := by
  have ht' : T/2 ≤ P := by nlinarith
  nlinarith

theorem shorten_ratio {P Y Z V W e : ℝ}
    (hp : 0 < P) (hz : 0 < Z) (hle : Z ≤ P)
    (hw : W ≤ Z) (hv : W ≤ V)
    (heu : e ≤ 1)
    (hy : (1-e/8)*P ≤ Y) (hb : (1-e/4)*Y ≤ Z) :
    W/Z - V/P ≤ 3*e/8 := by
  have hzy := (mul_le_mul_of_nonneg_left hy (show 0 ≤ 1-e/4 by linarith)).trans hb
  have hzp : (1-3*e/8)*P ≤ Z := by
    apply le_trans _ hzy
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg e]) hp.le
  have h1 := mul_le_mul_of_nonneg_right hw (sub_nonneg.mpr hle)
  have h2 := mul_le_mul_of_nonneg_right hzp hz.le
  have h3 := mul_le_mul_of_nonneg_right hv hz.le
  field_simp
  linarith

#print axioms one_loss
#print axioms collision
#print axioms lower_tail
#print axioms cut_loss
#print axioms shorten_ratio
end Shorten
