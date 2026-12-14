import TaPole
open Finset OMA.S_oeis_a268298
namespace A268298

open Filter MeasureTheory Topology Set ArithmeticFunction

lemma taPole_int {T σ : ℝ} (ht : 0≤T) (hs : 0<σ) (X : ℝ) :
    IntegrableOn (fun x => Real.exp (-σ*x)*taK T (X-x)) (Set.Ioi (0:ℝ)) := by
  have hc := (taK_cont T).comp (continuous_const.sub continuous_id' : Continuous (fun x : ℝ => X-x))
  apply ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hs) 0).mul_const (T^2)).mono'
    ((show Continuous (fun x : ℝ => Real.exp (-σ*x)) by fun_prop).mul hc).aestronglyMeasurable
  filter_upwards with x
  change ‖Real.exp (-σ*x)*taK T (X-x)‖ ≤ _
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (taK_nonneg ht _))]
  exact mul_le_mul_of_nonneg_left (taK_le ht _) (Real.exp_pos _).le

noncomputable def taBound := ∫ u : ℝ, 4*(1+u^2)⁻¹

lemma taPole_upper (X : ℝ) {σ : ℝ} (hs : 0<σ) : (taPole 1 X σ).re ≤ taBound := by
  let f := fun u : ℝ => 4*(1+u^2)⁻¹
  have hi : Integrable f := integrable_inv_one_add_sq.const_mul 4
  have hj := hi.comp_sub_left X
  rw [taPole_eq _ _ hs]
  calc
    _ ≤ ∫ x in Set.Ioi (0:ℝ), f (X-x) := by
      apply setIntegral_mono_on (taPole_int (by norm_num) hs _) hj.integrableOn measurableSet_Ioi
      intro x hx
      have hx0 : 0<x := hx
      exact (mul_le_of_le_one_left (taK_nonneg (by norm_num) _)
        (Real.exp_le_one_iff.mpr (by nlinarith))).trans (taK_one _)
    _ ≤ ∫ x : ℝ, f (X-x) := setIntegral_le_integral hj (by filter_upwards with x;change 0≤f (X-x);unfold f;positivity)
    _ = _ := integral_sub_left_eq_self f volume X

lemma taPole_lower {T X σ : ℝ} (ht : 0<T) (hx : 0≤X) (hs : 0<σ)
    (h : σ*(X+1/T)≤1/2) : T/8 ≤ (taPole T X σ).re := by
  have hi := taPole_int ht.le hs X
  have hsub : Set.Ioc X (X+1/T) ⊆ Set.Ioi 0 := fun _ hm => hx.trans_lt hm.1
  rw [taPole_eq _ _ hs]
  calc
    _ = ∫ _x in Set.Ioc X (X+1/T), T^2/8 := by
      rw [setIntegral_const,Real.volume_real_Ioc,add_sub_cancel_left,max_eq_left (by positivity),smul_eq_mul]
      field_simp
    _ ≤ ∫ x in Set.Ioc X (X+1/T), Real.exp (-σ*x)*taK T (X-x) := by
      apply setIntegral_mono_on (integrableOn_const (by rw [Real.volume_Ioc];exact ENNReal.ofReal_ne_top)) (hi.mono_set hsub) measurableSet_Ioc
      rintro x ⟨ha,hb⟩
      have h1 := taK_ge ht (show |X-x|≤1/T by rw [abs_le];constructor <;> linarith)
      have h2 : 1/2 ≤ Real.exp (-σ*x) := by nlinarith [Real.add_one_le_exp (-σ*x)]
      rw [show T^2/8 = 1/2*(T^2/4) by ring]
      exact mul_le_mul h2 h1 (by positivity) (Real.exp_pos _).le
    _ ≤ _ := setIntegral_mono_set hi (by
      filter_upwards with x using mul_nonneg (Real.exp_pos _).le (taK_nonneg ht.le _))
        (Filter.Eventually.of_forall hsub)
