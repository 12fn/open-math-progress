import Hlayer
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


lemma gated_moment {D ε : ℝ} (hd : 0 < D) (he : 0 < ε) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ R : ℕ in atTop, ∑ m ∈ divPool R, cappedWeight D b R m ≤
      Real.exp (logScale R + (1+4*ε)*b*logScale R) := by
  obtain ⟨b,hb,h⟩ := bias_uniform hd he
  refine ⟨b,hb,?_⟩
  filter_upwards [h,log_size_upper] with R hh hu
  have hl := (Nat.cast_nonneg _).trans (le_logScale R)
  apply gated_all hb (by positivity)
  intro m hm
  have hp := lam_pos (divPool_pos hm)
  obtain ⟨Y,hy,k,hk,hd⟩ := mem_divPool.mp hm
  unfold newCost
  rw [← mul_sum,mul_comm _ (cappedWeight D b R m)]
  by_cases h1 : radLog R (carmichael m) ≤ D*R*Real.log R
  · exact mul_le_mul_of_nonneg_left (hh _ hp (hk.supported hu hy hd) h1) (capped_nn ..)
  · simp only [cappedWeight,if_neg h1,zero_mul,le_refl]

noncomputable def risky (D ε : ℝ) (R Y : ℕ) :=
  (divPool R).filter fun m => m ∈ Icc 3 (Y / levelR R ^ 1000) ∧
    radLog R (carmichael m) ≤ D*R*Real.log R ∧
    (1+5*ε)*logScale R*Real.log R < dropLog m

lemma risky_light {D ε : ℝ} (hd : 0 < D) (he : 0 < ε) :
    Light fun R Y => anyCover Y (levelR R) (risky D ε R Y) := by
  obtain ⟨b,hb,h⟩ := gated_moment hd he
  apply cover_light (A:=risky D ε) (fun _ _ _ hm => (mem_filter.mp hm).2.1) saving_ten
  filter_upwards [h,log_error (c:=ε*b) (by positivity) 0,
    log_size_top.eventually (eventually_gt_atTop 0),eventually_ge_atTop 2] with R hh hu hx hr Y hy
  have hl := Real.log_pos (show (1:ℝ) < R by exact_mod_cast (show 1 < R by omega))
  let S := risky D ε R Y
  let C := (1+4*ε)*b*logScale R
  have hlow : 10*Real.log R ≤ ε*b*logScale R := by
    linarith only [hu,mul_le_mul_of_nonneg_left (le_logScale R) (by positivity : 0 ≤ ε*b)]
  have hm : Real.exp (C+10*Real.log R) * (∑ m ∈ S, (m:ℝ)⁻¹) ≤ Real.exp (logScale R+C) := by
    rw [mul_sum]
    refine le_trans (sum_le_sum ?_) ((sum_le_sum_of_subset_of_nonneg
      (show S ⊆ divPool R from filter_subset _ _) (fun _ _ _ => capped_nn ..)).trans hh)
    intro m hm
    obtain ⟨hm,_,hrm,hg⟩ := mem_filter.mp hm
    rw [cappedWeight,if_pos hrm,factorWeight_eq (divPool_pos hm),← div_eq_mul_inv]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Real.exp_le_exp.mpr
    apply le_trans (b:=b/Real.log R * ((1+5*ε)*logScale R*Real.log R))
    · rw [div_mul_eq_mul_div,← mul_assoc b,mul_div_cancel_right₀ _ hl.ne']
      unfold C
      linarith only [hlow]
    exact mul_le_mul_of_nonneg_left hg.le (by positivity)
  have hex : Real.exp (10*Real.log R) = (R:ℝ)^10 := by
    simpa using (Real.exp_nat_mul (Real.log R) 10).trans
      (congrArg (fun x : ℝ => x^10) (Real.exp_log (by positivity : 0 < (R:ℝ))))
  have he' : Real.exp (logScale R) = Real.log (sizeR R) := Real.exp_log hx
  rw [Real.exp_add,Real.exp_add,hex,he',mul_assoc,mul_comm _ (Real.exp C)] at hm
  have hu' := le_of_mul_le_mul_left hm (Real.exp_pos C)
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  exact (mul_comm _ _).trans_le (hu'.trans (le_mul_of_one_le_left hx.le
    (Real.one_le_exp (by norm_num))))
#print axioms risky_light

end OMA.A277312
