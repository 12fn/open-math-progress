import Gmoment
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


noncomputable def tinyGap (B : ℝ) (R Y : ℕ) :=
  (divPool R).filter fun k => k ≤ Y ∧ B * R * Real.log R <
    Real.log k - Real.log (carmichael k)

lemma tiny_light : ∃ B : ℝ, 0 < B ∧ Light (tinyGap B) := by
  classical
  obtain ⟨D,hd,h⟩ := tilt_moment
  refine ⟨100*(D+10),by positivity,?_⟩
  intro C hc
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [h,light_factor hc,hlog.eventually (eventually_ge_atTop 1)]
    with R hm hC hr Y _ _
  let S := tinyGap (100*(D+10)) R Y
  have hr' : 0 < Real.log R := lt_of_lt_of_le zero_lt_one hr
  have ht : 0 < tiltR R := by unfold tiltR; positivity
  have he : (∑ _k ∈ S, Real.exp ((D+10)*R)) ≤
      ∑ k ∈ S, Y * factorWeight (tiltR R) k := by
    refine sum_le_sum fun k hk => ?_
    obtain ⟨hk,hY,hk'⟩ := mem_filter.mp hk
    have hp := (mem_Icc.mp (mem_filter.mp hk).1).1
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hY) (factorWeight_nn _ _))
    rw [factorWeight_eq hp,mul_div_cancel₀ _ (by positivity : (k:ℝ) ≠ 0)]
    exact Real.exp_le_exp.mpr ((show (D+10)*R =
        tiltR R * (100*(D+10)*R*Real.log R) by unfold tiltR; field_simp).trans_le
      (mul_le_mul_of_nonneg_left hk'.le ht.le))
  rw [sum_const,nsmul_eq_mul,← mul_sum] at he
  have hb := he.trans (mul_le_mul_of_nonneg_left
    ((sum_le_sum_of_subset_of_nonneg (show S ⊆ divPool R from filter_subset _ _)
      (fun k _ _ => factorWeight_nn _ _)).trans hm) (by positivity))
  refine (mul_le_mul_of_nonneg_right hC (by positivity : 0 ≤ (S.card:ℝ))).trans ?_
  apply le_of_mul_le_mul_right _ (Real.exp_pos (D*R))
  rw [add_mul,Real.exp_add] at hb
  exact le_trans (le_of_eq (by ring)) hb
#print axioms tiny_light

end OMA.A277312
