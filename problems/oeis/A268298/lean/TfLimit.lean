import TaSemi
open Finset OMA.S_oeis_a268298
namespace A268298

open Filter MeasureTheory Topology Set ArithmeticFunction

lemma tf_choose (k : ℕ) :
    Tendsto (fun z : ℕ => (z.choose k : ℝ)/(z:ℝ)^k) atTop (𝓝 (1/(k.factorial:ℝ))) := by
  have hh := (isEquivalent_choose k).div
    (Asymptotics.IsEquivalent.refl (u:=fun n : ℕ => (n:ℝ)^k))
  apply hh.symm.tendsto_nhds
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  simp only [Pi.div_apply]
  field_simp

lemma tf_inv_pow {k : ℕ} (hk : 0<k) :
    Tendsto (fun n : ℕ => ((n:ℝ)^k)⁻¹) atTop (𝓝 0) :=
  (tendsto_pow_atTop hk.ne' |>.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop

lemma tf_choose_small {k r g : ℕ} (h : k<r) (hg : 0<g) :
    Tendsto (fun z : ℕ => ((z*g).choose k:ℝ)/(z:ℝ)^r) atTop (𝓝 0) := by
  have h1 : Tendsto (fun z : ℕ => z*g) atTop atTop :=
    tendsto_atTop_mono (fun z => Nat.le_mul_of_pos_right z hg) tendsto_id
  have h2 := (((tf_choose k).comp h1).mul_const ((g:ℝ)^k)).mul (tf_inv_pow (by omega : 0<r-k))
  rw [mul_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with z hz
  simp only [Function.comp_apply,Nat.cast_mul,mul_pow]
  conv_rhs => rw [show (z:ℝ)^r=(z:ℝ)^k*(z:ℝ)^(r-k) by rw [← pow_add,Nat.add_sub_of_le h.le]]
  field_simp
