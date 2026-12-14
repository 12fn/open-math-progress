import TfScale
open Finset OMA.S_oeis_a268298
namespace A268298

open Filter MeasureTheory Topology Set ArithmeticFunction

lemma tf_between {r : ℕ} (hr : 0<r) {n q : ℕ → ℕ} {w : ℕ → ℤ} {u v : ℝ}
    (hn : Tendsto n atTop atTop) (hq : Tendsto q atTop atTop)
    (hu : Tendsto (fun i => (n i:ℝ)/q i) atTop (𝓝 u)) (hu0 : 0<u)
    (hw : Tendsto (fun i => |(w i:ℝ)|/(q i:ℝ)^r) atTop (𝓝 v))
    (hv : u^r/r.factorial<v) :
    ∀ᶠ i in atTop, ((n i).choose r:ℤ)+1 < |w i| ∧ |w i|<((n i).choose (r+1):ℤ) := by
  have h1 := (tf_scaled_choose r hn hq hu).add ((tf_inv_pow hr).comp hq)
  rw [add_zero] at h1
  have h2 := hw.mul ((tf_inv_pow (k:=1) (by decide)).comp hq)
  rw [mul_zero] at h2
  filter_upwards [h1.eventually_lt hw hv,
    h2.eventually_lt (tf_scaled_choose (r+1) hn hq hu) (by positivity),
    hq.eventually (eventually_gt_atTop 0)] with i hi hj hqi
  simp only [Function.comp_apply,inv_eq_one_div,←add_div] at hi
  simp only [Function.comp_apply,pow_one,←div_eq_mul_inv] at hj
  rw [←div_mul_eq_div_div, pow_succ] at hj
  constructor
  · exact_mod_cast (div_lt_div_iff_of_pos_right (by positivity : (0:ℝ)<(q i:ℝ)^r)).mp hi
  · exact_mod_cast (div_lt_div_iff_of_pos_right (by positivity : (0:ℝ)<(q i:ℝ)^r*q i)).mp hj
