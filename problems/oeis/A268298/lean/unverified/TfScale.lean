import TfHole
open Finset OMA.S_oeis_a268298
namespace A268298

open Filter MeasureTheory Topology Set ArithmeticFunction

lemma tf_base_abs {L : ℕ} (hL : 1<L) :
    Tendsto (fun z : ℕ => |(tfBase L z:ℝ)|/(z:ℝ)^(L-1)) atTop
      (𝓝 (1/(L-1).factorial : ℝ)) := by
  simpa [abs_div,abs_pow] using (tf_base_limit hL).abs

lemma tf_base_scale {L : ℕ} (hL : 1<L) {t q : ℕ → ℕ} {c : ℝ}
    (ht : Tendsto t atTop atTop) (hq : Tendsto q atTop atTop)
    (hc : Tendsto (fun i => (t i:ℝ)/q i) atTop (𝓝 c)) :
    Tendsto (fun i => |(tfBase L (t i*q i):ℝ)|/(q i:ℝ)^(2*(L-1))) atTop
      (𝓝 (c^(L-1)/(L-1).factorial)) := by
  have hz : Tendsto (fun i => t i*q i) atTop atTop := tendsto_atTop_mono'
    atTop (by filter_upwards [ht.eventually (eventually_gt_atTop 0)] with i hi using
      Nat.le_mul_of_pos_left _ hi) hq
  have h := ((tf_base_abs hL).comp hz).mul (hc.pow (L-1))
  rw [one_div,inv_mul_eq_div] at h
  refine h.congr' ?_
  filter_upwards [ht.eventually (eventually_gt_atTop 0),hq.eventually (eventually_gt_atTop 0)] with i hi hj
  simp only [Function.comp_apply,Nat.cast_mul,mul_pow,div_pow,pow_mul,sq]
  field_simp

lemma tf_scaled_choose (r : ℕ) {n q : ℕ → ℕ} {u : ℝ}
    (hn : Tendsto n atTop atTop) (hq : Tendsto q atTop atTop)
    (hu : Tendsto (fun i => (n i:ℝ)/q i) atTop (𝓝 u)) :
    Tendsto (fun i => ((n i).choose r:ℝ)/(q i:ℝ)^r) atTop (𝓝 (u^r/r.factorial)) := by
  have h := ((tf_choose r).comp hn).mul (hu.pow r)
  rw [one_div,inv_mul_eq_div] at h
  refine h.congr' ?_
  filter_upwards [hn.eventually (eventually_gt_atTop 0),hq.eventually (eventually_gt_atTop 0)] with i hi hj
  simp only [Function.comp_apply,div_pow]
  field_simp

lemma tf_factor {r : ℕ} (hr : 2≤r) {c u : ℝ} (hc : 0<c) (hu : u^2=(r+1:ℝ)*c) :
    u^(2*r)/(2*r).factorial < c^r/r.factorial := by
  have h := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_ascFactorial r hr) (Nat.factorial_pos r)
  rw [Nat.factorial_mul_ascFactorial,←two_mul] at h
  have h' : (r.factorial:ℝ)*(r+1:ℝ)^r < (2*r).factorial := by exact_mod_cast h
  rw [pow_mul,hu,mul_pow,div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_lt_mul_of_pos_right h' (by positivity : 0<c^r)]
