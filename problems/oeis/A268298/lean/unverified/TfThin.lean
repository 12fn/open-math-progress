import TfNonzero
open Finset OMA.S_oeis_a268298
namespace A268298

open Filter MeasureTheory Topology Set ArithmeticFunction

def TfThin (q : ℕ → ℕ) (v : ℕ → ℤ) : Prop :=
  ∀ ε : ℝ, 0<ε → ∀ᶠ i in atTop, |(v i:ℝ)| ≤ Real.exp (ε*q i)

lemma tf_thin_congr {q : ℕ → ℕ} {v w : ℕ → ℤ} (hv : TfThin q v) (h : v =ᶠ[atTop] w) :
    TfThin q w := by
  intro ε hε
  filter_upwards [hv ε hε,h] with i hi he
  rwa [←he]

lemma tf_thin_add {q : ℕ → ℕ} (hq : Tendsto q atTop atTop) {v w : ℕ → ℤ}
    (hv : TfThin q v) (hw : TfThin q w) : TfThin q (fun i => v i+w i) := by
  intro ε hε
  have h : Tendsto (fun i => Real.exp (ε/2*(q i:ℝ))) atTop atTop :=
    Real.tendsto_exp_atTop.comp ((tendsto_natCast_atTop_atTop.comp hq).const_mul_atTop (by positivity))
  filter_upwards [hv _ (half_pos hε),hw _ (half_pos hε),h.eventually (eventually_ge_atTop 2)] with i hi hj hk
  rw [Int.cast_add,show ε*(q i:ℝ)=ε/2*q i+ε/2*q i by ring,Real.exp_add]
  exact (abs_add_le _ _).trans (by nlinarith [Real.exp_pos (ε/2*(q i:ℝ))])

lemma tf_thin_poly {q : ℕ → ℕ} (hq : Tendsto q atTop atTop) {v : ℕ → ℤ} {r : ℕ} {B : ℝ}
    (hv : Tendsto (fun i => |(v i:ℝ)|/(q i:ℝ)^r) atTop (𝓝 B)) : TfThin q v := by
  intro ε hε
  have h : Tendsto (fun i => ε*(q i:ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp hq).const_mul_atTop hε
  have h1 := hv.mul ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero r).comp h)
  rw [mul_zero] at h1
  filter_upwards [h1.eventually (gt_mem_nhds (by positivity : 0<ε^r)), hq.eventually
    (eventually_gt_atTop 0)] with i hi hq'
  simp only [Function.comp_apply,Real.exp_neg,mul_pow] at hi
  field_simp at hi
  exact hi.le

lemma tf_base_thin {t q : ℕ → ℕ} {c : ℝ} (s : TfSeq t q c) {L : ℕ} (hL : 1<L) :
    TfThin q (fun i => tfBase L (t i*q i)) :=
  tf_thin_poly s.tq (tf_base_scale hL s.tt s.tq s.tc)
