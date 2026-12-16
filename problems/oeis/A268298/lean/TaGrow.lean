import TaDouble
open Finset OMA.S_oeis_a268298
namespace A268298

open Filter MeasureTheory Topology Set ArithmeticFunction

lemma ta_log_sqrt {x : ℝ} (hx : 0<x) : Real.log x ≤ 2*Real.sqrt x := by
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hx)
  rw [Real.log_sqrt hx.le] at h
  linarith

lemma ta_choose_log {p x y : ℕ} (hp : 256≤p) (hx : p<x) (hy : x≤y) (hy' : y≤p*x) :
    Real.log ((x*y).choose (p-1)) ≤ 6*p*Real.sqrt (x:ℝ) := by
  have hx0 : 0<x := by omega
  have hy0 : 0<y := by omega
  have hp0 : 0<p := by omega
  have hc : 0<(x*y).choose (p-1) := Nat.choose_pos ((show p-1≤x by omega).trans (Nat.le_mul_of_pos_right x (by omega)))
  have h1 : (x*y).choose (p-1) ≤ (x^3)^p :=
    (Nat.choose_le_pow _ _).trans (by
      have h2 : x*y ≤ x^3 := by nlinarith [Nat.mul_le_mul_left x hy',Nat.mul_le_mul_right (x^2) hx.le]
      exact (Nat.pow_le_pow_left h2 _).trans (Nat.pow_le_pow_right (by positivity) (by omega)))
  have h2 := Real.log_le_log (Nat.cast_pos (α:=ℝ) |>.mpr hc) (Nat.cast_le.mpr h1)
  rw [Nat.cast_pow,Nat.cast_pow,Real.log_pow,Real.log_pow] at h2
  norm_num at h2
  linarith only [h2,mul_le_mul_of_nonneg_left (ta_log_sqrt (Nat.cast_pos.mpr hx0)) (Nat.cast_nonneg (α:=ℝ) p)]

lemma ta_common_large {p : ℕ} (hp : 256≤p) :
    ∀ᶠ x : ℕ in atTop, ∀ y : ℕ, p*x≤y+3*x → y+x≤p*x →
    ¬ (∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ (p*x).choose (y-1) → ℓ ∣ (p*y).choose (x-1) →
       ℓ ∣ (x*y).choose (p-1)) := by
  have hp0 : 0<p := by omega
  obtain ⟨C,hc,hf⟩ := ta_rel_interval (show 0 < 1/(100*(p:ℝ)^2) by positivity)
  obtain ⟨B,hB⟩ := eventually_atTop.1 hf
  filter_upwards [eventually_gt_atTop p, tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop B),
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop ((6*C*p)^2))] with x hx hb hx' y hy hy' hd
  obtain ⟨Z,hz,he⟩ := ta_double hp (by omega : 10<x) hy hy'
  have hxy : x≤y := by nlinarith
  have h0 : 0<(x*y).choose (p-1) := Nat.choose_pos ((show p-1≤x by omega).trans (Nat.le_mul_of_pos_right x (by omega)))
  have h1 := hB Z (hb.trans hz).le _ h0 (fun ℓ hl h2 h3 =>
    hd ℓ hl (he ℓ hl h2 h3).1 (he ℓ hl h2 h3).2)
  have h2 := mul_le_mul_of_nonneg_left (ta_choose_log hp hx hxy (by omega)) hc.le
  have h3 : 6*C*p < Real.sqrt x := Real.lt_sqrt_of_sq_lt hx'
  have h4 := mul_lt_mul_of_pos_right h3 (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega) : 0<(x:ℝ)))
  nlinarith only [h1,hz,h2,h4,Real.sq_sqrt (Nat.cast_nonneg x)]
