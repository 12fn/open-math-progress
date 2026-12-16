import TmThin
open Finset OMA.S_oeis_a268298
namespace A268298

open Filter MeasureTheory Topology Set ArithmeticFunction

lemma tm_choose_exp {n k : ℕ} (hn : 0<n) (hk : 0<k) :
    (n.choose k:ℝ) ≤ Real.exp (k+k*Real.log ((n:ℝ)/k)) := by
  have h0 : 0<(n:ℝ)/k := by positivity
  rw [Real.exp_add,Real.exp_nat_mul,Real.exp_log h0]
  refine (Nat.choose_le_pow_div (α:=ℝ) k n).trans ?_
  have h := mul_le_mul_of_nonneg_right (Real.pow_div_factorial_le_exp (k:ℝ)
    (by positivity) k) (pow_nonneg h0.le k)
  exact le_trans (by rw [div_pow];field_simp;exact le_rfl) h

lemma tm_sqrt_frac {a : ℝ} (ha : 0<a) : a*Real.sqrt (a⁻¹)=Real.sqrt a := by
  rw [Real.sqrt_inv,←div_eq_mul_inv,div_eq_iff (Real.sqrt_pos.2 ha).ne',
    Real.mul_self_sqrt ha.le]

lemma tm_choose_est {n k q : ℝ} (hn : 0<n) (hk : 0<k) (hq : 0<q) (h : n*k≤4*q^2) :
    (k+k*Real.log (n/k))/q ≤ k/q*(1+Real.log 4)+4*Real.sqrt (k/q) := by
  have h1 : n/k≤4*((k/q)⁻¹)^2 := by rw [inv_div];field_simp;linarith
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at h2
  norm_num only [Nat.cast_ofNat] at h2
  have h3 := ta_log_sqrt (by positivity : 0<(k/q)⁻¹)
  have h4 : Real.log (n/k) ≤ Real.log 4+4*Real.sqrt ((k/q)⁻¹) := by linarith
  have h5 := mul_le_mul_of_nonneg_left h4 (div_pos hk hq).le
  rw [←tm_sqrt_frac (div_pos hk hq),add_div,mul_div_right_comm]
  linarith only [h5]

lemma tm_thin_small {q n k : ℕ → ℕ} (hq : Tendsto q atTop atTop)
    (h : ∀ᶠ i in atTop, 0<n i ∧ 0<k i ∧ n i*k i≤4*(q i)^2)
    (hk : Tendsto (fun i => (k i:ℝ)/q i) atTop (𝓝 0)) :
    TfThin q (fun i => (n i).choose (k i)) := by
  intro ε hε
  have hh := (hk.mul_const (1+Real.log 4)).add (hk.sqrt.const_mul 4)
  rw [Real.sqrt_zero,mul_zero,zero_mul,add_zero] at hh
  filter_upwards [h,hh.eventually (gt_mem_nhds hε),hq.eventually (eventually_gt_atTop 0)]
    with i hi hj hqi
  obtain ⟨hn,hk',hl⟩ := hi
  have hu := tm_choose_est (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr hk') (Nat.cast_pos.mpr hqi)
    (by exact_mod_cast hl)
  rw [Int.cast_natCast,abs_of_nonneg (by positivity)]
  exact (tm_choose_exp hn hk').trans (Real.exp_le_exp.mpr ((div_le_iff₀ (by positivity)).mp
    (hu.trans hj.le)))
