import Floss
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma log_slack {t : ℝ} (ht : 0 < t) :
    ∀ᶠ R : ℕ in atTop, 2 * Real.log (Real.log R) + 10 ≤ t * Real.log R := by
  have h := Real.isLittleO_log_id_atTop.bound (by positivity : 0 < t/4)
  have ha := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ha.eventually h,ha.eventually (eventually_ge_atTop (20/t))] with R hh hl
  simp only [Function.comp_apply,Real.norm_eq_abs,id_eq,abs_of_nonneg (log_nat_nonneg R)] at hh hl
  rw [div_le_iff₀ ht] at hl
  linarith [le_abs_self (Real.log (Real.log R))]

lemma cutoff_moduli {t : ℝ} (ht : 0 < t) :
    ∀ᶠ R : ℕ in atTop, ∃ Q : ℕ, 0 < Q ∧ Q ≤ R ∧ (Q:ℝ)*(Real.log R)^2 ≤ R ∧
      ∀ L : ℝ, (R:ℝ) ≤ L → L ≤ 5*R → (1-t)*Real.log L ≤ Real.log Q - 2 := by
  have htend := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hlim : Tendsto (fun R : ℕ => Real.log R ^ 2 / R) atTop (nhds 0) := by
    simpa [Function.comp_def] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp htend
  filter_upwards [log_slack ht,eventually_ge_atTop 3,
    hlim.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1))] with R hs hr hsmall
  have hr' : (3:ℝ) ≤ R := by exact_mod_cast hr
  have hl : 1 ≤ Real.log R := (Real.le_log_iff_exp_le (by positivity)).mpr
    (by linarith [Real.exp_one_lt_d9])
  have hl0 : 0 < Real.log R := by linarith
  have hlow : (Real.log R)^2 ≤ R := (div_le_one (by positivity : (0:ℝ) < R)).mp hsmall
  let Q := ⌊(R:ℝ)/(Real.log R)^2⌋₊
  have hQ : 0 < Q := Nat.floor_pos.mpr ((one_le_div (by positivity)).mpr hlow)
  have hq : (Q:ℝ)*(Real.log R)^2 ≤ R := (le_div_iff₀ (by positivity)).mp
    (Nat.floor_le (by positivity))
  have hle : Q ≤ R := by
    have h := mul_le_mul_of_nonneg_left (one_le_pow₀ hl (n:=2)) (Nat.cast_nonneg (α:=ℝ) Q)
    exact Nat.cast_le (α:=ℝ) |>.mp (by linarith)
  refine ⟨Q,hQ,hle,hq,fun L hL hL' => ?_⟩
  have hQ1 : (1:ℝ) ≤ Q := by exact_mod_cast hQ
  have hu : (R:ℝ) ≤ 2*Q*(Real.log R)^2 := by
    rw [← div_le_iff₀ (by positivity)]
    exact (Nat.lt_floor_add_one _).le.trans (by change (Q:ℝ) + 1 ≤ 2*Q; linarith)
  have h1 := Real.log_le_log (by positivity) hu
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow] at h1
  norm_num only [Nat.cast_ofNat] at h1
  have h2 := Real.log_le_log (by linarith : 0 < L) hL'
  rw [Real.log_mul (by norm_num) (by positivity)] at h2
  have h3 := Real.log_le_log (by positivity) hL
  linarith only [hs,h1,h2,mul_le_mul_of_nonneg_left h3 ht.le,Real.log_two_lt_d9,
    Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 5)]

lemma cutoff_size : ∀ᶠ R : ℕ in atTop, ∀ p, scale p = R →
    (R:ℝ) ≤ Real.log (Real.log p) ∧ Real.log (Real.log p) ≤ 5 * R := by
  filter_upwards [eventually_ge_atTop 1,loglog_upper] with R hr hu p hs
  have hp := (level_ge R).trans_lt (scale_prime hs hr)
  have hx : p ≤ sizeR R := by have := scale_le p; rw [hs] at this; omega
  refine ⟨(mass_compare hr hs).1,le_trans ?_ hu⟩
  exact Real.log_le_log (Real.log_pos (by exact_mod_cast (show 1 < p by omega)))
    (Real.log_le_log (by positivity) (Nat.cast_le.mpr hx))
#print axioms cutoff_moduli
end OMA.A277312
