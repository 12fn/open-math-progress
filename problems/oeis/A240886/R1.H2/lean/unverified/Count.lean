import TargetRed
namespace TernaryBound
open Real Chebyshev MeasureTheory Finset

def ThetaBound : Prop :=
  ∀ t : ℝ, 450000000 ≤ t → |theta t - t| ≤ t / 200

lemma integral_cap {a b c : ℝ} (ha : 2 ≤ a) (hab : a ≤ b)
    (h : ∀ t ∈ Set.Icc a b, theta t / (t * log t ^ 2) ≤ c) :
    (∫ t in a..b, theta t / (t * log t ^ 2)) ≤ (b-a)*c := by
  have hi : IntervalIntegrable (fun t => theta t / (t * log t ^ 2)) volume a b := by
    apply intervalIntegrable_iff.mpr
    rw [Set.uIoc_of_le hab, ← integrableOn_Icc_iff_integrableOn_Ioc]
    exact (integrableOn_theta_div_id_mul_log_sq b).mono_set
      (Set.Icc_subset_Icc ha le_rfl)
  simpa using intervalIntegral.integral_mono_on hab hi
    (intervalIntegrable_const (c := c)) h

lemma count_wide (ht : ThetaBound) {x w : ℝ} (hw : 900 ≤ w) (hu : w ≤ 1800)
    (hx : 10^18 ≤ x) (hlog : 1.0973*w ≤ log x) :
    (Nat.primeCounting ⌊x⌋₊ : ℝ) * w ≤ 0.917*x := by
  let b := x / 10^9
  have hx2 : 2 ≤ x := by linarith
  have hb : 450000000 ≤ b := by dsimp [b]; linarith
  have hb2 : 2 ≤ b := by linarith
  have hbx : b ≤ x := by dsimp [b]; linarith
  have hw0 : 0 < w := by linarith
  have hx0 : 0 < x := by linarith
  have hs : log (10:ℝ) ≤ 3 := by
    have hx' := log_le_log (by norm_num) (show (10:ℝ) ≤ 2^4 by norm_num)
    rw [log_pow] at hx'
    push_cast at hx'
    linarith [Real.log_two_lt_d9]
  have hlb : 1.06*w ≤ log b := by
    rw [show b = x / 10^9 from rfl, log_div (ne_of_gt hx0) (by norm_num), log_pow]
    push_cast
    linarith
  have piece₁ := integral_cap (a := 2) le_rfl hb2 (c := 4) (by
    intro t ht'
    have tt := ht'.1
    have lt := (Real.log_two_gt_d9.trans_le (log_le_log (by norm_num) tt))
    have lt2 : 0.4 ≤ log t ^ 2 := by nlinarith
    have l4 : log 4 ≤ 1.6 := by
      rw [show (4:ℝ) = 2^2 by norm_num, log_pow]
      push_cast
      linarith [Real.log_two_lt_d9]
    have tp : 0 < t := by linarith
    apply (div_le_iff₀ (by have : 0 < log t := (by linarith); positivity)).mpr
    exact (theta_le_log4_mul_x tp.le).trans (by nlinarith [mul_le_mul_of_nonneg_left lt2 tp.le]))
  have piece₂ := integral_cap hb2 hbx (c := 0.001/w) (by
    intro t ht'
    have tlo := ht'.1
    have tp : 0 < t := by linarith
    have lt := hlb.trans (log_le_log (by linarith) tlo)
    have lt2 : 1005*w ≤ log t ^ 2 := by
      nlinarith [sq_le_sq₀ (by positivity : 0 ≤ 1.06*w) (by linarith : 0 ≤ log t) |>.mpr lt]
    have hθ := (abs_le.mp (ht t (hb.trans tlo))).2
    apply (div_le_div_iff₀ (by have : 0 < log t := (by linarith); positivity) hw0).mpr
    nlinarith only [mul_le_mul_of_nonneg_left lt2 tp.le,
      mul_le_mul_of_nonneg_right hθ hw0.le])
  have intg (a t : ℝ) (h₂ : 2 ≤ a) (ha : a ≤ t) :
      IntervalIntegrable (fun z => theta z / (z * log z ^ 2)) volume a t := by
    apply intervalIntegrable_iff.mpr
    rw [Set.uIoc_of_le ha, ← integrableOn_Icc_iff_integrableOn_Ioc]
    exact (integrableOn_theta_div_id_mul_log_sq t).mono_set (Set.Icc_subset_Icc h₂ le_rfl)
  rw [primeCounting_eq_theta_div_log_add_integral hx2,
    ← intervalIntegral.integral_add_adjacent_intervals (intg 2 b le_rfl hb2) (intg b x hb2 hbx)]
  have first : theta x / log x * w ≤ 0.91599*x := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < log x)]
    have hθ := (abs_le.mp (ht x (by linarith))).2
    nlinarith only [mul_le_mul_of_nonneg_left hlog hx0.le,
      mul_le_mul_of_nonneg_right hθ hw0.le, mul_pos hx0 hw0]
  have m₁ : (b-2)*4*w ≤ 0.00001*x := by
    dsimp [b]
    nlinarith [mul_le_mul_of_nonneg_left hu hx0.le]
  have m₂ : (x-b)*(0.001/w)*w ≤ 0.001*x := by
    rw [mul_assoc, div_mul_cancel₀ _ hw0.ne']
    linarith
  linarith only [first, (mul_le_mul_of_nonneg_right piece₁ hw0.le).trans m₁,
    (mul_le_mul_of_nonneg_right piece₂ hw0.le).trans m₂]

lemma card_wide (ht : ThetaBound) {w n : ℕ} (hw : 900 ≤ w) (hu : w ≤ 1800)
    (hn : 3^(w-1) ≤ n) :
    (((range n).filter Nat.Prime).card : ℚ) * w ≤ 917/1000*n := by
  have n₀ : 10^18 ≤ n := (show 10^18 ≤ 3^40 by decide).trans
    ((Nat.pow_le_pow_right (by decide) (show 40 ≤ w-1 by omega)).trans hn)
  have lo : (900 : ℝ) ≤ w := by exact_mod_cast hw
  have hi : (w : ℝ) ≤ 1800 := by exact_mod_cast hu
  have l := log_le_log (show (0:ℝ) < 3^(w-1) by positivity)
    (show (3:ℝ)^(w-1) ≤ n by exact_mod_cast hn)
  rw [log_pow, Nat.cast_sub (by omega : 1 ≤ w), Nat.cast_one] at l
  have hlog : 1.0973*(w:ℝ) ≤ log n := by
    nlinarith only [l, lo, mul_le_mul_of_nonneg_left Real.log_three_gt_d9.le
      (show 0 ≤ (w:ℝ)-1 by linarith)]
  have pc := count_wide ht lo hi (by exact_mod_cast n₀) hlog
  rw [Nat.floor_natCast] at pc
  have hcard : ((range n).filter Nat.Prime).card ≤ n.primeCounting := by
    change n.primesBelow.card ≤ _
    rw [Nat.primesBelow_card_eq_primeCounting']
    exact Nat.monotone_primeCounting' (Nat.le_succ _)
  have result : (((range n).filter Nat.Prime).card : ℝ) * w ≤ 917/1000*n :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (Nat.cast_nonneg w)).trans
      (by linarith only [pc])
  have nat : 1000 * (((range n).filter Nat.Prime).card * w) ≤ 917*n := by
    exact_mod_cast (show (1000:ℝ)*(((range n).filter Nat.Prime).card * (w:ℝ)) ≤ 917*n by linarith only [result])
  have rat : (1000:ℚ)*(((range n).filter Nat.Prime).card * (w:ℚ)) ≤ 917*n := by exact_mod_cast nat
  linarith only [rat]
