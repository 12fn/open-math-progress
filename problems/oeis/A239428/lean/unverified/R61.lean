import R60
namespace A239428.Grid
open Triple (order depth large base base_pos depth_log)
open Real (log)
open Filter

theorem compare :
    ∀ᶠ N : ℕ in atTop, ∀ h : ℕ, h^4 ≤ (order N)^3 →
    (h:ℝ)*err4 N ≤ err3 N := by
  have hb := base_pos 8
  filter_upwards [Triple.order_tends.eventually (eventually_ge_atTop 1600),
    Triple.order_tends.eventually (Ramp.coeff_small
      (by positivity : 0 < 320/base 8))] with N hk hc
  intro h hh
  let k := order N
  have ht := hc h hh
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ hb] at ht
  have hl := depth_log hk
  have hp : (0:ℝ) < order N := by positivity
  have hY : 0 < log (depth (order N)) := by linarith
  have hv := Real.log_natCast_nonneg (large (order N))
  have hw := le_self_pow₀ (show 1 ≤ 1+10*log (large (order N)) by linarith) (by decide : 3 ≠ 0)
  have hm : (h:ℝ) * (1+10*log (large k)) ≤ base 8 * log (depth k) := by
    unfold k
    linarith only [ht,mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (α := ℝ) h),
      mul_le_mul_of_nonneg_left hl hb.le]
  unfold err4 Four.error err3 Triple.error
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  unfold k at hm
  have hh := mul_le_mul_of_nonneg_left hm
    (show 0 ≤ 2048 * (↑(4*N:ℕ):ℝ) * (1+10*log (large (order N)))^3 *
      (base 8 * log (depth (order N)))^3 by positivity)
  linarith only [hh]

theorem small_bill {A : ℝ} (ha : 0 < A) :
    ∀ᶠ N : ℕ in atTop, ∀ h : ℕ, h^4 ≤ (order N)^3 →
      64*A*(order N:ℝ)^2 * bill N h ≤ N := by
  filter_upwards [compare,Ramp.sieve_error (by positivity : 0 < 48*A)] with N hc he
  intro h hh
  have ht : 64*A*(order N:ℝ)^2 * bill N h ≤ 48*A*(order N:ℝ)^2 * (8*h*err3 N) := by
    have hu := mul_le_mul_of_nonneg_left (hc h hh)
      (show 0 ≤ A * (order N:ℝ)^2 * h by positivity)
    unfold bill
    linarith only [hu]
  exact ht.trans (he h hh)
end A239428.Grid
