import R9
namespace A239428.Triple
open OMA.S_oeis_a239428 A239428.Sift
open Filter Finset
open Real (log)

theorem log_coeff {B : ℝ} (hb : 0 < B) :
    ∀ᶠ k : ℕ in atTop, B * (1+10*log (large k))^12 ≤ k := by
  have he : (0:ℝ) < 1 / (256 * B * 11^12) := by positivity
  have ht := large_tends.eventually (Sharp.pow_log_small 12 he)
  have hh := (Real.tendsto_log_atTop.comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp large_tends))
  filter_upwards [ht,hh.eventually (eventually_ge_atTop 1)] with k hk h₁
  change 1 ≤ log (large k) at h₁
  have h₂ := pow_le_pow_left₀ (by linarith : 0 ≤ 1+10*log (large k))
    (show 1+10*log (large k) ≤ 11*log (large k) by linarith) 12
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : (0:ℝ)<256*B*11^12)] at hk
  rw [show (large k:ℝ) = 256*(k:ℝ) by simp [large]] at hk h₂ ⊢
  linarith only [hk,mul_le_mul_of_nonneg_left h₂ hb.le]

theorem coeff_small {B : ℝ} (hb : 0 < B) :
    ∀ᶠ k : ℕ in atTop, ∀ h : ℕ, h^4 ≤ k →
      B * (h:ℝ)^3 * (1+10*log (large k))^3 ≤ k := by
  filter_upwards [log_coeff (pow_pos hb 4)] with k hk
  intro h hh
  have hh' : (h:ℝ)^4 ≤ k := by exact_mod_cast hh
  have h₁ := pow_le_pow_left₀ (by positivity) hh' 3
  apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity)
  have ht := mul_le_mul hk h₁ (by positivity)
    (by positivity : (0:ℝ) ≤ k)
  linarith only [ht]

theorem plain_small {A : ℝ} (ha : 0 < A) :
    ∀ᶠ n : ℕ in atTop, ∀ h : ℕ, h^4 ≤ order n →
      A * (order n:ℝ)^2 * (24+2*(depth (order n):ℝ)+h) ≤ n := by
  filter_upwards [order_tends.eventually (eventually_ge_atTop 1600),
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp order_tends).eventually
      (eventually_ge_atTop (4*A))] with n hk hA
  intro h hh
  have hd := deep_enough hk
  unfold large at hd
  have hl := radius_le hh
  have ho : order n ≤ n := Nat.log_le_self _ _
  have hp := depth_pow (by omega : 0 < n)
  have h₀ : 1 ≤ depth (order n) := by omega
  have hx := (Nat.pow_le_pow_right h₀ (by decide : 4 ≤ 80)).trans hp
  have hy : (depth (order n):ℝ)^4 ≤ n := by exact_mod_cast hx
  have h₁ : (order n:ℝ) ≤ depth (order n) := by
    exact_mod_cast (by omega : order n ≤ depth (order n))
  have h₂ : 24+2*(depth (order n):ℝ)+h ≤ 4*(depth (order n):ℝ) := by
    exact_mod_cast (by omega : 24+2*depth (order n)+h ≤ 4*depth (order n))
  change 4*A ≤ (order n:ℝ) at hA
  calc
    _ ≤ A * (depth (order n):ℝ)^2 * (4 * depth (order n)) := by gcongr
    _ ≤ _ := by
      linarith only [hy,mul_le_mul_of_nonneg_right (hA.trans h₁)
        (show 0 ≤ (depth (order n):ℝ)^3 by positivity)]
end A239428.Triple
