import R10
namespace A239428.Triple
open OMA.S_oeis_a239428 A239428.Sift
open Filter Finset
open Real (log)

theorem sieve_error {A : ℝ} (ha : 0 < A) :
    ∀ᶠ n : ℕ in atTop, ∀ h : ℕ, h^4 ≤ order n →
      A * (order n:ℝ)^2 * (8*(h:ℝ)^3 *
        error (large (order n)) (depth (order n)) (4*n)) ≤ n := by
  have hb := base_pos 8
  let B := A*8*2048*4*320^3 / (base 8)^3
  have hB : 0 < B := by unfold B;positivity
  filter_upwards [order_tends.eventually (eventually_ge_atTop 1600),
    order_tends.eventually (coeff_small hB)] with n hk he
  intro h hh
  let k := order n
  have hg : B*h^3*(1+10*log (large k))^3 ≤ (k:ℝ) := he h hh
  unfold B at hg
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity : (0:ℝ) < base 8^3)] at hg
  have hd := depth_log (k := k) hk
  have hk' : 0 < k := by unfold k; omega
  have hl : 0 < log (depth k) :=
    by linarith only [hd,show (0:ℝ) < k by positivity]
  have ht := pow_le_pow_left₀ (by positivity) hd 3
  change A * (k:ℝ)^2 * (8*(h:ℝ)^3 * error (large k) (depth k) (4*n)) ≤ n
  rw [error,← mul_div_assoc,← mul_div_assoc,div_le_iff₀ (by positivity)]
  push_cast
  have h₁ := mul_le_mul_of_nonneg_right hg (show 0 ≤ (k:ℝ)^2 * n by positivity)
  have h₂ := mul_le_mul_of_nonneg_right ht (show 0 ≤ (base 8)^3 * n by positivity)
  linarith only [h₁,h₂]

noncomputable def remainder (n h : ℕ) : ℝ :=
  budget (large (order n)) (depth (order n)) (4*n) h

theorem remainder_pos (n h : ℕ) : 0 < remainder n h := by
  unfold remainder budget
  have := error_nonneg (large (order n)) (depth (order n)) (4*n)
  positivity

theorem remainder_small {A : ℝ} (ha : 0 < A) :
    ∀ᶠ n : ℕ in atTop, ∀ h : ℕ, h^4 ≤ order n →
      A * (order n:ℝ)^2 * (22 + remainder n h) ≤ n := by
  filter_upwards [plain_small (by positivity : 0 < 2*A),
    sieve_error (by positivity : 0 < 2*A)] with n hp he
  intro h hh
  unfold remainder budget
  linarith only [hp h hh,he h hh]

theorem almost_superadditive {A : ℝ} (ha : 0 < A) :
    ∀ᶠ n : ℕ in atTop, a n ≤ 1 → ∀ d e : ℕ, (d+e)^4 ≤ order n →
      A * (order n:ℝ)^2 * (count (n-d)+count (n-e)-count (n-(d+e))) ≤ n := by
  filter_upwards [order_tends.eventually (eventually_ge_atTop 1600),
    remainder_small (by positivity : 0 < 2*A)] with n hk hr
  intro hc d e he
  obtain ⟨s,h₁,h₂⟩ := canonical hk he
  have ht := adjacent (d := d) (e := e) s h₁ h₂ (by omega) (by omega)
  have hc' : count n ≤ 2 := by unfold count;exact_mod_cast ordered_small hc
  have hv : count (n-d)+count (n-e)-count (n-(d+e)) ≤ 2*(22+remainder n (d+e)) := by
    unfold remainder
    linarith
  linarith only [hr _ he,mul_le_mul_of_nonneg_left hv
    (show 0 ≤ A*(order n:ℝ)^2 by positivity)]
end A239428.Triple
