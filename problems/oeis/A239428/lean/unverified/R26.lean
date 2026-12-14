import R25
namespace A239428.Ramp
open OMA.S_oeis_a239428 A239428.Sift
open Triple (order depth large order_tends depth_log base base_pos error count)
open Filter Finset
open Real (log)

theorem radius {k h : ℕ} (hh : h^4 ≤ k^3) : h ≤ k := by
  rcases Nat.eq_zero_or_pos k with he|he
  · subst k
    simpa using hh
  apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by omega)
  exact hh.trans (Nat.pow_le_pow_right he (by decide))

theorem coeff_small {B : ℝ} (hb : 0 < B) :
    ∀ᶠ k : ℕ in atTop, ∀ h : ℕ, h^4 ≤ k^3 →
      B * (h:ℝ) * (1+10*log (large k))^3 ≤ k := by
  filter_upwards [Triple.log_coeff (pow_pos hb 4)] with k hk
  intro h hh
  have hh' : (h:ℝ)^4 ≤ (k:ℝ)^3 := by exact_mod_cast hh
  apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity)
  have ht := mul_le_mul hk hh' (by positivity) (by positivity : (0:ℝ) ≤ k)
  linarith only [ht]

theorem sieve_error {A : ℝ} (ha : 0 < A) :
    ∀ᶠ n : ℕ in atTop, ∀ h : ℕ, h^4 ≤ (order n)^3 →
      A * (order n:ℝ)^2 * (8*(h:ℝ) *
        error (large (order n)) (depth (order n)) (4*n)) ≤ n := by
  have hb := base_pos 8
  let B := A*8*2048*4*320^3 / (base 8)^3
  have hB : 0 < B := by unfold B;positivity
  filter_upwards [order_tends.eventually (eventually_ge_atTop 1600),
    order_tends.eventually (coeff_small hB)] with n hk he
  intro h hh
  let k := order n
  have hg : B*h*(1+10*log (large k))^3 ≤ (k:ℝ) := he h hh
  unfold B at hg
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity : (0:ℝ) < base 8^3)] at hg
  have hd := depth_log (k := k) hk
  have hk' : 0 < k := by unfold k; omega
  have hl : 0 < log (depth k) :=
    by linarith only [hd,show (0:ℝ) < k by positivity]
  have ht := pow_le_pow_left₀ (by positivity) hd 3
  change A * (k:ℝ)^2 * (8*(h:ℝ) * error (large k) (depth k) (4*n)) ≤ n
  rw [error,← mul_div_assoc,← mul_div_assoc,div_le_iff₀ (by positivity)]
  push_cast
  have h₁ := mul_le_mul_of_nonneg_right hg (show 0 ≤ (k:ℝ)^2 * n by positivity)
  have h₂ := mul_le_mul_of_nonneg_right ht (show 0 ≤ (base 8)^3 * n by positivity)
  linarith only [h₁,h₂]

theorem thin_small {A : ℝ} (ha : 0 < A) :
    ∀ᶠ m : ℕ in atTop, ∀ h : ℕ, h^4 ≤ (order m)^3 →
      A * (order m:ℝ)^2 * (4 + (thin m h).card) ≤ m := by
  filter_upwards [Triple.plain_small (by positivity : 0 < 4*A),
    sieve_error (by positivity : 0 < 4*A),order_tends.eventually (eventually_ge_atTop 1600)]
    with m hp he hk
  intro h hh
  have hd := Triple.deep_enough hk
  unfold large at hd
  have h₀ := radius hh
  have ht : (h:ℝ) ≤ depth (order m) := by exact_mod_cast (show h ≤ depth (order m) by omega)
  have hx := hp 0 (by simp)
  rw [Nat.cast_zero] at hx
  obtain ⟨s,hs⟩ := Four.canonical hk h₀
  have hu := candidates_bound s.toSettings (by omega : h ≤ m) (by omega)
  have hg := Nat.cast_le (α := ℝ) |>.mpr (thin_count m h (depth (order m)))
  push_cast at hg
  have hb : 4+((thin m h).card:ℝ) ≤
      2*(24+2*(depth (order m):ℝ)) + 2*(8*(h:ℝ) *
        error (large (order m)) (depth (order m)) (4*m)) := by
    linarith only [hg,hu,ht]
  linarith only [hx,he h hh,mul_le_mul_of_nonneg_left hb
    (show 0 ≤ A*(order m:ℝ)^2 by positivity)]

theorem before_drop {A : ℝ} (ha : 0 < A) :
    ∀ᶠ m : ℕ in atTop, Four.High A m → a (m+1) ≤ 1 →
      ∀ d : ℕ, d^4 ≤ (order m)^3 →
      ((d:ℝ)+1)*count m < 2*count (m-d) := by
  filter_upwards [thin_small (by positivity : 0 < 2*A)] with m hm
  intro hh he d hd
  have hl : 0 < A*(order m:ℝ)^2 :=
    pos_of_mul_pos_left ((Nat.cast_nonneg _).trans_lt hh) (by unfold count; positivity)
  unfold Four.High at hh
  have hs : 2*(4+((thin m d).card:ℝ)) < count m := by
    apply lt_of_mul_lt_mul_left _ hl.le
    linarith only [hm d hd,hh]
  have hr := ramp m (le_refl d)
  have hc := ordered_small he
  have ht : (d+1)*(ordered m).card ≤ (ordered (m-d)).card +
      (d+1)*(4+(thin m d).card) :=
    hr.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _)
  have hv := Nat.cast_le (α := ℝ) |>.mpr ht
  push_cast at hv
  unfold count at *
  linarith only [hv,mul_lt_mul_of_pos_left hs (by positivity : 0 < (d:ℝ)+1)]
end A239428.Ramp
#print axioms A239428.Ramp.before_drop
