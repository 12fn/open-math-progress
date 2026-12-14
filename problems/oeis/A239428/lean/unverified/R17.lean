import R16
namespace A239428.Four
open OMA.S_oeis_a239428 A239428.Sift
open Triple (large order depth order_tends depth_log base base_pos count)
open Filter Finset
open Real (log)

theorem sieve_error {A : ℝ} (ha : 0 < A) :
    ∀ᶠ n : ℕ in atTop, ∀ h : ℕ, h^3 ≤ order n →
      A * (order n:ℝ)^2 * (16*(h:ℝ)^4 *
        error (large (order n)) (depth (order n)) (4*n)) ≤ n := by
  have hb := base_pos 8
  let B := A*16*2048*4*320^4 / (base 8)^4
  have hB : 0 < B := by unfold B;positivity
  filter_upwards [order_tends.eventually (eventually_ge_atTop 1600),
    order_tends.eventually (coeff_small hB)] with n hk he
  intro h hh
  let k := order n
  have hg : B*h^4*(1+10*log (large k))^4 ≤ (k:ℝ)^2 := he h hh
  unfold B at hg
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity : (0:ℝ) < base 8^4)] at hg
  have hd := depth_log (k := k) hk
  have hk' : 0 < k := by unfold k; omega
  have hl : 0 < log (depth k) :=
    by linarith only [hd,show (0:ℝ) < k by positivity]
  have ht := pow_le_pow_left₀ (by positivity) hd 4
  change A * (k:ℝ)^2 * (16*(h:ℝ)^4 * error (large k) (depth k) (4*n)) ≤ n
  rw [error,← mul_div_assoc,← mul_div_assoc,div_le_iff₀ (by positivity)]
  push_cast
  have h₁ := mul_le_mul_of_nonneg_right hg (show 0 ≤ (k:ℝ)^2 * n by positivity)
  have h₂ := mul_le_mul_of_nonneg_right ht (show 0 ≤ (base 8)^4 * n by positivity)
  linarith only [h₁,h₂]

theorem budget_small {A : ℝ} (ha : 0 < A) :
    ∀ᶠ n : ℕ in atTop, ∀ h : ℕ, h^3 ≤ order n →
      A * (order n:ℝ)^2 * (8 + budget (large (order n)) (depth (order n)) (4*n) h) ≤ n := by
  filter_upwards [Triple.plain_small (by positivity : 0 < 4*A),
    sieve_error (by positivity : 0 < 2*A),order_tends.eventually (eventually_ge_atTop 1600)]
    with n hp he hk
  intro h hh
  have hd := Triple.deep_enough hk
  unfold large at hd
  have h₀ := (Nat.le_self_pow (by decide : 3 ≠ 0) h).trans hh
  have ht : (h:ℝ) ≤ depth (order n) := by exact_mod_cast (show h ≤ depth (order n) by omega)
  have hv : 8+2*((depth (order n):ℝ)+h+1) ≤ 2*(24+2*(depth (order n):ℝ)+(0:ℝ)) :=
    by linarith
  have hx := hp 0 (by simp)
  rw [Nat.cast_zero] at hx
  unfold budget
  linarith only [hx,he h hh,mul_le_mul_of_nonneg_left hv
    (show 0 ≤ A*(order n:ℝ)^2 by positivity)]

theorem sandwich {A : ℝ} (ha : 0 < A) :
    ∀ᶠ n : ℕ in atTop, ∀ d e h : ℕ, d ≤ h → e ≤ h → h^3 ≤ order n →
      A*(order n:ℝ)^2 * (8 + count n - 2*(count (n-d)+count (n+e))) ≤ n := by
  filter_upwards [budget_small ha,order_tends.eventually (eventually_ge_atTop 1600)]
    with n hb hk
  intro d e h hd he hh
  obtain ⟨s,hs⟩ := canonical hk ((Nat.le_self_pow (by decide : 3 ≠ 0) h).trans hh)
  have ht := bridge s (by omega : 2*h+2 ≤ n) (by omega) hd he
  exact le_trans (mul_le_mul_of_nonneg_left (by linarith only [ht])
    (by positivity : 0 ≤ A*(order n:ℝ)^2)) (hb h hh)

theorem between_exceptions {A : ℝ} (ha : 0 < A) :
    ∀ᶠ n : ℕ in atTop, a n ≤ 1 → ∀ h : ℕ, h^3 ≤ order n → a (n-h) ≤ 1 →
      ∀ i ≤ h, A*(order n:ℝ)^2 * count (n-i) ≤ n := by
  filter_upwards [budget_small ha,order_tends.eventually (eventually_ge_atTop 1600)]
    with n hb hk
  intro ha h hh hc i hi
  obtain ⟨s,hs⟩ := canonical hk ((Nat.le_self_pow (by decide : 3 ≠ 0) h).trans hh)
  have ht := bridge (d := h-i) (e := i) s (by omega : 2*h+2 ≤ n-i) (by omega) (by omega) hi
  rw [Nat.sub_add_cancel (by omega),show n-i-(h-i)=n-h by omega] at ht
  have h₁ : count n ≤ 2 := by unfold count;exact_mod_cast ordered_small ha
  have h₂ : count (n-h) ≤ 2 := by unfold count;exact_mod_cast ordered_small hc
  exact le_trans (mul_le_mul_of_nonneg_left (by linarith only [ht,h₁,h₂])
    (by positivity : 0 ≤ A*(order n:ℝ)^2)) (hb h hh)
end A239428.Four
#print axioms A239428.Four.between_exceptions
