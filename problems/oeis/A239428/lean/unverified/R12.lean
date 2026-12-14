import R11
namespace A239428.Triple
open OMA.S_oeis_a239428 A239428.Sift
open Filter Finset
open Real (log)

theorem between_exceptions {A : ℝ} (ha : 0 < A) :
    ∀ᶠ n : ℕ in atTop, a n ≤ 1 → ∀ h : ℕ, h^4 ≤ order n → a (n-h) ≤ 1 →
      ∀ i ≤ h, A*(order n:ℝ)^2 * count (n-i) ≤ n := by
  filter_upwards [order_tends.eventually (eventually_ge_atTop 1600),
    remainder_small (by positivity : 0 < 2*A)] with n hk hr
  intro hc h hh hc' i hi
  obtain ⟨s,h₁,h₂⟩ := canonical hk hh
  have ht := adjacent (d := i) (e := h-i) s h₁ h₂ hi (by omega)
  rw [Nat.add_sub_of_le hi] at ht
  have ca : count n ≤ 2 := by unfold count;exact_mod_cast ordered_small hc
  have cb : count (n-h) ≤ 2 := by unfold count;exact_mod_cast ordered_small hc'
  have cg : 0 ≤ count (n-(h-i)) := Nat.cast_nonneg _
  have hv : count (n-i) ≤ 2*(22+remainder n h) := by
    unfold remainder
    linarith
  linarith only [hr h hh,mul_le_mul_of_nonneg_left hv
    (show 0 ≤ A*(order n:ℝ)^2 by positivity)]

theorem obstruction_short {A : ℝ} (ha : 0 < A) :
    ∀ᶠ n : ℕ in atTop, a n ≤ 1 → ∀ h : ℕ, 1 ≤ h → h^4 ≤ order n →
      A * (order n:ℝ)^2 * (4*window n h-window n (2*h)) ≤ (n:ℝ)*h := by
  filter_upwards [order_tends.eventually (eventually_ge_atTop 1600),
    remainder_small (by positivity : 0 < 4*A)] with n hk hr
  intro hc h hl hh
  obtain ⟨s,h₁,h₂⟩ := canonical hk hh
  have ht := missing_window s h₁ h₂ hc
  have ht' : (1:ℝ) ≤ h := by exact_mod_cast hl
  have hv : 4*window n h-window n (2*h) ≤ 4*(22+remainder n h)*h := by
    unfold remainder
    linarith only [ht,ht']
  linarith only [mul_le_mul_of_nonneg_right (hr h hh) (Nat.cast_nonneg (α := ℝ) h),
    mul_le_mul_of_nonneg_left hv (show 0 ≤ A*(order n:ℝ)^2 by positivity)]

theorem eventual_of_windows {A : ℝ} (ha : 0 < A)
    (hw : ∀ᶠ n : ℕ in atTop, ∃ h : ℕ, 1 ≤ h ∧ h^4 ≤ order n ∧
      (n:ℝ)*h ≤ A * (order n:ℝ)^2 * window n h ∧ window n (2*h) ≤ 3*window n h) :
    ∀ᶠ n : ℕ in atTop, 1 < a n := by
  filter_upwards [hw,obstruction_short (by positivity : 0 < 2*A),
    eventually_gt_atTop 0] with n hw ho hn
  obtain ⟨h,hl,hu,h₁,h₂⟩ := hw
  by_contra! hc
  have hp : 0 < (n:ℝ)*h := by positivity
  linarith only [hp,h₁,ho hc h hl hu,
    mul_le_mul_of_nonneg_left h₂ (show 0 ≤ A*(order n:ℝ)^2 by positivity)]
end A239428.Triple
#print axioms A239428.Triple.between_exceptions
#print axioms A239428.Triple.eventual_of_windows
