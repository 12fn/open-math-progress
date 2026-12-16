import Bridge
namespace A262954.Wide
open Finset Sift Bilinear LowFreq MainWeight DivSum
open SplitSieve (point)
open scoped Classical
open Majority
open Wave (e e_add e_norm)
open Spectrum (bits)
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z : ℕ} {u v t z ε : ℝ}
def incline (m : ℕ) (x : ℝ) := steep m (min x (1/2))
def roll (m : ℕ) (x : ℝ) := ∫ y in (0:ℝ)..x, incline m y
def slack (m : ℕ) (x : ℝ) := roll m x - vote m x

structure Rising (f g : ℝ → ℝ) (P : ℝ) : Prop where
  diff : ∀ x, HasDerivAt f (g x) x
  bounds : ∀ x : ℝ, 0≤x → x≤1 → 0≤g x ∧ g x≤P
  mono : ∀ x y : ℝ, 0≤x → x≤y → y≤1 → g x ≤ g y

theorem rising_roll (m : ℕ) : Rising (roll m) (incline m) (peak m) := by
  constructor
  · intro x
    have hc : Continuous (incline m) := by unfold incline steep;fun_prop
    exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  · intro x hx hl
    have ha : 0 ≤ min x (1/2) := le_min hx (by norm_num)
    have hb : min x (1/2) ≤ 1 := (min_le_left ..).trans hl
    exact ⟨steep_nonneg ha hb m,steep_peak ha hb m⟩
  · intro x y hx hy hu
    have h₁ := min_le_min_right (1/2:ℝ) hy
    have h₂ : min y (1/2) ≤ 1/2 := min_le_right ..
    unfold incline
    apply steep_le (le_min hx (by norm_num)) (by linarith)
    nlinarith only [h₁,h₂]

theorem rising_slack (m : ℕ) :
    Rising (slack m) (fun x => incline m x - steep m x) (peak m) := by
  constructor
  · intro x
    exact ((rising_roll m).diff x).sub (derivVote m x)
  · intro x hx hl
    have ha := (rising_roll m).bounds x hx hl
    refine ⟨?_,sub_le_self _ (steep_nonneg hx hl m) |>.trans ha.2⟩
    dsimp only [incline]
    rcases le_total x (1/2) with h|h
    · rw [min_eq_left h,sub_self]
    rw [min_eq_right h]
    exact sub_nonneg.mpr (steep_peak hx hl m)
  · intro x y hx hy hu
    rcases le_total x (1/2) with h|h
    · rw [incline,min_eq_left h,sub_self,incline]
      rcases le_total y (1/2) with hh|hh
      · rw [min_eq_left hh,sub_self]
      rw [min_eq_right hh]
      exact sub_nonneg.mpr (steep_peak (hx.trans hy) hu m)
    rw [incline,incline,min_eq_right h,min_eq_right (h.trans hy)]
    exact sub_le_sub_left (steep_le (hx.trans hy) hu (by nlinarith) m) _

end
end A262954.Wide
