import Variation
open Filter OMA.S_oeis_a259899
namespace HeightSwitch.Variation
noncomputable section

theorem interval {a b y : ℝ} (ha : 2 ≤ a) (hab : a < b) (hb : b ≤ 3)
    (hy : 0 < y) (hy' : y < 1) :
    ∀ᶠ h : ℕ in atTop, ∃ u ∈ Set.Icc a b, grid u h = y := by
  let R := (b*shiftQ a - a*shiftQ b + 2*a*b)/(b-a)
  obtain ⟨N,hN⟩ := exists_nat_gt (max R (shiftQ b))
  filter_upwards [eventually_ge_atTop N] with h hh
  let X := ((h:ℝ)+2)^2
  have hx : (N:ℝ) < X := by
    have hh' : (N:ℝ) ≤ h := by exact_mod_cast hh
    unfold X
    nlinarith [Nat.cast_nonneg (α := ℝ) h]
  have hf := (max_lt_iff.mp (hN.trans hx)).1
  have hg := (max_lt_iff.mp (hN.trans hx)).2
  unfold R at hf
  rw [div_lt_iff₀ (sub_pos.mpr hab)] at hf
  let f := fun u : ℝ => (X-shiftQ u)/u
  have ha' : 0 < a := by linarith
  have hb' := ha'.trans hab
  have hgap : f b + 2 < f a := by
    dsimp only [f]
    field_simp
    linarith
  let n := ⌈f b⌉₊
  have hn : (n:ℝ) < f b + 1 := Nat.ceil_lt_add_one (div_nonneg (sub_nonneg.mpr hg.le) hb'.le)
  have ht : 0 < y/X := by unfold X; positivity
  have ht' : y/X < 1 := by
    unfold X
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) h]
  have hv : n+y/X ∈ Set.Icc (f b) (f a) :=
    ⟨by linarith only [ht,show f b ≤ (n:ℝ) from Nat.le_ceil _],by linarith only [hn,ht',hgap]⟩
  have hc : ContinuousOn f (Set.Icc a b) := by
    intro u hu
    have h₁ := ha.trans hu.1
    have h₂ := hu.2.trans hb
    exact ((continuousAt_const.sub (continuous_shift h₁ h₂)).div continuousAt_id
      (by change u ≠ 0; linarith)).continuousWithinAt
  obtain ⟨u,hu,he⟩ := intermediate_value_Icc' hab.le hc hv
  exact ⟨u,hu,hit hy hy' he⟩

theorem nearby {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ h : ℕ in atTop, ∃ u : ℝ, K^2 < u ∧ u < K^2+ε ∧ grid u h < Threshold.cutoff (-2) := by
  let r := min (ε/3) (1/10)
  have h₁ : 0 < r := by unfold r; positivity
  have h₂ : r ≤ ε/3 := min_le_left _ _
  have h₃ : r ≤ 1/10 := min_le_right _ _
  obtain ⟨hs,hs'⟩ := sharp_scale hk hm
  filter_upwards [interval (a := K^2+r) (b := K^2+2*r) (by linarith) (by linarith)
    (by linarith) (by norm_num : (0:ℝ) < 1/20) (by norm_num)] with h hh
  obtain ⟨u,⟨hu,hu'⟩,ht⟩ := hh
  refine ⟨u,by linarith,by linarith,?_⟩
  rw [ht]
  norm_num [Threshold.cutoff,Threshold.digits]

end
end HeightSwitch.Variation
