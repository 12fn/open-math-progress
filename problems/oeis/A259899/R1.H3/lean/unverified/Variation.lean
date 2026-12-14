import salvage
open Filter OMA.S_oeis_a259899
namespace HeightSwitch.Variation
noncomputable section

lemma continuous_shift {u : ℝ} (hu : 2 ≤ u) (hu' : u ≤ 3) :
    ContinuousAt shiftQ u := by
  have hc (k : ℕ) : ContinuousAt (G k) u :=
    (G_deriv k (by linarith : 0 < u)).continuousAt
  have hf : ContinuousAt bias u := by
    unfold bias
    fun_prop (disch := aesop)
  have hg : ContinuousAt curvature u := by
    unfold curvature
    fun_prop (disch := aesop)
  exact ContinuousAt.add (by fun_prop : ContinuousAt (fun s : ℝ => 5*s/2) u)
    (hf.div hg (curvature_neg hu hu').ne)

lemma hit {u y : ℝ} {h n : ℕ} (hy : 0 < y) (hy' : y < 1)
    (he : (((h:ℝ)+2)^2-shiftQ u)/u = n+y/((h:ℝ)+2)^2) : grid u h = y := by
  have hp : 0 < y/((h:ℝ)+2)^2 := by positivity
  have hq : y/((h:ℝ)+2)^2 < 1 := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) h]
  have hb : boundary u (shiftQ u) h = n+1 := by
    rw [boundary,he,Nat.ceil_eq_iff (by omega)]
    simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
    constructor <;> linarith
  rw [grid,remainder,hb,he,Nat.cast_add,Nat.cast_one]
  field_simp
  ring
end
end HeightSwitch.Variation
