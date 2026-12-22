import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Arithmetic of the independent-locus coupling in scaling.md. -/
namespace Scaling

theorem drift {h t hn tn c a m l : ℝ}
    (ht : tn ≤ t-c*a) (hh : hn ≤ h/2 + c*m^2*(l-1)*a/2) (hl : 1 ≤ l) :
    2*hn + m^2*(l-1)*tn ≤ (2*h + m^2*(l-1)*t) - h := by
  have p := mul_le_mul_of_nonneg_left ht (mul_nonneg (sq_nonneg m) (sub_nonneg.mpr hl))
  linarith only [p, hh]

theorem cumulative (p h v : ℕ → ℝ) {s : ℝ} (hs : 0 ≤ s)
    (hv : ∀ t, 0 ≤ v t) (hd : ∀ t, v (t+1) ≤ v t - h t)
    (hf : ∀ t, p t ≤ s * h t) (n : ℕ) :
    ∑ t ∈ Finset.range n, p t ≤ s * v 0 := by
  have aux : ∑ t ∈ Finset.range n, p t ≤ s * (v 0 - v n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      linarith only [ih, hf n, mul_le_mul_of_nonneg_left (hd n) hs]
  linarith only [aux, mul_nonneg hs (hv n)]

theorem initial (L m c : ℝ) :
    4*(m*(m-1)/2)*c*(2*(L*(L-1)/2*m) + m^2*(L-1)*(L*(m-1))) =
    8*c*(m*(m-1)/2)*(L*(L-1)/2)*(m+m^2*(m-1)) := by ring

theorem discount {D a z : ℝ} (hd : 0 < D) (ha : 0 ≤ a) (had : a ≤ D)
    (hz : 1 - a/(2*D) ≤ z) :
    D * (z⁻¹ - 1) ≤ a := by
  have h := (le_div_iff₀ (by positivity : 0 < 2*D)).mp
      (show 1-z ≤ a/(2*D) by linarith)
  have ht : 1/2 ≤ z := by
    by_contra! he
    nlinarith
  have hp : 0 < z := by linarith
  rw [mul_sub, mul_one, ← div_eq_mul_inv, sub_le_iff_le_add, div_le_iff₀ hp]
  nlinarith [mul_le_mul_of_nonneg_left ht ha]

theorem ratio {u m p e w : ℝ} (hw : 0 < w)
    (hp : w ≤ p) (he : e ≤ w/2) (hu : |u-p| ≤ e) (hm : |m-p| ≤ e) :
    |m/u-1| ≤ 4*e/w := by
  obtain ⟨hu1,hu2⟩ := abs_le.mp hu
  obtain ⟨hm1,hm2⟩ := abs_le.mp hm
  have up : 0 < u := by linarith
  have ep : 0 ≤ e := by linarith
  have wp : w/2 ≤ u := by linarith
  have d : |m-p-(u-p)| ≤ 2*e := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [show m/u-1=(m-p-(u-p))/u by field_simp; ring, abs_div, abs_of_pos up]
  rw [div_le_div_iff₀ up hw]
  linarith only [mul_le_mul_of_nonneg_right d hw.le, mul_le_mul_of_nonneg_left wp ep]

#print axioms drift
#print axioms cumulative
#print axioms initial
#print axioms discount
#print axioms ratio
end Scaling
