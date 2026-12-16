import TuneBell
open Finset OMA.S_oeis_a268298
namespace A268298


lemma tune_curve {g h x z : ℝ} (hg : 0<g) (hh : 2*g ≤ h) (hx : 0<x)
    (hz : x ≤ z) (hu : 2*z ≤ 3*x) :
    entCurve g h x z ≤ 16*g*(z-x)/x^2 := by
  have hh' : 0<h := by linarith
  have hz' := hx.trans_le hz
  have hp := sub_nonneg.mpr hz
  have h1 : h*x/4 ≤ h*x-g*z := by nlinarith
  have h2 : h*x/2 ≤ h*z-g*x := by nlinarith
  have h3 : x*(h*x/4)*(h*x/2) ≤ z*(h*x-g*z)*(h*z-g*x) := by
    exact mul_le_mul (mul_le_mul hz h1 (by positivity) hz'.le) h2 (by positivity)
      (mul_nonneg hz'.le ((by positivity : 0 ≤ h*x/4).trans h1))
  unfold entCurve
  rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) h3) (by positivity)]
  calc
    _ ≤ g*(h*x)*((2*h)*(z-x))*x^2 := by gcongr;linarith
    _ = 16*g*(z-x)*(x*(h*x/4)*(h*x/2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)

lemma tune_points {g h x y : ℝ} (hg : 0<g) (hx : 0<x) (hxy : x<y) (hgy : g*y<h*x) :
    ∃ u z, x<z ∧ z<u ∧ u<y ∧ entSlope g h x u =
      entDiff g h x y / (y-x) ∧ entSlope g h x u - entSlope g h x x =
      entCurve g h x z * (u-x) := by
  have hh (z : ℝ) (hz : z ∈ Set.Icc x y) := entDiff_deriv hg hx hz.1
    ((mul_le_mul_of_nonneg_left hz.2 hg.le).trans_lt hgy)
  obtain ⟨u,hu,h1⟩ := exists_hasDerivAt_eq_slope _ _ hxy
    (fun z hz => (hh z hz).continuousAt.continuousWithinAt)
    (fun z hz => hh z (Set.Ioo_subset_Icc_self hz))
  have h' (z : ℝ) (hz : z ∈ Set.Icc x u) := entSlope_deriv hg hx hz.1
    ((mul_le_mul_of_nonneg_left (hz.2.trans hu.2.le) hg.le).trans_lt hgy)
  obtain ⟨z,hz,h2⟩ := exists_hasDerivAt_eq_slope _ _ hu.1
    (fun z hz => (h' z hz).continuousAt.continuousWithinAt)
    (fun z hz => h' z (Set.Ioo_subset_Icc_self hz))
  rw [show entDiff g h x x = 0 by unfold entDiff;ring,sub_zero] at h1
  rw [eq_div_iff (sub_pos.mpr hu.1).ne'] at h2
  exact ⟨u,z,hz.1,hz.2,hu.2,h1,h2.symm⟩

