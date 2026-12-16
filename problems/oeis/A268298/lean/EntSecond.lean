import EntBase
open Finset OMA.S_oeis_a268298
namespace A268298


noncomputable def entCurve (g h x y : ℝ) :=
  g*(h*x)*((h+g)*(y-x))/(y*(h*x-g*y)*(h*y-g*x))

lemma entSlope_deriv {g h x y : ℝ} (hg : 0 < g) (hx : 0 < x) (hxy : x ≤ y)
    (hgy : g*y < h*x) : HasDerivAt (entSlope g h x) (entCurve g h x y) y := by
  have hy := hx.trans_le hxy
  have hh : 0 < h := pos_of_mul_pos_left ((mul_pos hg hy).trans hgy) hx.le
  have h1 := sub_pos.mpr ((mul_le_mul_of_nonneg_left hxy hg.le).trans_lt
    (hgy.trans_le (mul_le_mul_of_nonneg_left hxy hh.le)))
  have h2 := sub_pos.mpr hgy
  have dh := (hasDerivAt_id' y).const_mul h
  have dg := (hasDerivAt_id' y).const_mul g
  have d1 := ((dh.log (mul_pos hh hy).ne').sub ((dh.sub_const (g*x)).log h1.ne')).const_mul h
  have d2 := (((dg.const_sub (h*x)).log h2.ne').sub (dg.log (mul_pos hg hy).ne')).const_mul g
  convert! d1.sub d2 using 1
  unfold entCurve
  field_simp
  ring

lemma entCurve_bound {g h x y Y : ℝ} (hg : 0 < g) (hx : 0 < x) (hxy : x ≤ y)
    (hgy : g*y < h*x) (hyY : y ≤ Y) :
    g*(y-x)/Y^2 ≤ entCurve g h x y := by
  have hy := hx.trans_le hxy
  have hY := hy.trans_le hyY
  have hh : 0 < h := pos_of_mul_pos_left ((mul_pos hg hy).trans hgy) hx.le
  have h1 := sub_pos.mpr ((mul_le_mul_of_nonneg_left hxy hg.le).trans_lt
    (hgy.trans_le (mul_le_mul_of_nonneg_left hxy hh.le)))
  have h2 := sub_pos.mpr hgy
  have h3 := sub_nonneg.mpr hxy
  have h4 : y*(h*x-g*y)*(h*y-g*x) ≤ Y*(h*x)*(h*Y) := by
    gcongr <;> nlinarith
  unfold entCurve
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ g*(y-x)*(Y*(h*x)*(h*Y)) := by gcongr
    _ = g*(h*x)*(h*(y-x))*Y^2 := by ring
    _ ≤ _ := by gcongr;linarith

