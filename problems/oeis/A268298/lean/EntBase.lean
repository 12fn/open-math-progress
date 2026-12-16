import MagNeed
open Finset OMA.S_oeis_a268298
namespace A268298


noncomputable def binEntropy (a b : ℝ) :=
  b*Real.log b - a*Real.log a - (b-a)*Real.log (b-a)

noncomputable def entDiff (g h x y : ℝ) :=
  binEntropy (g*x) (h*y) - binEntropy (g*y) (h*x)

lemma logWeightDeriv {f : ℝ → ℝ} {d z : ℝ} (hd : HasDerivAt f d z) (h : 0 < f z) :
    HasDerivAt (fun y => f y * Real.log (f y)) (d*(Real.log (f z)+1)) z := by
  convert! hd.mul (hd.log h.ne') using 1
  field_simp

lemma binEntropy_deriv {a b : ℝ → ℝ} {u v z : ℝ} (ha : HasDerivAt a u z) (hb : HasDerivAt b v z)
    (h1 : 0 < a z) (h2 : a z < b z) :
    HasDerivAt (fun y => binEntropy (a y) (b y))
      (v*(Real.log (b z) - Real.log (b z-a z)) + u*(Real.log (b z-a z)-Real.log (a z))) z := by
  convert! ((logWeightDeriv hb (h1.trans h2)).sub (logWeightDeriv ha h1)).sub
    (logWeightDeriv (hb.sub ha) (sub_pos.mpr h2)) using 1
  simp only [Pi.sub_apply];ring

noncomputable def entSlope (g h x y : ℝ) :=
  h*(Real.log (h*y) - Real.log (h*y-g*x)) - g*(Real.log (h*x-g*y)-Real.log (g*y))

lemma entDiff_deriv {g h x y : ℝ} (hg : 0 < g) (hx : 0 < x) (hxy : x ≤ y)
    (hgy : g*y < h*x) : HasDerivAt (entDiff g h x) (entSlope g h x y) y := by
  have hy := hx.trans_le hxy
  have hh : 0 < h := pos_of_mul_pos_left ((mul_pos hg hy).trans hgy) hx.le
  have h' := (mul_le_mul_of_nonneg_left hxy hg.le).trans_lt
    (hgy.trans_le (mul_le_mul_of_nonneg_left hxy hh.le))
  have h1 := binEntropy_deriv (hasDerivAt_const y (g*x)) ((hasDerivAt_id' y).const_mul h) (mul_pos hg hx) h'
  have h2 := binEntropy_deriv ((hasDerivAt_id' y).const_mul g) (hasDerivAt_const y (h*x)) (mul_pos hg hy) hgy
  simpa only [zero_mul,zero_add,add_zero,mul_one] using! h1.sub h2

