import DyThAll
open Finset OMA.S_oeis_a268298
namespace A268298

lemma bin_entropy_scale {a b t : ℝ} (ha : 0<a) (hb : a<b) (ht : 0<t) :
    binEntropy (t*a) (t*b) = t*binEntropy a b := by
  unfold binEntropy
  rw [← mul_sub,Real.log_mul ht.ne' ha.ne',Real.log_mul ht.ne' (ha.trans hb).ne',
    Real.log_mul ht.ne' (sub_pos.mpr hb).ne']
  ring

lemma ent_diff_scale {g h x y t : ℝ} (hg : 0<g) (hx : 0<x) (hxy : x<y)
    (hl : g*y<h*x) (ht : 0<t) :
    entDiff g h (t*x) (t*y) = t*entDiff g h x y := by
  have hy := hx.trans hxy
  have hh := pos_of_mul_pos_left ((mul_pos hg hy).trans hl) hx.le
  have hl' := (mul_lt_mul_of_pos_left hxy hg).trans (hl.trans (mul_lt_mul_of_pos_left hxy hh))
  unfold entDiff
  rw [mul_left_comm g t,mul_left_comm h t,mul_left_comm g t,mul_left_comm h t,
    bin_entropy_scale (mul_pos hg hx) hl' ht, bin_entropy_scale (mul_pos hg hy) hl ht,mul_sub]

lemma local_ent_y {g h x u y L B : ℝ} (hg : 0<g) (hx : 0<x) (hu : x<u) (huy : u≤y)
    (hy : g*y<h*x) (hy' : y ≤ 18*u)
    (h1 : |entDiff g h x u| ≤ L) (h2 : |entDiff g h x y| ≤ L)
    (hu' : u^2 ≤ B*(u-x)^2) :
    g*(y-u) ≤ 3888*L*B := by
  have hl := (abs_nonneg _).trans h1
  have hw := ent_width hg hx hu huy hy (abs_le.mp h1).1 (abs_le.mp h2).2 hl
  have hu0 := hx.trans hu
  have hu1 := hu0.trans_le huy
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos (sub_pos.mpr hu))).mp
  calc
    _ = g*(u-x)^2*(y-u) := by ring
    _ ≤ 12*L*y^2 := hw
    _ ≤ 12*L*(18*u)^2 := by gcongr
    _ = 3888*L*u^2 := by ring
    _ ≤ 3888*L*(B*(u-x)^2) := by gcongr
    _ = _ := by ring
