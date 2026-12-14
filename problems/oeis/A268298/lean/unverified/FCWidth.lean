import FCGap
open Finset OMA.S_oeis_a268298
namespace A268298

lemma fc_ent_y {g h x u y L B R : ℝ} (hg : 0<g) (hx : 0<x) (hu : x<u) (huy : u≤y)
    (hy : g*y<h*x) (hy' : y ≤ R*u)
    (h1 : |entDiff g h x u| ≤ L) (h2 : |entDiff g h x y| ≤ L)
    (hu' : u^2 ≤ B*(u-x)^2) :
    g*(y-u) ≤ 12*R^2*L*B := by
  have hl := (abs_nonneg _).trans h1
  have hw := ent_width hg hx hu huy hy (abs_le.mp h1).1 (abs_le.mp h2).2 hl
  have hR : 0<R := pos_of_mul_pos_left ((hx.trans hu).trans_le (huy.trans hy')) (hx.trans hu).le
  have hu0 := hx.trans hu
  have hu1 := hu0.trans_le huy
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos (sub_pos.mpr hu))).mp
  calc
    _ = g*(u-x)^2*(y-u) := by ring
    _ ≤ 12*L*y^2 := hw
    _ ≤ 12*L*(R*u)^2 := by gcongr
    _ = 12*R^2*L*u^2 := by ring
    _ ≤ 12*R^2*L*(B*(u-x)^2) := by gcongr
    _ = _ := by ring
lemma fc_ent_x {g h x v y L B R : ℝ} (hg : 0<g) (hx : 0<x) (hu : v<y) (hxv : x≤v)
    (hy : g*y<h*x) (hy' : y ≤ R*x)
    (h1 : |entDiff g h x y| ≤ L) (h2 : |entDiff g h v y| ≤ L)
    (hu' : y^2 ≤ B*(y-v)^2) :
    g*(v-x) ≤ 12*R^2*L*B := by
  have hR : 0<R := pos_of_mul_pos_left (((hx.trans_le hxv).trans hu).trans_le hy') hx.le
  have hv := hx.trans_le hxv
  have hy0 := hv.trans hu
  have hh := pos_of_mul_pos_left ((mul_pos hg hy0).trans hy) hx.le
  let t := x/v
  have ht : 0<t := by unfold t;positivity
  have ht' : t ≤ 1 := (div_le_one hv).mpr hxv
  have ht0 : t*v=x := div_mul_cancel₀ x hv.ne'
  have ht1 : x<t*y := ht0 ▸ mul_lt_mul_of_pos_left hu ht
  have ht2 := mul_le_of_le_one_left hy0.le ht'
  have ht3 : |entDiff g h x (t*y)| ≤ L := by
    have hz := ent_diff_scale hg hv hu (hy.trans_le (by gcongr)) ht
    rw [ht0] at hz
    rw [hz,abs_mul,abs_of_pos ht]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht').trans h2
  have ht4 : (t*y)^2 ≤ B*(t*y-x)^2 := by
    rw [← ht0,← mul_sub,mul_pow,mul_pow,mul_left_comm B]
    gcongr
  have ht5 : v-x ≤ y-t*y := by nlinarith [mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr hu.le)]
  exact (mul_le_mul_of_nonneg_left ht5 hg.le).trans
    (fc_ent_y hg hx ht1 ht2 hy (hy'.trans (by gcongr)) ht3 h1 ht4)


noncomputable def fcCost (R : ℝ) := 12*(R+18)^2*(R^2+1)^2 + R^4 + 72

lemma fc_cost_base {R : ℝ} (hr : 2≤R) : 72 ≤ fcCost R := by
  unfold fcCost
  have : 0 < R := by linarith
  exact le_add_of_nonneg_left (by positivity)

lemma fc_far_sq {x y R : ℝ} (hr : 2 ≤ R) (hx : 0<x) (hy : x≤R^2*(y-x)) :
    y^2 ≤ (R^2+1)^2*(y-x)^2 := by
  rw [← mul_pow]
  have h : 0 ≤ y-x := nonneg_of_mul_nonneg_right (hx.le.trans hy) (sq_pos_of_pos (by linarith : 0<R))
  exact pow_le_pow_left₀ (by linarith) (by linarith) _
