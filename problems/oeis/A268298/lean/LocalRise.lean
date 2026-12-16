import LocalEnt
open Finset OMA.S_oeis_a268298
namespace A268298

lemma local_ent_x {g h x v y L B : ℝ} (hg : 0<g) (hx : 0<x) (hu : v<y) (hxv : x≤v)
    (hy : g*y<h*x) (hy' : y ≤ 2*x)
    (h1 : |entDiff g h x y| ≤ L) (h2 : |entDiff g h v y| ≤ L)
    (hu' : y^2 ≤ B*(y-v)^2) :
    g*(v-x) ≤ 3888*L*B := by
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
    (local_ent_y hg hx ht1 ht2 hy (by linarith) ht3 h1 ht4)

structure LocalWing (g h L B x y : ℝ) : Prop where
  pos : 0<x
  lt : x<y
  near : y ≤ 2*x
  room : g*y < h*x
  err : |entDiff g h x y| ≤ L
  gap : g*(y-x) ≤ B ∨ y^2 ≤ B*(y-x)^2

def localBox (g h L B x y : ℝ) := LocalWing g h L B x y ∨ LocalWing g h L B y x
