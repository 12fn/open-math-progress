import EntConvex
open Finset OMA.S_oeis_a268298
namespace A268298


lemma ent_width {g h x u Y L : ℝ} (hg : 0 < g) (hx : 0 < x)
    (hu : x < u) (huY : u ≤ Y) (hY : g*Y < h*x)
    (h1 : -L ≤ entDiff g h x u) (h2 : entDiff g h x Y ≤ L) (hL : 0 ≤ L) :
    g*(u-x)^2*(Y-u) ≤ 12*L*Y^2 := by
  have hxy := hu.trans_le huY
  have hy := hx.trans hxy
  have ha := sub_pos.mpr hu
  have hb := sub_pos.mpr hxy
  have hc := sub_nonneg.mpr huY
  have hs := (ent_convex hg hx hY).secant_mono (Set.left_mem_Icc.mpr hxy.le)
    (show u ∈ Set.Icc x Y from ⟨hu.le,huY⟩) (Set.right_mem_Icc.mpr hxy.le)
    hu.ne' hxy.ne' huY
  rw [show entDiff g h x x=0 by unfold entDiff;ring,sub_self x,zero_pow (by decide : 3 ≠ 0),
    mul_zero,zero_div,sub_zero,sub_zero,sub_zero,div_le_div_iff₀ ha hb] at hs
  have ht : (-L-g*(u-x)^3/(6*Y^2))*(Y-x) ≤ (L-g*(Y-x)^3/(6*Y^2))*(u-x) :=
    (mul_le_mul_of_nonneg_right (sub_le_sub h1 (le_refl _)) hb.le).trans
      (hs.trans (mul_le_mul_of_nonneg_right (sub_le_sub h2 (le_refl _)) ha.le))
  field_simp at ht
  apply (mul_le_mul_iff_left₀ hb).mp
  have he : 0 ≤ g*(u-x)*(Y-u)*(Y-x)^2 := by positivity
  have he' : 0 ≤ 6*L*Y^2*(Y-u) := by positivity
  linear_combination ht + he + he'

