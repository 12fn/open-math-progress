import EntFall
open Finset OMA.S_oeis_a268298
namespace A268298


lemma ent_span {g a b x y L : ℝ} (hg : 0 < g) (hx : 0 < x) (hxy : x < y)
    (hgy : g*y < a*x) (hs : b ≤ 36*g*(y-x)) (hab : a ≤ b)
    (ha : entDiff g a x y ≤ L) (hb : -L ≤ entDiff g b x y) : b ≤ a+72*L := by
  let f := fun z => entDiff g z x y + z*(1/36:ℝ)
  have hd (z : ℝ) (hz : z ∈ Set.Icc a b) : ∃ d, HasDerivAt f d z ∧ d ≤ 0 := by
    obtain ⟨d,h,h'⟩ := ent_fall hg hx hxy
      (hgy.trans_le (mul_le_mul_of_nonneg_right hz.1 hx.le)) (hz.2.trans hs)
    exact ⟨_,h.add ((hasDerivAt_id' z).mul_const _),by linarith⟩
  have hm : AntitoneOn f (Set.Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · intro z hz;obtain ⟨d,h,_⟩ := hd z hz;exact h.continuousAt.continuousWithinAt
    · intro z hz;obtain ⟨d,h,_⟩ := hd z (interior_subset hz)
      exact h.differentiableAt.differentiableWithinAt
    intro z hz
    obtain ⟨d,h,h'⟩ := hd z (interior_subset hz)
    rwa [h.deriv]
  have h := hm (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab
  unfold f at h
  linarith

