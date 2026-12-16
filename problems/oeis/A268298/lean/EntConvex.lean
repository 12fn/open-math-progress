import EntSecond
open Finset OMA.S_oeis_a268298
namespace A268298


lemma convex_of_slopes {D : Set ℝ} (hc : Convex ℝ D) (f f' f'' : ℝ → ℝ)
    (h1 : ∀ z ∈ D, HasDerivAt f (f' z) z)
    (h2 : ∀ z ∈ D, HasDerivAt f' (f'' z) z) (h3 : ∀ z ∈ D, 0 ≤ f'' z) :
    ConvexOn ℝ D f := by
  have hm : MonotoneOn f' D := monotoneOn_of_deriv_nonneg hc
    (fun z hz => (h2 z hz).continuousAt.continuousWithinAt)
    (fun z hz => (h2 z (interior_subset hz)).differentiableAt.differentiableWithinAt)
    (fun z hz => by rw [(h2 z (interior_subset hz)).deriv];exact h3 z (interior_subset hz))
  apply MonotoneOn.convexOn_of_deriv hc
    (fun z hz => (h1 z hz).continuousAt.continuousWithinAt)
    (fun z hz => (h1 z (interior_subset hz)).differentiableAt.differentiableWithinAt)
  intro a ha b hb hab
  rw [(h1 a (interior_subset ha)).deriv,(h1 b (interior_subset hb)).deriv]
  exact hm (interior_subset ha) (interior_subset hb) hab

lemma ent_convex {g h x Y : ℝ} (hg : 0 < g) (hx : 0 < x) (hY : g*Y < h*x) :
    ConvexOn ℝ (Set.Icc x Y) (fun z => entDiff g h x z - g*(z-x)^3/(6*Y^2)) := by
  have hgy (z : ℝ) (hz : z ∈ Set.Icc x Y) := (mul_le_mul_of_nonneg_left hz.2 hg.le).trans_lt hY
  apply convex_of_slopes (convex_Icc _ _) _
    (fun z => entSlope g h x z - g*(z-x)^2/(2*Y^2))
    (fun z => entCurve g h x z - g*(z-x)/Y^2)
  · intro z hz
    have dh := (((((hasDerivAt_id' z).sub_const x).pow 3).const_mul g).div_const (6*Y^2))
    convert! (entDiff_deriv hg hx hz.1 (hgy z hz)).sub dh using 1
    simp only [Nat.cast_ofNat];ring
  · intro z hz
    have dh := (((((hasDerivAt_id' z).sub_const x).pow 2).const_mul g).div_const (2*Y^2))
    convert! (entSlope_deriv hg hx hz.1 (hgy z hz)).sub dh using 1
    simp only [Nat.cast_ofNat];ring
  intro z hz
  exact sub_nonneg.mpr (entCurve_bound hg hx hz.1 (hgy z hz) hz.2)

