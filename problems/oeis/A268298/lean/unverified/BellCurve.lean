import BellDeriv
open Finset OMA.S_oeis_a268298
namespace A268298


lemma bell_second {P T z : ℝ} (hz : 0<z) (hp : z^2 < P) (ht : z ≤ T) :
    ∃ d, HasDerivAt (fun t => -T*bellSlope (P/t^2)-2*t) d z ∧ 0 ≤ d := by
  have hP : 0<P := by nlinarith
  have hu : 1<P/z^2 := (one_lt_div (by positivity : 0<z^2)).mpr hp
  obtain ⟨d,hd,hd'⟩ := bell_slope_deriv hu
  have hr : HasDerivAt (fun t : ℝ => P/t^2) (-(2*(P/z^2)/z)) z := by
    convert! (hasDerivAt_const z P).div ((hasDerivAt_id' z).pow 2) (pow_ne_zero 2 hz.ne') using 1
    norm_num
    field_simp
  refine ⟨_,((hd.comp z hr).const_mul (-T)).sub ((hasDerivAt_id' z).const_mul 2),?_⟩
  have ht' := hz.trans_le ht
  have h := (div_le_iff₀ (by positivity : 0<P/z^2)).mp hd'
  have h1 := mul_le_mul_of_nonneg_left h ht'.le
  rw [mul_one] at h1
  field_simp at h1 ⊢
  nlinarith [mul_le_mul_of_nonneg_right ht (sq_nonneg z)]

lemma bell_curve {P T a c : ℝ} (ha : 0 < a) (hc : c^2<P) (ht : c ≤ T) :
    ConvexOn ℝ (Set.Icc a c) (fun t => -T*bell P t-t^2) := by
  have h (z : ℝ) (hz : z ∈ Set.Icc a c) : z^2 < P := by
    have := ha.trans_le hz.1
    exact lt_of_le_of_lt (by gcongr;exact hz.2) hc
  let f' := fun t : ℝ => -T*bellSlope (P/t^2)-2*t
  apply convex_of_slopes (convex_Icc _ _) _ f' (deriv f')
  · intro z hz
    convert! ((bell_deriv (ha.trans_le hz.1) (h z hz)).const_mul (-T)).sub
      ((hasDerivAt_id' z).pow 2) using 1
    simp [f']
  · intro z hz
    obtain ⟨d,hd,_⟩ := bell_second (ha.trans_le hz.1) (h z hz) (hz.2.trans ht)
    rw [show deriv f' z=d from hd.deriv]
    exact hd
  intro z hz
  obtain ⟨d,hd,hd'⟩ := bell_second (ha.trans_le hz.1) (h z hz) (hz.2.trans ht)
  rwa [show deriv f' z=d from hd.deriv]

