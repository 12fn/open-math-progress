import TuneCurve
open Finset OMA.S_oeis_a268298
namespace A268298


lemma tune_main {g h x y L R : ℝ} (hg : 0<g) (hh : g<h) (hx : 0<x)
    (hxy : x<y) (hgy : g*y<h*x) (hr : 2≤R)
    (hf : |entDiff g h x y| ≤ L) (hl : L < g*(y-x)) (hd : R^4 ≤ g*(y-x))
    (hd' : R^2*(y-x) ≤ x) :
    |bellSlope (h/g)| *R^4 ≤ L+16 := by
  obtain ⟨u,z,hz,hzu,hu,h1,h2⟩ := tune_points hg hx hxy hgy
  rw [tune_start hg hh hx] at h2
  have hr0 : 0<R := by linarith
  have hr2 : 2*y ≤ 3*x := by nlinarith [mul_le_mul_of_nonneg_right (show 2 ≤ R^2 by nlinarith) (sub_nonneg.mpr hxy.le)]
  have hc := entCurve_bound hg hx hz.le
    ((mul_le_mul_of_nonneg_left (hzu.trans hu).le hg.le).trans_lt hgy) (hzu.trans hu).le
  have hc' := (show 0 ≤ g*(z-x)/y^2 from div_nonneg
    (mul_nonneg hg.le (sub_nonneg.mpr hz.le)) (sq_nonneg _)).trans hc
  have hlow := mul_nonneg hc' (sub_nonneg.mpr (hz.trans hzu).le)
  have ht : |entSlope g h x u| *(y-x) ≤ L := by
    rw [h1,abs_div,abs_of_pos (sub_pos.mpr hxy),div_mul_cancel₀ _ (sub_pos.mpr hxy).ne']
    exact hf
  have hm := (mul_lt_mul_iff_left₀ (sub_pos.mpr hxy)).mp (ht.trans_lt hl)
  have hh2 : 2*g ≤ h := by
    by_contra! hn
    have hh' := bell_negative ((one_lt_div hg).mpr hh) ((div_le_iff₀ hg).mpr hn.le)
    linarith [mul_le_mul_of_nonneg_left hh' hg.le,(abs_lt.mp hm).2]
  have hv := tune_curve hg hh2 hx hz.le (by linarith : 2*z ≤ 3*x)
  have hh' : entCurve g h x z*(u-x)*R^4 ≤ 16*g := by
    have hzx := sub_nonneg.mpr hz.le
    have hux := sub_nonneg.mpr (hz.trans hzu).le
    calc
      _ ≤ 16*g*(y-x)/x^2*(y-x)*R^4 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul (hv.trans (by gcongr;linarith)) (by linarith)
          hux (by have := sub_pos.mpr hxy;positivity)
      _ = 16*g*(R^2*(y-x))^2/x^2 := by ring
      _ ≤ _ := by
        rw [div_le_iff₀ (by positivity)]
        have := sub_pos.mpr hxy
        gcongr
  have ht' : |entSlope g h x u| *R^4 ≤ g*L := by
    apply (mul_le_mul_of_nonneg_left hd (abs_nonneg _)).trans
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left ht hg.le
  apply (mul_le_mul_iff_right₀ hg).mp
  rw [← mul_assoc,← abs_of_pos hg,← abs_mul,abs_of_pos hg,← abs_of_pos (by positivity : 0<R^4),
    ← abs_mul,abs_le]
  constructor <;> linarith only [mul_le_mul_of_nonneg_right (le_of_eq h2) (pow_nonneg hr0.le 4),
    congrArg (fun t => t*R^4) h2,hh',ht',mul_nonneg hlow (pow_nonneg hr0.le 4),
    mul_le_mul_of_nonneg_right (le_abs_self (entSlope g h x u)) (pow_nonneg hr0.le 4),
    mul_le_mul_of_nonneg_right (neg_le_abs (entSlope g h x u)) (pow_nonneg hr0.le 4),hg]

