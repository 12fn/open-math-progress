import Coupons
noncomputable section
namespace Randic
open Limb Real
variable {s t : ℝ}

/-- The non-1-2 edges contribute a weak slope inequality. -/
lemma gain_slope (hs : 0 < s) (hst : s < t) (a : Limb) (p : ℝ) (hp : 0 < p) :
    coupons a p * (s*(U t-1)-t*(U s-1)) ≤ s * gain t a (p^t) - t * gain s a (p^s) := by
  have edge (p : ℝ) (hp : 0 < p) (q : ℝ) (hq : 0 < q) :
      t * (p^s*q^s-1) ≤ s * (p^t*q^t-1) := by
    rw [← mul_rpow hp.le hq.le, ← mul_rpow hp.le hq.le]
    by_cases h : p*q = 1
    · simp [h]
    · exact (slope hs hst (mul_pos hp hq) h).le
  induction a generalizing p with
  | tip =>
    rw [coupons, gain, gain]
    split
    · subst p; simp
    · unfold U; linarith only [edge p hp 2 (by norm_num)]
  | line a ia =>
    have hi := ia 1 (by norm_num)
    simp only [one_rpow] at hi
    rw [coupons,gain,gain]
    split
    · subst p; unfold U at *; linarith only [hi]
    · have e := edge p hp 1 (by norm_num)
      simp only [one_rpow,mul_one] at e
      linarith only [hi,e]
  | fork a b ia ib =>
    rw [coupons,gain,gain]
    unfold W
    linarith only [ia (2/3) (by norm_num), ib (2/3) (by norm_num), edge p hp (2/3) (by norm_num)]
  | fan a b c ia ib ic =>
    rw [coupons,gain,gain]
    unfold V
    linarith only [ia (1/2) (by norm_num), ib (1/2) (by norm_num), ic (1/2) (by norm_num),
      edge p hp (1/2) (by norm_num)]

theorem crossing (hs : 0 < s) (hs1 : s < 1) (hst : s < t) (a : Limb)
    (ha : branched a) (h : 0 ≤ X s a (U s)) : 0 < X t a (U t) := by
  have hc := need_coupons hs hs1 a ha h
  have e : 0 < s*(U t-1)-t*(U s-1) :=
    sub_pos.mpr (slope hs hst (by norm_num) (by norm_num))
  have g := gain_slope hs hst a 2 (by norm_num)
  have h' := (mul_lt_mul_of_pos_right hc e).trans_le g
  apply pos_of_mul_pos_right _ hs.le
  have h'' := mul_nonneg (hs.trans hst).le h
  unfold X at *
  unfold U at *
  linarith only [h',h'']

end Randic
