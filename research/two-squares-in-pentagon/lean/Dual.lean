import Model
namespace Pent
noncomputable section

lemma below {a : Square} (ha : Inside a) {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1/3) :
    (2+r-7/10*t)*sideLen a ≤ 2*F a t 1 + 2*R+(r-t) := by
  obtain ⟨w,z,h,hw,hz,e,f,g,k⟩ := repAll a.c a.s
  have i := mul_le_mul_of_nonneg_left (lowBound p0 p1 rlo rhi ht0 ht hz e f) hw
  have hh := ha.base
  have hl := ha.left
  have hr := ha.right
  have x : 0 ≤ 1-p*(r-t) := by
    have u : 0 ≤ r-t := by linarith [rlo]
    nlinarith [mul_le_mul p1 (show r-t ≤ 73/100 by linarith [rhi]) u
      (by norm_num : (0:ℝ) ≤ 1/3)]
  unfold F at hh hl hr ⊢
  rw [side, k] at hl hr
  rw [k] at hh
  unfold sideLen
  rw [k, g]
  unfold low at i
  linarith only [i, mul_le_mul_of_nonneg_left hh x,
    mul_le_mul_of_nonneg_left hl (show 0 ≤ r/2 by linarith [rp]),
    mul_le_mul_of_nonneg_left hr (show 0 ≤ r/2-t by linarith [rlo])]

lemma above {a : Square} (ha : Inside a) {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1/3) :
    (2+r-7/10*t)*sideLen a ≤ 2*F a (-t) (-1) + 2*T := by
  obtain ⟨w,z,h,hw,hz,e,f,g,k⟩ := repAll a.c a.s
  have i := mul_le_mul_of_nonneg_left (highBound rlo rhi ht0 ht hz e f) hw
  have hl := ha.roofL
  have hr := ha.roofR
  have x := div_nonneg ht0 rp.le
  have y : t/r ≤ 1 := by rw [div_le_iff₀ rp]; linarith [rlo]
  have id : t/r*r = t := div_mul_cancel₀ _ rp.ne'
  unfold F at hl hr ⊢
  rw [k] at hl hr
  unfold sideLen
  rw [negSpan, k, g]
  unfold high at i
  generalize t/r = m at x y id i
  linarith only [i, congrArg (· * a.x) id,
    mul_le_mul_of_nonneg_left hr (show 0 ≤ (1+m)/2 by linarith),
    mul_le_mul_of_nonneg_left hl (show 0 ≤ (1-m)/2 by linarith)]

lemma dual {a b : Square} (ha : Inside a) (hb : Inside b) {t : ℝ}
    (ht0 : 0 ≤ t) (ht : t ≤ 1/3) (hs : Sep a b t 1) : sideLen a + sideLen b ≤ M := by
  have hp : 0 < 2+r-7/10*t := by linarith [rlo]
  apply le_of_mul_le_mul_left _ hp
  unfold Sep at hs
  have e : 7/10*M ≤ 1 := by linarith [digits.2]
  linarith only [below ha ht0 ht, above hb ht0 ht, hs, ME, mul_le_mul_of_nonneg_left e ht0]

lemma wedge {a b : Square} (ha : Inside a) (hb : Inside b) {u v : ℝ}
    (hu : 0 ≤ u) (hv : 0 < v) (h : u ≤ p*v) (hs : Sep a b u v) :
    sideLen a + sideLen b ≤ M := by
  apply dual ha hb (div_nonneg hu hv.le) ((div_le_iff₀ hv).mpr
    (h.trans (mul_le_mul_of_nonneg_right p1 hv.le)))
  unfold Sep at hs ⊢
  apply le_of_mul_le_mul_left _ hv
  rw [mul_add, ← scale a _ _ v hv.le, ← scale b _ _ v hv.le, mul_neg, mul_neg,
    mul_div_cancel₀ _ hv.ne', mul_one, mul_zero]
  exact hs
end
end Pent
