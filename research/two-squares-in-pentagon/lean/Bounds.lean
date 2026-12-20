import Mathlib
/- Scalar inequalities for one square at a time. -/
namespace Pent
noncomputable section

def W (z u v : ℝ) := |u - v*z| + |u*z+v|

def low (p r t z : ℝ) :=
  W z t 1 + (1-p*(r-t))*W z 0 (-1) +
  r/2*W z (-1) (-p) + (r/2-t)*W z 1 (-p)

def high (r t z : ℝ) :=
  W z t 1 + (1+t/r)/2*W z r 1 + (1-t/r)/2*W z (-r) 1

lemma quad {h k r : ℝ} (hh : h^2 = 1+k^2) (_hk : 0 ≤ k) (hr : r ≤ 73/100)
    (hr0 : 0 ≤ r) : (2+r)*(h-1) ≤ 273/200*k^2 := by
  have e : h-1 ≤ k^2/2 := by nlinarith [sq_nonneg (h-1)]
  nlinarith only [mul_le_mul_of_nonneg_left e (show 0 ≤ 2+r by linarith),
    mul_le_mul_of_nonneg_right hr (sq_nonneg k)]

lemma linear {h k r : ℝ} (hh : h^2 = 1+k^2) (hk : 0 ≤ k) (hk' : k ≤ 1)
    (hr : r ≤ 73/100) (hr0 : 0 ≤ r) : (2+r)*(h-1) ≤ 23/20*k := by
  have e : h-1 ≤ 21/50*k := by
    by_contra! hn
    nlinarith [mul_nonneg hk (sub_nonneg.mpr hk'), mul_self_lt_mul_self
      (show 0 ≤ 1+21/50*k by linarith) (show 1+21/50*k < h by linarith)]
  linarith only [mul_le_mul_of_nonneg_left e (show 0 ≤ 2+r by linarith),
    mul_le_mul_of_nonneg_right hr hk, hk]

lemma tail {h k r : ℝ} (hh : h^2 = 1+k^2) (hk : 73/100 ≤ k) (hk' : k ≤ 1)
    (hr : r ≤ 73/100) (hr0 : 0 ≤ r) : (2+r)*(h-1) ≤ 2*k-r := by
  have e : h-1 ≤ (2*k-73/100)/(273/100) := by
    by_contra! hn
    nlinarith only [hh, hk, hk', mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hk'),
      mul_self_lt_mul_self (show 0 ≤ 1+(2*k-73/100)/(273/100) by linarith)
        (show 1+(2*k-73/100)/(273/100) < h by linarith)]
  linarith only [mul_le_mul_of_nonneg_left e (show 0 ≤ 2+r by linarith),
    mul_le_mul_of_nonneg_right hr (show 0 ≤ 2*k-73/100 by linarith), hr]

lemma lowBound {p r t z h : ℝ}
    (hp0 : 0 ≤ p) (hp : p ≤ 1/3) (hr0 : 72/100 ≤ r) (hr : r ≤ 73/100)
    (ht0 : 0 ≤ t) (ht : t ≤ 1/3) (hz : |z| ≤ 1)
    (hh : h^2 = 1+z^2) (hh0 : 1 ≤ h) :
    (2+r-7/10*t)*h ≤ low p r t z := by
  have hr' : 0 ≤ r := by linarith
  have ha : 1-p*(r-t) ≥ 3/4 := by
    nlinarith [mul_le_mul hp (show r-t ≤ 73/100 by linarith)
      (show 0 ≤ r-t by linarith) (by norm_num : (0:ℝ) ≤ 1/3)]
  have e : 2+r-t+3/4*|z|+(2-p)*t*z+|t-z| ≤ low p r t z := by
    have a : 1+t*z+|t-z| ≤ W z t 1 := by
      unfold W
      rw [one_mul]
      linarith [le_abs_self (t*z+1)]
    have b : W z 0 (-1) = 1+|z| := by simp [W, add_comm]
    have c : 1+p+(1-p)*z ≤ W z (-1) (-p) := by
      unfold W
      linarith [neg_le_abs (-1 - -p*z), neg_le_abs (-1*z + -p)]
    have d : 1+p-(1-p)*z ≤ W z 1 (-p) := by
      unfold W
      linarith [le_abs_self (1 - -p*z), neg_le_abs (1*z + -p)]
    unfold low
    rw [b]
    linarith only [a, mul_le_mul_of_nonneg_left c (show 0 ≤ r/2 by linarith),
      mul_le_mul_of_nonneg_left d (show 0 ≤ r/2-t by linarith),
      mul_le_mul_of_nonneg_right ha (abs_nonneg z)]
  apply le_trans _ e
  have q := mul_le_mul_of_nonneg_left hh0 ht0
  rcases le_total 0 z with hz0|hz0
  · rw [abs_of_nonneg hz0] at hz ⊢
    have f := mul_le_mul_of_nonneg_right (show 3/2 ≤ 2-p by linarith)
      (mul_nonneg ht0 hz0)
    rcases le_total z (1/2) with hsmall|hlarge
    · have a := le_abs_self (t-z)
      have b := neg_le_abs (t-z)
      linarith only [quad hh hz0 hr hr', q, f, a, b, hz0, mul_nonneg ht0 hz0,
        mul_le_mul_of_nonneg_right b hz0, mul_le_mul_of_nonneg_left hsmall (abs_nonneg (t-z))]
    · linarith only [linear hh hz0 hz hr hr', q, f, neg_le_abs (t-z),
        mul_le_mul_of_nonneg_left hlarge ht0, hlarge, ht]
  · rw [abs_of_nonpos hz0] at hz ⊢
    have hn := neg_nonneg.mpr hz0
    have hv : h^2 = 1+(-z)^2 := by rw [neg_sq, hh]
    linarith only [linear hv hn hz hr hr', q, le_abs_self (t-z),
      mul_nonneg hp0 (mul_nonneg ht0 hn), mul_le_mul_of_nonneg_right ht hn,
      mul_le_mul_of_nonneg_left hz ht0, hn]

lemma highBound {r t z h : ℝ}
    (hr0 : 72/100 ≤ r) (hr : r ≤ 73/100)
    (ht0 : 0 ≤ t) (ht : t ≤ 1/3) (hz : |z| ≤ 1)
    (hh : h^2 = 1+z^2) (hh0 : 1 ≤ h) :
    (2+r-7/10*t)*h ≤ high r t z := by
  have hr' : 0 < r := by linarith
  let b := t/r
  have hb : b*r = t := div_mul_cancel₀ _ hr'.ne'
  have hb0 : 0 ≤ b := div_nonneg ht0 hr'.le
  have hb1 : t ≤ b := by nlinarith
  have hb2 : b ≤ 7/5*t := by nlinarith
  have a : 1+t*z+|t-z| ≤ W z t 1 := by
    unfold W
    rw [one_mul]
    linarith [le_abs_self (t*z+1)]
  have ew (i j : ℝ) (ei : r-z+2*i ≤ |r-z|) (ej : r+z+2*j ≤ |-r-z|) :
      2+r+(2*t-b)*z+|t-z|+(1+b)*i+(1-b)*j ≤ high r t z := by
    have c : 1+r+(r-1)*z+2*i ≤ W z r 1 := by
      unfold W
      rw [one_mul]
      linarith only [ei, le_abs_self (r*z+1)]
    have d : 1+r-(r-1)*z+2*j ≤ W z (-r) 1 := by
      unfold W
      rw [one_mul]
      linarith only [ej, le_abs_self (-r*z+1)]
    unfold high
    change _ ≤ _ + (1+b)/2*_ + (1-b)/2*_
    linarith only [a, congrArg (· * z) hb,
      mul_le_mul_of_nonneg_left c (show 0 ≤ (1+b)/2 by linarith),
      mul_le_mul_of_nonneg_left d (show 0 ≤ (1-b)/2 by linarith)]
  have ei : r-z+2*0 ≤ |r-z| := by linarith [le_abs_self (r-z)]
  have ej : r+z+2*0 ≤ |-r-z| := by linarith [neg_le_abs (-r-z)]
  have q := mul_le_mul_of_nonneg_left hh0 ht0
  rcases le_total 0 z with hz0|hz0
  · rw [abs_of_nonneg hz0] at hz
    have f := mul_le_mul_of_nonneg_right hb2 hz0
    rcases le_total z (1/2) with hsmall|hlarge
    · linarith only [ew 0 0 ei ej, quad hh hz0 hr hr'.le, f, q, neg_le_abs (t-z),
        abs_nonneg (t-z), mul_le_mul_of_nonneg_left hsmall hz0, hz0, mul_nonneg ht0 hz0]
    have g := mul_le_mul_of_nonneg_left hlarge ht0
    rcases le_total z (73/100) with hm|hl
    · linarith only [ew 0 0 ei ej, quad hh hz0 hr hr'.le, f, q, neg_le_abs (t-z),
        g, mul_le_mul_of_nonneg_left hm hz0, hz0]
    · have ex := ew (z-r) 0 (by linarith [neg_le_abs (r-z)]) ej
      linarith only [ex, tail hh hl hz hr hr'.le, f, q, g, neg_le_abs (t-z),
        mul_nonneg hb0 (show 0 ≤ z-r by linarith)]
  · rw [abs_of_nonpos hz0] at hz
    have hn := neg_nonneg.mpr hz0
    have hv : h^2 = 1+(-z)^2 := by rw [neg_sq, hh]
    have f := mul_le_mul_of_nonneg_right hb1 hn
    have g := mul_le_mul_of_nonneg_left hz ht0
    rcases le_total (-z) (73/100) with hm|hl
    · linarith only [ew 0 0 ei ej, quad hv hn hr hr'.le, f, g, q, le_abs_self (t-z),
        mul_le_mul_of_nonneg_left hm hn, hn, ht0]
    · have ex := ew 0 (-z-r) ei (by linarith [le_abs_self (-r-z)])
      linarith only [ex, tail hv hl hz hr hr'.le, f, g, q, le_abs_self (t-z),
        mul_le_mul_of_nonneg_left hz hb0, hb, hb2, ht0]
end
end Pent
