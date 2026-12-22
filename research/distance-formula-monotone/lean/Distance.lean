import Mean

noncomputable section
namespace AK
open Real

def X (m z : ℝ) := (1-m)/m / (1+z)^3
def t (m z : ℝ) := X m z ^ (1/6 : ℝ)
def error (L : Law) (m lens source : ℝ) :=
  if m = 1 then 0 else err L (t m source) (t m lens)

variable {m n l u z w : ℝ}
lemma xpos (hm : 0 < m) (hm' : m < 1) (hz : 0 ≤ z) : 0 < X m z := by
  unfold X
  have := sub_pos.mpr hm'
  positivity

lemma tpow (hm : 0 < m) (hm' : m < 1) (hz : 0 ≤ z) : (t m z)^6 = X m z := by
  unfold t
  rw [← Real.rpow_mul_natCast (xpos hm hm' hz).le]
  norm_num

lemma tpos (hm : 0 < m) (hm' : m < 1) (hz : 0 ≤ z) : 0 < t m z :=
  Real.rpow_pos_of_pos (xpos hm hm' hz) _

lemma red (hm : 0 < m) (hm' : m < 1) (hz : 0 ≤ z) (h : z < w) :
    t m w < t m z := by
  apply Real.rpow_lt_rpow (xpos hm hm' (hz.trans h.le)).le _ (by norm_num)
  exact div_lt_div_of_pos_left (div_pos (sub_pos.mpr hm') hm) (by positivity)
    (pow_lt_pow_left₀ (add_lt_add_right h 1) (by positivity) (by decide))

lemma density (hm : 0 < m) (hn : n < 1) (hz : 0 ≤ z) (h : m < n) :
    t n z < t m z := by
  have np := hm.trans h
  apply Real.rpow_lt_rpow (xpos np hn hz).le _ (by norm_num)
  apply div_lt_div_of_pos_right _ (by positivity)
  rw [div_lt_div_iff₀ np hm]
  linarith

theorem exact_redshift (hm : 0 < m) (hm' : m < 1) (hl : 0 ≤ l) (hz : l < z) (h : z < w) :
    error E m l w < error E m l z := by
  have a := red hm hm' hl hz
  have b := red hm hm' (hl.trans hz.le) h
  simp only [error,if_neg hm'.ne]
  exact exact_shift (tpos hm hm' (hl.trans (hz.trans h).le)).le (b.trans a) a b.le
    le_rfl (.inl b)

theorem exact_lens (hm : 0 < m) (hm' : m < 1) (hl : 0 ≤ l) (h : l < u) (hz : u < z) :
    error E m u z < error E m l z := by
  have a := red hm hm' hl h
  have b := red hm hm' (hl.trans h.le) hz
  simp only [error,if_neg hm'.ne]
  exact exact_shift (tpos hm hm' (hl.trans (h.trans hz).le)).le b (b.trans a)
    le_rfl a.le (.inr a)

theorem exact_density (hm : 0 < m) (h : m < n) (hn : n ≤ 1) (hl : 0 ≤ l) (hz : l < z) :
    error E n l z < error E m l z := by
  have mp := h.trans_le hn
  have np := hm.trans h
  have h0 := hl.trans hz.le
  have a := red hm mp hl hz
  rcases hn.eq_or_lt with e | e
  · simp only [error, if_pos e, if_neg mp.ne, err]
    exact mul_pos (by norm_num) (abs_pos.mpr (sub_pos.mpr
      (over (tpos hm mp h0).le a)).ne')
  have b := density hm e h0 h
  simp only [error,if_neg mp.ne,if_neg e.ne]
  exact exact_shift (tpos np e h0).le (red np e hl hz) a b.le
    (density hm e hl h).le (.inl b)

theorem printed_redshift :
    error P (10/21) 0 (3/100) < error P (10/21) 0 (31/1000) := by
  have hm : (0:ℝ) < 10/21 := by norm_num
  have h : (10:ℝ)/21 < 1 := by norm_num
  have a := red hm h (le_refl 0) (by norm_num : (0:ℝ) < 3/100)
  have b := red hm h (by norm_num : (0:ℝ) ≤ 3/100) (by norm_num : (3:ℝ)/100 < 31/1000)
  simp only [error, if_neg h.ne]
  apply printed_reverse (tpos hm h (by norm_num)).le _ _ (b.trans a) a b.le le_rfl (.inl b)
  · rw [tpow hm h (by norm_num)]; norm_num [X]
  · rw [tpow hm h (by norm_num)]; norm_num [X]

theorem printed_density :
    error P (10/21) 0 (3/100) < error P (477/1000) 0 (3/100) := by
  have hm : (0:ℝ) < 10/21 := by norm_num
  have hn : (477:ℝ)/1000 < 1 := by norm_num
  have h : (10:ℝ)/21 < 477/1000 := by norm_num
  have hz : (0:ℝ) < 3/100 := by norm_num
  have a := red hm (h.trans hn) (le_refl 0) hz
  have b := red (hm.trans h) hn (le_refl 0) hz
  have c := density hm hn hz.le h
  rw [error,error,if_neg (h.trans hn).ne,if_neg hn.ne]
  apply printed_reverse (tpos (hm.trans h) hn hz.le).le _ _ b a c.le
    (density hm hn le_rfl h).le (.inl c)
  · rw [tpow (hm.trans h) hn hz.le]; norm_num [X]
  · rw [tpow hm (h.trans hn) le_rfl]; norm_num [X]

open Filter Topology
theorem sharp (L : Law) (a : ℝ) :
    Tendsto (err L a) (𝓝[≠] a) (𝓝 (100 * |L.r (a^6)-1|)) := by
  have f := hasDerivAt_iff_tendsto_slope.mp (fd L a)
  have g := hasDerivAt_iff_tendsto_slope.mp (exactD a)
  have h := f.div g (wpos a).ne'
  rw [mul_div_cancel_right₀ _ (wpos a).ne'] at h
  have r : Tendsto (ratio L a) (𝓝[≠] a) (𝓝 (L.r (a^6))) := by
    apply h.congr'
    filter_upwards [eventually_mem_nhdsWithin] with b hb
    have ne : b - a ≠ 0 := sub_ne_zero.mpr hb
    simp only [Pi.div_apply, slope_def_field, ratio]
    rw [div_div_div_cancel_right₀ ne]
  exact tendsto_const_nhds.mul (r.sub (tendsto_const_nhds (x := (1:ℝ)))).abs

#print axioms sharp
#print axioms exact_redshift
#print axioms exact_lens
#print axioms exact_density
#print axioms exact_bounds
#print axioms printed_redshift
#print axioms printed_density
end AK
