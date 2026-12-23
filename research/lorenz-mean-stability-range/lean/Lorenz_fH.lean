import LorenzP0
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000
namespace LorenzMean

lemma fH0_id {t a : ℝ} (a1 : 1 + a ≠ 0) : fH0 (3 / 10 + t) ((13 / 10 + t) / (1 + a)) * (1 + a) ^ 1 = 69*a/10 + t*(3*a + 13) + 199/10 := by
  unfold fH0; field_simp; ring

lemma fH1_id {t a : ℝ} (a1 : 1 + a ≠ 0) : fH1 (3 / 10 + t) ((13 / 10 + t) / (1 + a)) * (1 + a) ^ 1 = -23*a/10 + t*(-a - 7) - 101/10 := by
  unfold fH1; field_simp; ring

lemma fH_w0 {t a : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ a) : 0 < 23*a/5 + t*(2*a + 6) + 49/5 := by positivity

lemma fH_w1 {t a : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ a) : 0 < 69*a/10 + t*(3*a + 13) + 199/10 := by positivity

lemma fH_aux {t a w : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ a) (hw : 0 ≤ w) :
    0 < fH (3 / 10 + t) ((13 / 10 + t) / (1 + a)) (1 / (1 + w)) := by
  have a1 : 0 < 1 + a := by positivity
  have w1 : 0 < 1 + w := by positivity
  have h0 := fH_w0 ht ha
  have h1 := fH_w1 ht ha
  have e : fH (3 / 10 + t) ((13 / 10 + t) / (1 + a)) (1 / (1 + w)) * ((1 + a) ^ 1 * (1 + w) ^ 1) = (23*a/5 + t*(2*a + 6) + 49/5) * w ^ 0 + (69*a/10 + t*(3*a + 13) + 199/10) * w ^ 1 := by
    have e1 : fH (3 / 10 + t) ((13 / 10 + t) / (1 + a)) (1 / (1 + w)) * ((1 + a) ^ 1 * (1 + w) ^ 1) = (fH0 (3 / 10 + t) ((13 / 10 + t) / (1 + a)) * (1 + a) ^ 1) * (1 + w) ^ 1 + (fH1 (3 / 10 + t) ((13 / 10 + t) / (1 + a)) * (1 + a) ^ 1) * (1 + w) ^ 0 := by
      unfold fH; field_simp
    rw [e1, fH0_id a1.ne', fH1_id a1.ne']; ring
  refine pos_of_mul_pos_left (b := (1 + a) ^ 1 * (1 + w) ^ 1) ?_ (by positivity)
  rw [e]
  have := fH_w0 ht ha
  positivity

lemma fH_pos {b n x : ℝ} (hb : 3 / 10 ≤ b) (hn : 0 < n) (hnb : n ≤ b + 1) (hx : 0 < x) (hx1 : x ≤ 1) :
    0 < fH b n x := by
  have h := fH_aux (t := b - 3 / 10) (a := (b + 1 - n) / n) (w := (1 - x) / x) (by linarith)
    (div_nonneg (by linarith) hn.le) (div_nonneg (by linarith) hx.le)
  have hb1 : 0 < b + 1 := by linarith
  have e1 : 3 / 10 + (b - 3 / 10) = b := by ring
  have e2 : (13 / 10 + (b - 3 / 10)) / (1 + (b + 1 - n) / n) = n := by
    rw [show 13 / 10 + (b - 3 / 10) = b + 1 by ring, show 1 + (b + 1 - n) / n = (b + 1) / n by field_simp; ring]
    field_simp
  have e3 : 1 / (1 + (1 - x) / x) = x := by
    rw [show 1 + (1 - x) / x = 1 / x by field_simp; ring]; field_simp
  rwa [e1, e2, e3] at h

end LorenzMean
