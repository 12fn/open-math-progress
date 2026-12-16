import Spatial
namespace HeightSwitch.Endpoints
open Real Bounds Records OMA.S_oeis_a259899
noncomputable section

lemma square_gap {a b c : ℝ} (ha : 0 < a) (hb : 10^99 < b)
    (hd : 1 ≤ b-a) (he : 1 ≤ c-b) (hp : 10^98 ≤ (b-a)*(c-b)) :
    10^96*c^2 ≤ (b^2-a^2)*(c^2-b^2) := by
  have hb' : 0 < b := by linarith
  have hc : 0 < c := by linarith
  have h₁ : b*(b-a) ≤ b^2-a^2 := by nlinarith
  have h₂ : c*(c-b) ≤ c^2-b^2 := by nlinarith
  have h₃ : 10^96*c ≤ b*((b-a)*(c-b)) := by
    rcases le_total c (2*b) with h|h
    · linarith only [mul_le_mul_of_nonneg_left hp hb'.le,h,hb']
    · have ht : c/2 ≤ (b-a)*(c-b) := by nlinarith
      linarith only [mul_le_mul hb.le ht (by positivity) hb'.le,hc]
  refine le_trans ?_ (mul_le_mul h₁ h₂ (by nlinarith) (by nlinarith))
  linarith only [mul_le_mul_of_nonneg_left h₃ hc.le]

lemma interp {A B C x y z g : ℝ} (ha : 0 < A) (hab : A < B) (hbc : B < C)
    (hg : 1/10 ≤ g) (hx : g ≤ A*x) (hz : g ≤ C*z)
    (he : (C-A)*y = (C-B)*x + (B-A)*z)
    (hgaps : 10^96 * C ≤ (B-A)*(C-B)) :
    g + 10^95/A ≤ B*y := by
  have hb := ha.trans hab
  have hc := hb.trans hbc
  have ht : 10^95*C ≤ g*((B-A)*(C-B)) := by
    have hu : 0 ≤ (B-A)*(C-B) := by nlinarith
    linarith only [hgaps,mul_le_mul_of_nonneg_right hg hu]
  have hca : 0 < C-A := by linarith
  rw [← le_sub_iff_add_le',div_le_iff₀ ha]
  apply le_of_mul_le_mul_left _ (mul_pos hc hca)
  have h₁ : 0 ≤ B*C*(C-B) := mul_nonneg (by positivity) (by linarith)
  have h₂ : 0 ≤ B*A*(B-A) := mul_nonneg (by positivity) (by linarith)
  linear_combination -B*A*C*he + B*C*(C-B)*hx + B*A*(B-A)*hz + (C-A)*ht

variable {K : ℝ} {m h i j k : ℕ}

lemma gain {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hr : Record (1/K^2) m) (hl : 10^198 < m)
    (hi : Required (K^2) m i) (hj : Required (K^2) m j) (hk' : Required (K^2) m k)
    (hij : i < j) (hjk : j < k)
    (gi : 1/10 ≤ grid (K^2) i) (gk : 1/10 ≤ grid (K^2) k) :
    min (grid (K^2) i) (grid (K^2) k) + 10^95 / X i ≤ grid (K^2) j := by
  have hgap := gap_prod hr hl hi hj hk' hij hjk
  have hb : 10^99 < (j:ℝ)+2 := by exact_mod_cast (show 10^99 < j+2 by have := hj.1; omega)
  apply interp (Xpos i) (Xmono hij) (Xmono hjk) (le_min gi gk)
    (min_le_left _ _) (min_le_right _ _) (affine hk hm hr hi hj hk')
  have hd : (i:ℝ)+1 ≤ j := by exact_mod_cast hij
  have he : (j:ℝ)+1 ≤ k := by exact_mod_cast hjk
  exact square_gap (by positivity) hb (by linarith) (by linarith) (by linarith only [hgap])

lemma test_iff (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hp : Required (K^2) m h) :
    lateTest (K^2) h ↔ 0 ≤ score (K^2) h := by
  have := hp.1
  rw [late_iff hk hm (by omega : 100 < h),score,← not_lt,← observed_sign (K^2),not_lt]

lemma propagate {m₂ : ℕ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hi : Required (K^2) m i) (hj : Required (K^2) m₂ j)
    (h₁ : h ≤ i) (h₂ : h ≤ j) (ht : lateTest (K^2) i)
    (hg : grid (K^2) i + 10^95/X h ≤ grid (K^2) j) : lateTest (K^2) j := by
  have hx := Xpos h
  have he := variation hk hm hi hj h₁ h₂
  have hl := (test_iff hk hm hi).mp ht
  apply (test_iff hk hm hj).mpr
  have hs := (point hk hm hj).1
  have hu := (slope_scale_bound hs.smin hs.smax).1
  have hb : 10^95/X h ≤ grid (K^2) j - grid (K^2) i := by linarith
  have hc := mul_le_mul hu hb (by positivity) (by linarith)
  unfold errAt at he
  simp only [div_eq_mul_inv] at he hc
  linarith only [hc,he,hl,inv_pos.mpr hx]

lemma interior (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hr : Record (1/K^2) m) (hl : 10^198 < m)
    (hi : Required (K^2) m i) (hj : Required (K^2) m j) (hk' : Required (K^2) m k)
    (hij : i < j) (hjk : j < k)
    (ti : lateTest (K^2) i) (tk : lateTest (K^2) k) : lateTest (K^2) j := by
  have low {u : ℕ} (hu : Required (K^2) m u) (ht : lateTest (K^2) u) :
      1/10 ≤ grid (K^2) u := by
    have hh := (Threshold.sharp_late hk hm hu.1 Threshold.tight_cert).1 ht
    linarith only [hh,Threshold.edge_bounds.2.2.1]
  have he := gain hk hm hr hl hi hj hk' hij hjk (low hi ti) (low hk' tk)
  rcases le_total (grid (K^2) i) (grid (K^2) k) with h|h
  · rw [min_eq_left h] at he
    exact propagate hk hm hi hj le_rfl hij.le ti he
  · rw [min_eq_right h] at he
    exact propagate hk hm hk' hj (hij.trans hjk).le hij.le tk he
