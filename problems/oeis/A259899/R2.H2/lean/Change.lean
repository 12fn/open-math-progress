import Estimate
namespace HeightSwitch.Endpoints
open Real Bounds Records OMA.S_oeis_a259899
noncomputable section

def X (h : ℕ) : ℝ := ((h:ℝ)+2)^2
def w0 (s : ℝ) := shiftQ s - 5*s/2
def score (s : ℝ) (h : ℕ) := observed s (previous s h) h
def errAt (s : ℝ) (h : ℕ) := score s h - slopeScale s * grid s h

variable {K : ℝ} {m h i j k : ℕ}

lemma Xpos (h : ℕ) : 0 < X h := by unfold X; positivity

lemma Xmono : StrictMono X := by
  intro i j h
  unfold X
  gcongr

lemma point (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hp : Required (K^2) m h) :
    let s := K^2
    let n := previous s h
    let M := width n
    Sharp s M (h+2) ∧ |X h-s*M-w0 s| ≤ M⁻¹ ∧ X h ≤ 4*M ∧
      |errAt s h-adjustment s n h| ≤ 100/X h := by
  intro s n M
  have hh : 100 < h := by have := hp.1; omega
  have hf : Sharp s M (h+2) :=
    (switch_estimates hk hm hh (.inr (before_boundary hk hm hh).2)).1
  obtain ⟨hl,hu,_⟩ := hf.toWindow.square
  change 2*M-8 ≤ X h at hl
  have hx := Xpos h
  have ht : M ≤ X h := by linarith [hf.mmin]
  have h0 := width_pos n
  have hpos : 0 < M := h0
  have he : Isolation.possible (K^2) h := ⟨hp.1,by linarith only [hp.2.2]⟩
  obtain ⟨hr,hr'⟩ := Isolation.residual_small hk hm le_rfl he
  refine ⟨hf,?_,hu,?_⟩
  · have eq : X h-s*M-w0 s = residual (K^2) (previous (K^2) h) h := by
      unfold X M n width w0 s residual; ring
    rw [eq,abs_of_nonneg hr,inv_eq_one_div]
    exact hr'.trans (one_div_le_one_div_of_le hpos ht)
  · obtain ⟨_,hrp,_,_,h₁,h₂⟩ := grid_facts hk hm h (by omega)
    have hb : remainder s h ≤ 1/X h := by
      rw [le_div_iff₀ hx, mul_comm]
      change grid (K^2) h ≤ 1
      linarith only [hp.2.2]
    have hu' : scaled s n h - grid s h ≤ 8/X h := by
      change scaled s n h ≤ grid s h + 8*remainder s h at h₂
      rw [div_eq_mul_inv] at hb ⊢
      linarith only [h₂,hb]
    have hp' : 0 ≤ scaled s n h - grid s h := sub_nonneg.mpr h₁
    have heq : errAt s h - adjustment s n h = slopeScale s * (scaled s n h-grid s h) := by
      unfold errAt score adjustment n; ring
    obtain ⟨hsl,hsu⟩ := slope_scale_bound hf.smin hf.smax
    rw [heq,abs_of_nonneg (mul_nonneg (by linarith) hp')]
    refine (mul_le_mul hsu hu' hp' (by norm_num)).trans ?_
    field_simp
    norm_num

lemma approx_block (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hp : Required (K^2) m h) (j : ℕ) :
    |measured (K^2) (previous (K^2) h) h j - refBlock (K^2) (w0 (K^2)) j| ≤
      4*10^84/X h*(1/2)^j := by
  obtain ⟨hf, hw, hx,_⟩ := point hk hm hp
  have hp' := width_pos (previous (K^2) h)
  refine ((block_est hf hw j).trans (summand hf.sr hp' j)).trans ?_
  have hpos := Xpos h
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [div_le_div_iff₀ hp' hpos]
  linarith only [hx]

lemma has_adjust (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hp : Required (K^2) m h) :
    HasSum (measured (K^2) (previous (K^2) h) h)
      (adjustment (K^2) (previous (K^2) h) h) := by
  have := hp.1
  exact measured_sum hk hm (by omega) (before_boundary hk hm (by omega : 100 < h)).1

lemma variation {m₂ : ℕ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hi : Required (K^2) m i) (hj : Required (K^2) m₂ j)
    (h₁ : h ≤ i) (h₂ : h ≤ j) :
    errAt (K^2) i - errAt (K^2) j ≤ 10^90/X h := by
  let s := K^2
  let f (u : ℕ) := measured s (previous s u) u
  have pos := Xpos h
  have hd := (has_adjust hk hm hi).sub (has_adjust hk hm hj)
  have hg := (hasSum_geometric_of_lt_one (r := (1:ℝ)/2) (by norm_num)
    (by norm_num)).mul_left (8*10^84/X h)
  have he (b : ℕ) : f i b - f j b ≤ 8*10^84/X h * (1/2)^b := by
    have est {u r : ℕ} (hu : Required (K^2) r u) (hl : h ≤ u) :
        |f u b - refBlock s (w0 s) b| ≤ 4*10^84/X h * (1/2)^b :=
      (approx_block hk hm hu b).trans (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (by norm_num) pos (Xmono.monotone hl)) (by positivity))
    have hl := (abs_le.mp (est hi h₁)).2
    have hr := (abs_le.mp (est hj h₂)).1
    rw [div_eq_mul_inv] at hl hr ⊢
    linarith only [hl,hr]
  have hb := hasSum_le he hd hg
  have bound {u r : ℕ} (hu : Required (K^2) r u) (hl : h ≤ u) :=
    (point hk hm hu).2.2.2.trans
      (div_le_div_of_nonneg_left (by norm_num) pos (Xmono.monotone hl))
  have hl := (abs_le.mp (bound hi h₁)).2
  have hr := (abs_le.mp (bound hj h₂)).1
  norm_num at hb
  simp only [div_eq_mul_inv] at hl hr hb ⊢
  linarith only [hl,hr,hb,inv_pos.mpr pos]
