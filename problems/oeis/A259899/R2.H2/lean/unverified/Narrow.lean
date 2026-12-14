import Radical
namespace HeightSwitch.Root
open OMA.S_oeis_a259899 Threshold Endpoints Descent Real Records Bounds
noncomputable section

def reference (s : ℝ) := ∑' b, refBlock s (w0 s) b
def centerCut (s : ℝ) := min (cutoff 2) (max (cutoff (-2)) (-reference s/slopeScale s))

variable {K : ℝ} {n m h : ℕ}

lemma reference_error (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hr : Required (K^2) m h) :
    |errAt (K^2) h-reference (K^2)| ≤ 10^90/X h := by
  let s := K^2
  let f := measured s (previous s h) h
  let g := refBlock s (w0 s)
  have hf : HasSum f (adjustment s (previous s h) h) := has_adjust hk hm hr
  have ht := (hasSum_geometric_of_lt_one (r := (1:ℝ)/2) (by norm_num)
    (by norm_num)).mul_left (4*10^84/X h)
  have he (b : ℕ) : |f b-g b| ≤ (4*10^84/X h)*(1/2)^b := approx_block hk hm hr b
  have hd : Summable (fun b => f b-g b) := Summable.of_norm_bounded ht.summable
    (by simpa only [Real.norm_eq_abs] using he)
  have hg : Summable g := by
    convert! hf.summable.sub hd using 1
    funext b
    simp
  have hv := hf.sub hg.hasSum
  have hu := hasSum_le (fun b => (abs_le.mp (he b)).2) hv ht
  have hl := hasSum_le (fun b => (abs_le.mp (he b)).1) ht.neg hv
  have hq := abs_le.mp (point hk hm hr).2.2.2
  change -((4*10^84/X h)*(1-(1:ℝ)/2)⁻¹) ≤ adjustment (K^2) (previous (K^2) h) h-reference (K^2) at hl
  change adjustment (K^2) (previous (K^2) h) h-reference (K^2) ≤ (4*10^84/X h)*(1-(1:ℝ)/2)⁻¹ at hu
  rw [abs_le]
  norm_num at hl hu
  simp only [div_eq_mul_inv] at hl hu hq ⊢
  constructor <;> linarith only [hl,hu,hq.1,hq.2,inv_pos.mpr (Xpos h)]

lemma center_bounds (s : ℝ) : cutoff (-2) ≤ centerCut s ∧ centerCut s ≤ cutoff 2 :=
  ⟨le_min (by linarith only [width_cutoff]) (le_max_left _ _),min_le_left _ _⟩

lemma refine_test (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hh : 18*10^99 < h+2) :
    (lateTest (K^2) h → centerCut (K^2)-10^90/X h < grid (K^2) h) ∧
    (centerCut (K^2)+10^90/X h ≤ grid (K^2) h → lateTest (K^2) h) := by
  have h₀ := sharp_late hk hm hh tight_cert
  have hd : 0 < 10^90/X h := div_pos (by norm_num) (Xpos _)
  have hc := (center_bounds (K^2)).2
  by_cases hg : grid (K^2) h < cutoff 2
  · have hb : grid (K^2) h < 0.11 := hg.trans (by linarith only [edge_bounds.2.2.2])
    obtain ⟨m,_,_,hcan⟩ := candidate_exists hk hm hh hb
    have hr : Required (K^2) m h := ⟨hh,hcan,hb⟩
    have he := abs_le.mp (reference_error hk hm hr)
    unfold errAt at he
    have hl := (slope_scale_bound (precise_scale hk hm).1 (precise_scale hk hm).2).1
    have hp : 0 < slopeScale (K^2) := by linarith
    have hx : 10^90/X h < slopeScale (K^2)*(10^90/X h) :=
      lt_mul_of_one_lt_left hd (by linarith only [hl])
    constructor
    · intro ht
      have hf := h₀.1 ht
      have hs := (test_iff hk hm hr).mp ht
      rw [sub_lt_iff_lt_add,centerCut]
      apply lt_of_le_of_lt (min_le_right _ _)
      apply max_lt (by linarith only [hf,hd])
      rw [div_lt_iff₀ hp]
      linarith only [hs,he.2,hx]
    · intro ht
      have h1 : centerCut (K^2) < cutoff 2 := by linarith only [ht,hg,hd]
      have h2 : -reference (K^2)/slopeScale (K^2) ≤ centerCut (K^2) := by
        unfold centerCut at h1 ⊢
        rw [min_eq_right ((min_lt_iff.mp h1).resolve_left (lt_irrefl _)).le]
        exact le_max_right _ _
      rw [div_le_iff₀ hp] at h2
      apply (test_iff hk hm hr).mpr
      linarith only [he.1,h2,hx,mul_le_mul_of_nonneg_left ht hp.le]
  · exact ⟨fun _ => by linarith only [hg,hc,hd],fun _ => h₀.2 (le_of_not_gt hg)⟩

def low (s : ℝ) (n : ℕ) := max (cutoff (-2)) (centerCut s-10^90/((n:ℝ)+1))
def high (s : ℝ) (n : ℕ) := min (cutoff 2) (centerCut s+10^90/((n:ℝ)+1))

lemma low_bounds (s : ℝ) (n : ℕ) : cutoff (-2) ≤ low s n ∧ low s n < cutoff 2 := by
  have h : 0 < 10^90/((n:ℝ)+1) := by positivity
  exact ⟨le_max_left _ _,max_lt (by linarith only [width_cutoff])
    (by linarith only [h,(center_bounds s).2])⟩

lemma high_bounds (s : ℝ) (n : ℕ) : cutoff (-2) < high s n ∧ high s n ≤ cutoff 2 := by
  have h : 0 < 10^90/((n:ℝ)+1) := by positivity
  exact ⟨lt_min (by linarith only [width_cutoff])
    (by linarith only [h,(center_bounds s).1]),min_le_left _ _⟩

lemma big_X (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hh : 2 ≤ h) : (previous (K^2) h:ℝ)+1 ≤ X h := by
  obtain ⟨_,hr,_,he,_⟩ := grid_facts hk hm h hh
  unfold residual at he
  unfold X
  linarith only [he, (shift_range hk hm).1,mul_pos (sq_pos_of_pos hk) hr,
    mul_le_mul_of_nonneg_right (scale_bounds hk hm).1 (Nat.cast_nonneg (α := ℝ) (previous (K^2) h)),
    Nat.cast_nonneg (α := ℝ) (previous (K^2) h)]

end
end HeightSwitch.Root
