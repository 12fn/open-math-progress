import Ablock
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction

lemma level_prev {R : ℕ} (hR : 1 ≤ R) :
    levelR R = levelR (R-1)^16 := by
  unfold levelR
  rw [← pow_mul,show 4*(R+1) = 4*(R-1+1)+4 by omega,pow_add]
  rfl

lemma block_lower {R : ℕ} (hR : 1 ≤ R) : 2 * levelR R ≤ sizeR (R-1) := by
  have h := level_ge R
  refine (Nat.mul_le_mul_right _ h).trans ?_
  rw [← sq,level_prev hR,← pow_mul,sizeR]
  exact Nat.pow_le_pow_right (by have := level_ge (R-1); omega) (by unfold exponentR; omega)

lemma block_log {R Y : ℕ} (hr : 1 ≤ R) (hY : sizeR (R-1) ≤ Y) :
    (R:ℝ) * Real.log ((levelR R ^ 1000:ℕ):ℝ) ≤ 16 * Real.log Y := by
  have hv := level_ge R
  have hx : 0 < sizeR (R-1) := by have := block_lower hr; omega
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.log_le_log
    (by positivity) (by exact_mod_cast hY : (sizeR (R-1):ℝ) ≤ Y)) (by norm_num : (0:ℝ) ≤ 16))
  rw [(log_sizes _).2,level_prev hr,Nat.cast_pow,Nat.cast_pow,Real.log_pow,Real.log_pow]
  unfold exponentR
  rw [Nat.sub_add_cancel hr]
  push_cast
  exact le_of_eq (by ring)

lemma scale_poly {C : ℝ} (hc : 0 < C) : ∀ᶠ R : ℕ in atTop,
    C*(R:ℝ)^2 ≤ Real.log (sizeR R) := by
  filter_upwards [size_tendsto.eventually (W_eventual 2 hc)] with R h
  have he : (R:ℝ) ≤ W (sizeR R) := le_trans (by exact_mod_cast
    (show R ≤ exponentR R by unfold exponentR; omega)) (exponent_le_W R)
  exact le_trans (by gcongr) h

lemma light_simple (s : ℕ → ℕ → Finset ℕ)
    (h : ∀ᶠ R : ℕ in atTop, ∀ Y, sizeR (R-1) ≤ Y → Y ≤ sizeR R →
      ((s R Y).card:ℝ) ≤ (Y:ℝ) / Real.log (sizeR R)^2) : Light s := by
  intro C hc
  filter_upwards [h,scale_poly hc,log_size_top.eventually (eventually_ge_atTop 1)] with
    R hh hr hl Y hY hy
  have ht : 0 < Real.log (sizeR R) := by linarith
  have h' := (le_div_iff₀ (by positivity)).mp (hh Y hY hy)
  rw [mul_comm] at h'
  refine le_trans ?_ h'
  rw [sq (Real.log _)]
  gcongr

set_option maxRecDepth 4096 in
lemma smooth_light : Light fun R Y => smoothSet Y (levelR R ^ 1000) := by
  apply light_simple
  let C := Real.exp (2*500 * Real.exp 500) * Real.exp 4
  filter_upwards [loglog_upper, log_size_top.eventually (eventually_ge_atTop (2*C)),
    log_size_top.eventually (eventually_ge_atTop 1),eventually_ge_atTop 1] with R hu hc h1 hr Y hY hy
  let Z := levelR R ^ 1000
  let X := sizeR R
  have hv := level_ge R
  have hz : 2 ≤ Z := hv.trans (Nat.le_self_pow (by decide) _)
  have hx : 1 ≤ Y := by have := block_lower hr; omega
  have he := block_log hr hY
  have h500 : 500 ≤ Real.log Z := by
    have h := Real.log_le_log (by norm_num : (0:ℝ) < 2) (by exact_mod_cast hv : (2:ℝ) ≤ levelR R)
    unfold Z; rw [Nat.cast_pow,Real.log_pow]; norm_num; linarith [Real.log_two_gt_d9]
  let t := 500 / Real.log Z
  have ht : t ≤ 1 := (div_le_one (by linarith : 0 < Real.log Z)).mpr h500
  have htZ : t * Real.log Z = 500 := div_mul_cancel₀ _ (by linarith)
  have hx0 : 0 < Real.log X := by change 0 < Real.log (sizeR R); linarith
  have htX : Real.log X ^ 4 ≤ Real.exp (t * Real.log Y) := by
    apply (Real.log_le_iff_le_exp (by positivity)).mp
    rw [Real.log_pow]
    norm_num
    change Real.log (Real.log X) ≤ _ at hu
    change (R:ℝ) * Real.log Z ≤ _ at he
    have ht0 := pos_of_mul_pos_left (by linarith : 0 < t*Real.log Z) (by linarith)
    have he' := mul_le_mul_of_nonneg_left he ht0.le
    rw [mul_left_comm,htZ] at he'
    linarith [Nat.cast_nonneg (α:=ℝ) R]
  have hxZ : Real.log Z ≤ Real.log X := by
    apply Real.log_le_log (by positivity)
    exact_mod_cast (show Z ≤ X from Nat.pow_le_pow_right (by omega : 0 < levelR R)
      (by unfold exponentR; omega : 1000 ≤ exponentR R))
  have hm : C * (1 + Real.log Z) ≤ (Real.log X)^2 := by
    change 2*C ≤ Real.log X at hc
    have : 0 ≤ C := by unfold C; positivity
    nlinarith
  refine (smooth_estimate (by norm_num : (0:ℝ) < 500) hx hz ht htZ).trans ?_
  rw [← mul_assoc (Real.exp _) (Real.exp 4)]
  exact smooth_numeric (Nat.cast_nonneg Y) hx0 htX hm
    (mul_nonneg (by positivity) (by linarith))

lemma W_mono {x y : ℕ} (hx : 1 ≤ x) (hy : x ≤ y) : W x ≤ W y := by
  have hl : 0 ≤ Real.log x := Real.log_nonneg (by exact_mod_cast hx)
  unfold W
  gcongr

lemma divs_mono {X Y m : ℕ} (hy : Y ≤ X) : divs Y m ⊆ divs X m := by
  intro g hg
  obtain ⟨hd,hh⟩ := mem_filter.mp hg
  exact mem_filter.mpr ⟨hd,hh.trans hy⟩

lemma fewMass_mono {X Y V R l : ℕ} (hy : Y ≤ X) :
    fewMass Y V R l ≤ fewMass X V R l := by
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
  exact filter_subset_filter _ (Icc_subset_Icc le_rfl (Nat.div_le_div_right hy))

#print axioms smooth_light
