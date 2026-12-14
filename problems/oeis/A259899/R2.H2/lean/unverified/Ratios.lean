import Edge
namespace HeightSwitch.Discrete
open Real Bounds Endpoints OMA.S_oeis_a259899

def V (n h : ℕ) : ℚ :=
  (2*(n:ℚ)+3)*(n+2)*signTest n h / ((2*(n:ℚ)+5)*fastB (n+2) 0)

def Cross (h n : ℕ) : Prop :=
  h < n ∧ 0 ≤ signTest n h ∧ signTest (n+1) h < 0

def J (h n : ℕ) : ℚ := n + V n h/(V n h-V (n+1) h)

noncomputable section
def x (s : ℝ) (h : ℕ) := (X h-shiftQ s)/s
def c (s : ℝ) := -curvature s * s

lemma sign_cast {h : ℕ} (n : ℕ) (hh : 1 ≤ h) (hn : h < n) :
    (signTest n h:ℝ) = ((2*n+1:ℝ)*(2*n+2))*
      ((dyckHeightCount n h:ℝ)-dyckHeightCount n (h+1)) := by
  obtain _|h := h
  · omega
  rw [signTest, Nat.add_sub_cancel, Int.cast_add, Int.cast_sub, Int.cast_mul,
    Int.cast_ofNat, strip_eq, strip_eq, strip_eq, W_return (h+1), W_return h,
    Nat.cast_add, Nat.cast_add, count_E _ h (by omega), count_E _ (h+1) hn]
  ring

lemma V_cast {h n : ℕ} (hh : 1 ≤ h) (hn : h < n) :
    (V n h : ℝ) = width n * comparison n h := by
  have hb := B_pos (n+2)
  unfold V
  push_cast
  rw [fastB_cast,sign_cast n hh hn,comparison,normFactor,width]
  norm_num
  field_simp
  ring

lemma V_sign {h n : ℕ} (hh : 1 ≤ h) (hn : h < n) :
    (V n h : ℝ) < 0 ↔ signTest n h < 0 := by
  rw [V_cast hh hn,← mul_zero (width n),mul_lt_mul_iff_right₀ (width_pos _),comparison_sign,sign_exact n h hh hn]

variable {K : ℝ} {h n : ℕ}

lemma c_pos (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) : 1/2 ≤ c (K^2) := by
  obtain ⟨hl,hu⟩ := scale_bounds hk hm
  have hc := (slope_scale_bound (precise_scale hk hm).1 (precise_scale hk hm).2).1
  rw [slopeScale,le_div_iff₀ (exp_pos _)] at hc
  have h₁ := pow_le_pow_left₀ (exp_pos _).le exp_one_lt_three.le 3
  rw [← exp_nat_mul] at h₁
  norm_num at h₁
  have he : 1/27 ≤ exp (-(K^2)) := by
    rw [exp_neg,inv_eq_one_div]
    exact one_div_le_one_div_of_le (exp_pos _) ((exp_le_exp.mpr hu).trans h₁)
  unfold c
  nlinarith

lemma V_approx (hk : 0 < K) (_hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hh : 1 ≤ h) (hn : h < n)
    (hw : Sharp (K^2) (width n) (h+2)) (had : |adjustment (K^2) n h| ≤ 1101) :
    |(V n h:ℝ) - c (K^2) * (x (K^2) h-n)| ≤ 4404 / X h := by
  have hp := width_pos n
  have hs := sq_pos_of_pos hk
  have he : exp (-(K^2)) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr hs.le)
  have eq : (V n h:ℝ) - c (K^2) * (x (K^2) h-n) =
      adjustment (K^2) n h * exp (-(K^2)) / width n := by
    rw [V_cast hh hn,adjustment,observed,slopeScale,scaled,normalizeAt,c,x,residual,X]
    field_simp
    ring
  rw [eq,abs_div,abs_of_pos hp,abs_mul,abs_of_pos (exp_pos _)]
  refine (div_le_div_of_nonneg_right (mul_le_mul had he (exp_pos _).le (by norm_num)) hp.le).trans ?_
  rw [div_le_div_iff₀ hp (Xpos _)]
  have hu : X h ≤ 4*width n := hw.toWindow.square.2.1
  linarith only [hu]

lemma second_prev {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {n h : ℕ} (hh : 100 < h) (hn : h < n) (hb : n+2 = boundary (K^2) (shiftQ (K^2)) h) :
    Sharp (K^2) (width n) (h+2) ∧ |adjustment (K^2) n h| ≤ 1101 := by
  have hp := sq_pos_of_pos hk
  have hs := precise_scale hk hm
  have hq := shift_range hk hm
  have hh' : 103 ≤ (h:ℝ)+2 := by exact_mod_cast (by omega : 103 ≤ h+2)
  have hs' : 2.6 ≤ K^2 ∧ K^2 ≤ 2.7 := by
    unfold sLo sHi at hs
    constructor <;> linarith
  have ha := straddle (q := shiftQ (K^2)) hp h (by omega)
  rw [← hb] at ha
  push_cast at ha
  have hn' : 3800 ≤ width n := by
    unfold width
    nlinarith [pow_le_pow_left₀ (by norm_num) hh' 2]
  have hw : Sharp (K^2) (width n) (h+2) := by
    refine ⟨⟨by linarith,by linarith,by linarith,by positivity,?_⟩,hs.1,hs.2,hn',hh'⟩
    rw [abs_le,width]
    constructor <;> linarith
  obtain ⟨hv,hl,hr⟩ := extra_certificate
  have hR : 2.6 ≤ residual (K^2) n h ∧ residual (K^2) n h ≤ 5.4 := by
    unfold residual
    constructor <;> linarith
  have hf := head_fits hw (w_fits hk hm n h 54000 (by rw [abs_le]; norm_num; constructor <;> linarith)) hv
  have hc := fit_bounds (p := 1) (l := -1100) (u := 1100) hf (by decide)
    (by rw [one_mul]; exact hl) (by rw [one_mul]; exact hr)
  norm_num at hc
  have he := abs_le.mp (effective_tail hk hm (by omega) hn hw)
  refine ⟨hw,abs_le.mpr ?_⟩
  constructor <;> linarith only [he,hc]

lemma cross_exists (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hh : 100 < h) : ∃ n, Cross h n := by
  let b := boundary (K^2) (shiftQ (K^2)) h
  have ht : h+2 < b := by
    have hp := sq_pos_of_pos hk
    have he : ¬ b ≤ h+2 := by
      rw [show b = _ from rfl, boundary_le hp]
      push_cast
      have hi : (100:ℝ) < h := by exact_mod_cast hh
      nlinarith [(shift_range hk hm).2,mul_le_mul_of_nonneg_right (scale_bounds hk hm).2
        (by positivity : 0 ≤ (h:ℝ)+2)]
    omega
  have win : signTest b h < 0 :=
    (sign_exact b h (by omega) (by omega)).mpr (all_timely hk hm h (by omega))
  have loss : 0 ≤ signTest (b-2) h := by
    rw [← not_lt,sign_exact _ _ (by omega) (by omega),not_lt]
    exact two_before hk hm hh (by omega) (show b-2+2 = b by omega)
  rcases lt_or_ge (signTest (b-1) h) 0 with h'|h'
  · exact ⟨b-2,by omega,loss,by rw [show b-2+1=b-1 by omega]; exact h'⟩
  · exact ⟨b-1,by omega,h',by rw [show b-1+1=b by omega]; exact win⟩

lemma cross_region (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hh : 100 < h) (hc : Cross h n) : SwitchRow (K^2) (n+1) h := by
  obtain ⟨hn,hl,hr⟩ := hc
  rw [← not_lt,sign_exact _ _ (by omega) hn] at hl
  rw [sign_exact _ _ (by omega) (by omega)] at hr
  have h₁ := mt (column_bounds hk hm n h (by omega) hn).1 hl
  have h₂ := mt (column_bounds hk hm (n+1) h (by omega) (by omega)).2 hr.not_ge
  unfold SwitchRow
  omega

lemma cross_coarse (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hh : 100 < h) (hc : Cross h n) :
    |x (K^2) h - ((n:ℝ)+1)| ≤ 1 := by
  have hs := sq_pos_of_pos hk
  have he := cross_region hk hm hh hc
  obtain ⟨hl,hu⟩ := straddle (q := shiftQ (K^2)) hs h (by unfold SwitchRow at he; omega)
  rw [abs_le,x,X,le_sub_iff_add_le,sub_le_iff_le_add,le_div_iff₀ hs,div_le_iff₀ hs]
  rcases he with h'|h' <;> rw [← h'] at hl hu <;> push_cast at hl hu <;>
    constructor <;> linarith

lemma cross_est (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hh : 100 < h) (hc : Cross h n) {t : ℕ} (ht : t = n ∨ t = n+1) :
    |(V t h:ℝ) - c (K^2)*(x (K^2) h-t)| ≤ 4404 / X h := by
  have he := cross_region hk hm hh hc
  have hn := hc.1
  have ht' : h < t := by omega
  by_cases hb : SwitchRow (K^2) t h
  · obtain ⟨hw,hr⟩ := switch_estimates hk hm hh hb
    exact V_approx hk hm (by omega) ht' hw
      (((adjustment_bounds hk hm (by omega) ht' hw).2.2 hr).trans (by norm_num))
  · obtain ⟨hw,hd⟩ := second_prev hk hm hh ht' (by unfold SwitchRow at *; omega)
    exact V_approx hk hm (by omega) ht' hw hd
