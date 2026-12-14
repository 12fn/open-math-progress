import Criterion
namespace HeightSwitch.Discrete
open Real Bounds Endpoints OMA.S_oeis_a259899

def Close (h n : ℕ) : Prop :=
  Cross h n ∧ -(↑(n+1:ℕ)+(5:ℚ)/2)*V (n+1) h ≤ 1/10

variable {K : ℝ} {h n : ℕ}

lemma exp_scale (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    14.1 ≤ exp (K^2) ∧ exp (K^2) ≤ 15 := by
  obtain ⟨hl,hu⟩ := (exp_close_bounds (precise_scale hk hm).1 (precise_scale hk hm).2).1
  have he : exp (3*K^2) = exp (K^2)^3 := by simpa using exp_nat_mul (K^2) 3
  rw [he] at hl hu
  constructor
  · by_contra! h
    linarith only [hl,pow_le_pow_left₀ (exp_pos _).le h.le 3]
  · by_contra! h
    linarith only [hu,pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 15) h.le 3]

lemma close_iff (_hk : 0 < K) (_hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hh : 100 < h) (hc : Cross h n) :
    Close h n ↔ -exp (K^2)/10 ≤ observed (K^2) (n+1) h := by
  have hle := hc.1
  have he : observed (K^2) (n+1) h =
      width (n+1) * (V (n+1) h:ℝ) * exp (K^2) := by
    rw [observed,normalizeAt,exp_neg,V_cast (by omega) (by omega)]
    field_simp
  rw [Close,and_iff_right hc, ← Rat.cast_le (K := ℝ), he]
  push_cast
  unfold width
  rw [show -exp (K^2) / 10 = (-1/10)*exp (K^2) by ring,mul_le_mul_iff_left₀ (exp_pos _)]
  push_cast
  constructor <;> intro <;> linarith

lemma residual_eq (hk : 0 < K) (h p : ℕ) :
    residual (K^2) p h = K^2*(x (K^2) h-p) := by
  rw [residual,x,X]
  field_simp; ring

lemma win_negative (_hk : 0 < K) (hh : 100 < h) (hc : Cross h n) :
    observed (K^2) (n+1) h < 0 :=
  (observed_sign (K^2) _ _).mpr
    ((sign_exact _ _ (by omega) (by have := hc.1; omega)).mp hc.2.2)

lemma narrow (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hh : 1000 ≤ h) (hc : Cross h n)
    (hd : Close h n ∨ (n:ℝ)+1 < x (K^2) h) :
    -1.41 ≤ adjustment (K^2) (n+1) h ∧ adjustment (K^2) (n+1) h ≤ -0.39 := by
  have hn := hc.1
  have he := cross_region hk hm (by omega) hc
  obtain ⟨hw,hr⟩ := switch_estimates hk hm (by omega) he
  obtain ⟨hl,_,hu⟩ := adjustment_bounds hk hm (by omega) (by omega) hw
  apply hl
  have hs := (slope_scale_bound hw.smin hw.smax).1
  have hM : 250000 ≤ width (n+1) := by
    have hx : (1000:ℝ) ≤ h := by exact_mod_cast hh
    nlinarith [hw.toWindow.square.2.1]
  have ht : 2000000 ≤ slopeScale (K^2)*width (n+1) := by
    linarith only [mul_le_mul hs hM (by norm_num) (by linarith)]
  have hb := abs_le.mp (hu hr)
  have hv := win_negative hk (by omega) hc
  unfold adjustment scaled at hb
  rw [abs_le]
  constructor
  · rcases hd with hd|hd
    · have hf := (close_iff hk hm (by omega) hc).mp hd
      have hx : -1.5 ≤ observed (K^2) (n+1) h := by linarith only [hf,(exp_scale hk hm).2]
      by_contra! hneg
      linarith only [mul_le_mul_of_nonneg_left hneg.le (show 0 ≤ slopeScale (K^2)*width (n+1)
        by linarith),ht,hx,hb]
    · rw [residual_eq hk, Nat.cast_succ]
      linarith only [mul_nonneg (sq_nonneg K) (sub_nonneg.mpr hd.le)]
  · by_contra! hpos
    linarith only [mul_le_mul ht hpos.le (by norm_num) (by linarith),hb,hv]

lemma early_close (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hh : 1000 ≤ h) (hc : Cross h n) (he : (n:ℝ)+1 < x (K^2) h) : Close h n := by
  have hd := (narrow hk hm hh hc (.inr he)).1
  have hs := (slope_scale_bound (precise_scale hk hm).1 (precise_scale hk hm).2).1
  have hp : 0 ≤ scaled (K^2) (n+1) h := by
    rw [scaled,residual_eq hk,Nat.cast_succ]
    exact mul_nonneg (width_pos _).le (mul_nonneg (sq_nonneg K) (sub_nonneg.mpr he.le))
  apply (close_iff hk hm (by omega) hc).mpr
  unfold adjustment at hd
  linarith only [hd,mul_nonneg (show 0 ≤ slopeScale (K^2) by linarith) hp,(exp_scale hk hm).1]

lemma close_range (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hh : 1000 ≤ h) (hc : Close h n) :
    -0.14 / X h ≤ x (K^2) h - ((n:ℝ)+1) ∧ x (K^2) h - ((n:ℝ)+1) ≤ 0.18 / X h := by
  have hd := narrow hk hm hh hc.1 (.inl hc)
  have hv := win_negative hk (by omega) hc.1
  have hf := (close_iff hk hm (by omega) hc.1).mp hc
  have he := cross_region hk hm (by omega) hc.1
  obtain ⟨hw,hr⟩ := switch_estimates hk hm (by omega) he
  have hs := (slope_scale_bound hw.smin hw.smax).1
  have hx : X h ≤ K^2*width (n+1) := by
    have hq := (precise_shift hk hm).2
    have ht := hw.smin
    unfold sLo at ht
    unfold qHi at hq
    unfold residual at hr
    unfold width X
    linarith only [ht,hq,(abs_le.mp hr).2]
  have ha : 8*X h ≤ slopeScale (K^2)*(K^2*width (n+1)) :=
    mul_le_mul hs hx (Xpos h).le (by linarith)
  unfold adjustment scaled at hd
  rw [residual_eq hk, Nat.cast_succ] at hd
  rw [div_le_iff₀ (Xpos h), le_div_iff₀ (Xpos h)]
  constructor
  · by_contra! hbad
    have ht : x (K^2) h - ((n:ℝ)+1) ≤ 0 :=
      (neg_of_mul_neg_left (hbad.trans (by norm_num)) (Xpos h).le).le
    linarith only [hd,hf,(exp_scale hk hm).2,mul_le_mul_of_nonpos_right ha ht,hbad]
  · by_contra! hbad
    have ht : 0 ≤ x (K^2) h - ((n:ℝ)+1) :=
      (pos_of_mul_pos_left (lt_trans (by norm_num) hbad) (Xpos h).le).le
    linarith only [hd,hv,mul_le_mul_of_nonneg_right ha ht,hbad]
