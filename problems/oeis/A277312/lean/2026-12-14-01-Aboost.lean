import Asharp
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction

noncomputable def raiseBy (R : ℕ) := ⌊(R:ℝ)/(1000 * Real.log R)⌋₊
noncomputable def boost (R : ℕ) := levelR R ^ raiseBy R
noncomputable def roughCut (R : ℕ) := boost R ^ 1000

structure High (R : ℕ) : Prop where
  hr : 4 ≤ R
  hl : 1 ≤ Real.log R
  h1 : 1 ≤ raiseBy R
  h2 : 1000 * Real.log R * raiseBy R ≤ R
  h3 : (R:ℝ) ≤ 2000 * Real.log R * raiseBy R
  hu : Real.log (sizeR R) ≤ 2^(5*R)

lemma high_top : ∀ᶠ R : ℕ in atTop, High R := by
  filter_upwards [eventually_ge_atTop 4,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1),
    log_error (c := 1/200) (by norm_num) 0,log_size_upper] with R hr hl hb hu
  change 1 ≤ Real.log R at hl
  have hd : (0:ℝ) < 1000*Real.log R := by linarith
  have h1 : 1 ≤ raiseBy R := Nat.floor_pos.mpr ((le_div_iff₀ hd).mpr (by linarith))
  have h2 := (le_div_iff₀ hd).mp (Nat.floor_le (by positivity :
    0 ≤ (R:ℝ)/(1000 * Real.log R)))
  have h3 := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one ((R:ℝ)/(1000 * Real.log R)))
  unfold raiseBy at *
  exact ⟨hr,hl,h1,by unfold raiseBy; linarith,by unfold raiseBy; linarith,hu⟩

lemma High.hV {R : ℕ} (h : High R) : levelR R ≤ boost R :=
  Nat.le_self_pow (by have := h.h1; omega) _

lemma High.hZ {R : ℕ} (h : High R) : 2 ≤ roughCut R :=
  (level_ge R).trans (h.hV.trans (Nat.le_self_pow (by decide) _))

lemma High.logZ {R : ℕ} (h : High R) : 0 < Real.log (roughCut R) :=
  Real.log_pos (by exact_mod_cast h.hZ : (1:ℝ) < roughCut R)

lemma High.z_le {R : ℕ} (h : High R) : raiseBy R ≤ R := by
  have hh : (raiseBy R:ℝ) ≤ R := by
    nlinarith [h.hl,h.h2,Nat.cast_nonneg (α:=ℝ) (raiseBy R)]
  exact_mod_cast hh

lemma High.log_ratio {R : ℕ} (h : High R) :
    Real.log (sizeR R) ≤ (4000000 * Real.log R) * Real.log (boost R) := by
  have hV := Real.log_pos (by exact_mod_cast level_ge R : (1:ℝ) < levelR R)
  rw [(log_sizes R).2,boost,Nat.cast_pow,Real.log_pow,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hV.le
  unfold exponentR; push_cast
  linarith [h.h3,show (4:ℝ) ≤ R by exact_mod_cast h.hr]

lemma High.p_gt {R p : ℕ} (h : High R) (he : scale p = R) : boost R < p := by
  have hr := h.hr
  have hx : 2 * boost R ≤ sizeR (R-1) := by
    refine (Nat.mul_le_mul_right _ (level_ge R)).trans ?_
    rw [boost,← pow_succ',level_prev (show 1 ≤ R by omega),← pow_mul,sizeR]
    exact Nat.pow_le_pow_right (by have := level_ge (R-1); omega) (by
      have := h.z_le; unfold exponentR; omega)
  have := scale_lt he (by omega)
  omega

lemma High.large_m {R p m q : ℕ} (h : High R) (he : scale p = R)
    (hp : 0 < p) (hm : 0 < m) (hpk : p < m*q) (hq : q ≤ roughCut R) :
    20 * Real.log R * Real.log (roughCut R) ≤ Real.log m := by
  have hr := h.hr
  have h1 := block_log (show 1 ≤ R by omega) (scale_lt he (by omega)).le
  have h2 : Real.log ((2*p:ℕ):ℝ) ≤ Real.log m + 2*Real.log (roughCut R) := by
    have hZ := h.hZ
    have hu : 2*p ≤ m*(roughCut R)^2 :=
      (Nat.mul_le_mul_left 2 (hpk.le.trans (Nat.mul_le_mul_left _ hq))).trans
        ((Nat.mul_le_mul_right _ hZ).trans (le_of_eq (by ring)))
    refine le_trans (Real.log_le_log (by positivity : 0 < ((2*p:ℕ):ℝ))
      (by exact_mod_cast hu : ((2*p:ℕ):ℝ) ≤ (m:ℝ)*(roughCut R:ℝ)^2)) ?_
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow]
    norm_num
  have h3 : Real.log (roughCut R) =
      (raiseBy R:ℝ) * Real.log ((levelR R ^ 1000:ℕ):ℝ) := by
    unfold roughCut boost; rw [← pow_mul,mul_comm,pow_mul,Nat.cast_pow,Real.log_pow]
  have h4 : 0 ≤ Real.log ((levelR R ^ 1000:ℕ):ℝ) := log_nat_nonneg _
  have h5 := mul_le_mul_of_nonneg_right h.h2 h4
  have h6 := mul_le_mul_of_nonneg_right h.hl h.logZ.le
  rw [h3] at h2 h6 ⊢
  linarith only [h1,h2,h5,h6,h4,h.logZ,h3,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) R) h4]

#print axioms High.large_m
