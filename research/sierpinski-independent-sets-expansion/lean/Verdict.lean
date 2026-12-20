import Scalar
noncomputable section
namespace Gasket
open Real Filter Topology

/-- Five terms, with free last coefficient. -/
def formula (q : ℝ) (n : ℕ) :=
  (leading n + (1/2 - log 2) - 5/12 * t n + q * (t n)^2) / (n:ℝ)^2

def Represents (z : ℕ → ℝ) := ∀ n, 3 ≤ n → ∃ G : Model n, z n = G.entropy

lemma delta_lim (C : ℝ) : Tendsto (fun n : ℕ => (n:ℝ)*δ C n) atTop (𝓝 0) := by
  have h := t_lim.const_mul ((C+4)^2)
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  unfold δ
  linear_combination -((C+4)^2*t n) * nt hn

lemma scalar_lim {A : ℝ} (hs : scalar A) :
    Tendsto (fun n : ℕ => (n:ℝ)*(2*log (invCount n)-approxI n)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  have h := t_lim.const_mul A
  rw [mul_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun n => abs_nonneg _) ?_ h
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [Function.comp_apply, abs_mul, abs_of_pos (by positivity : 0 < (n:ℝ))]
  refine (mul_le_mul_of_nonneg_left (hs n hn) (by positivity)).trans (le_of_eq ?_)
  linear_combination (A*t n) * nt hn

lemma junction_lim {z : ℕ → ℝ} (hz : Represents z) {C : ℝ} (hc : 0 ≤ C)
    (hr : RatioEstimate C) :
    Tendsto (fun n : ℕ => (n:ℝ)*((n:ℝ)^2*z n-base n (r n))) atTop (𝓝 1) := by
  have h₁ := quad_lim.sub ((delta_lim C).mul_const cost)
  have h₂ := quad_lim.add (((delta_lim C).const_mul 3).mul_const cost)
  norm_num at h₁ h₂
  have pair : ∀ᶠ n : ℕ in atTop,
      n * quad n (r n) 0 ((t n)^2/2) - n*δ C n*cost ≤
        (n:ℝ)*((n:ℝ)^2*z n-base n (r n)) ∧
      (n:ℝ)*((n:ℝ)^2*z n-base n (r n)) ≤
        n * quad n (r n) 0 ((t n)^2/2) + 3*(n*δ C n)*cost := by
    filter_upwards [eventually_ge_atTop (3:ℕ)] with n hn
    obtain ⟨G, he⟩ := hz n hn
    have hn' : 0 < n := by omega
    have h := G.squeeze (r_pos hn')
    have hl := estimates hc hr hn'
    rw [he]
    constructor
    · have b := (add_le_add_right hl.1 (base n (r n))).trans h.1
      linarith [mul_le_mul_of_nonneg_left b (show 0 ≤ (n:ℝ) by positivity)]
    · have b := h.2.trans (add_le_add_right hl.2 (base n (r n)))
      linarith [mul_le_mul_of_nonneg_left b (show 0 ≤ (n:ℝ) by positivity)]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ h₂
    (pair.mono fun _ a => a.1) (pair.mono fun _ a => a.2)

theorem residual {z : ℕ → ℝ} (hz : Represents z) {A : ℝ} (ha : 0 ≤ A)
    (hs : scalar A) (q : ℝ) :
    Tendsto (fun n : ℕ => (n:ℝ)^3 * (z n - formula q n)) atTop (𝓝 (17/24-q)) := by
  have h := (((scalar_lim hs).add odds_lim).add
    (junction_lim hz (by positivity) (ratio ha hs))).add_const (-7/24-q)
  rw [show (0:ℝ)+0+1+(-7/24-q)=17/24-q by ring] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  unfold approxI base formula
  rw [mul_sub ((n:ℝ)^3), show (n:ℝ)^3 = n * (n:ℝ)^2 by ring, mul_assoc,
      mul_assoc, mul_div_cancel₀ _ (by positivity)]
  linear_combination (7/24+q) * nt hn

lemma printed_grows :
    Tendsto (fun n : ℕ => (n:ℝ)^3 * formula (17/48) n) atTop atTop := by
  have hu : Tendsto (fun n : ℕ => log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine tendsto_atTop_mono' _ ?_ (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hu.eventually (eventually_ge_atTop 4), eventually_ge_atTop (1:ℕ)] with n hn he
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast he
  have hl : 3 ≤ (n:ℝ)*(log n-1) := by nlinarith
  have hb : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  unfold formula leading
  rw [show (n:ℝ)^3 = n * (n:ℝ)^2 by ring, mul_assoc, mul_div_cancel₀ _ (by positivity)]
  exact le_mul_of_one_le_right (by positivity)
    (by linarith [small_t he, sqrt_nonneg (n:ℝ), sq_nonneg (t n)])

theorem verdict {z : ℕ → ℝ} (hz : Represents z) {A : ℝ} (ha : 0 ≤ A)
    (hs : scalar A) :
    Tendsto (fun n : ℕ => (n:ℝ)^3 * (z n-formula (17/24) n)) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => (n:ℝ)^3 * (z n-formula (17/48) n)) atTop (𝓝 (17/48)) ∧
    Tendsto (fun n => z n / formula (17/48) n) atTop (𝓝 1) := by
  have h := residual hz ha hs (17/48)
  rw [show (17/24:ℝ)-17/48=17/48 by norm_num] at h
  refine ⟨by simpa using residual hz ha hs (17/24), h, ?_⟩
  have ht := (h.div_atTop printed_grows).add_const 1
  rw [zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [printed_grows.eventually (eventually_gt_atTop 0)] with n hn
  have hq := (mul_ne_zero_iff.mp hn.ne')
  rw [mul_div_mul_left _ _ hq.1]
  field_simp [hq.2]
  ring

end Gasket
#print axioms Gasket.verdict
