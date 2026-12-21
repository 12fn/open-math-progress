import Taylor

/-! A quantitative two-sided bound for the peak in one complex chart. -/
noncomputable section
namespace HyperPeak
open scoped RealInnerProductSpace ComplexConjugate
set_option maxHeartbeats 800000

private theorem quadratic {a b t r n s : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hr : 0 ≤ r) (hn : 0 < n)
    (ht : 0 ≤ t) (hu : 2*t ≤ a^2)
    (hs : 0 ≤ s) (h : s ≤ n*(2*a*b*r - (a^2-t)*r^2)) :
    r ≤ 4*b/a ∧ s - n*b^2 ≤ 2*n*b^2*t/a^2 := by
  have hd : 0 < a^2-t := by nlinarith
  constructor
  · by_cases hh : r = 0
    · rw [hh]; positivity
    have hr' : 0 < r := hr.lt_of_ne (Ne.symm hh)
    have hi := nonneg_of_mul_nonneg_right (hs.trans h) hn
    rw [le_div_iff₀ ha]
    apply le_of_mul_le_mul_left _ (mul_pos ha hr')
    linarith [mul_le_mul_of_nonneg_right hu (sq_nonneg r)]
  · have hx : s*(a^2-t) ≤ n*a^2*b^2 := by
      refine (mul_le_mul_of_nonneg_right h hd.le).trans ?_
      linarith [mul_nonneg hn.le (sq_nonneg ((a^2-t)*r - a*b))]
    rw [le_div_iff₀ (by positivity : 0 < a^2)]
    apply le_of_mul_le_mul_left _ hd
    linarith [mul_le_mul_of_nonneg_right hx (sq_nonneg a),
      mul_nonneg (show 0 ≤ n*b^2*t by positivity) (sub_nonneg.mpr hu)]

private theorem reciprocal (n : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    1 - n*r ≤ 1 / (1+r)^n := by
  have hp : 0 < 1+r := by positivity
  have ht : -r ≤ -r/(1+r) := by
    rw [le_div_iff₀ hp]; nlinarith [sq_nonneg r]
  have h2 : -2 ≤ -r/(1+r) := by rw [le_div_iff₀ hp]; linarith
  rw [← one_div_pow, show 1 / (1+r) = 1 + -r/(1+r) by field_simp; ring]
  refine le_trans ?_ (one_add_mul_le_pow h2 n)
  linarith [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) n)]

private theorem lowerTrial {u v t p s : ℝ} {n : ℕ}
    (hu : 0 < u) (hv : 0 ≤ v) (ht : 2*n*v ≤ t) (hd : 2*t ≤ u)
    (hp : 0 ≤ p) (hl : u + 2*n*v - n*t*(v/u) ≤ p)
    (hs : p / (1+v/u)^n ≤ s) :
    -(2*n*v*t/u) ≤ s - u - n*v := by
  have hu' : 0 ≤ 1 - (n:ℝ)*(v/u) := by
    rw [← mul_div_assoc]
    exact sub_nonneg.mpr ((div_le_iff₀ hu).mpr (by nlinarith))
  have hi : (1-(n:ℝ)*(v/u))*(u+2*n*v-n*t*(v/u)) ≤ s := by
    refine (mul_le_mul_of_nonneg_left hl hu').trans ?_
    refine (mul_le_mul_of_nonneg_right (reciprocal n _ (by positivity : 0 ≤ v/u)) hp).trans ?_
    rwa [one_div, inv_mul_eq_div]
  have ht' : 0 ≤ t := le_trans (by positivity) ht
  have h1 := mul_nonneg (show 0 ≤ (n:ℝ)*v/u by positivity) (sub_nonneg.mpr ht)
  have h2 := mul_nonneg (show 0 ≤ (n:ℝ)*v/u by positivity)
    (show 0 ≤ (n:ℝ)*t*(v/u) by positivity)
  have e : (n:ℝ)*(v/u)*u = n*v := by field_simp
  simp only [div_eq_mul_inv] at hi h1 h2 e ⊢
  linarith

def score (P : ℂ → ℂ) (n : ℕ) (z : ℂ) : ℝ := ‖P z‖^2 / (1+‖z‖^2)^n

private lemma direction (a b : ℂ) (ha : 0 < ‖a‖) :
    ⟪a, b * conj (b/a)⟫ = ‖b‖^2 := by
  have hn : a ≠ 0 := norm_pos_iff.mp ha
  rw [real_inner_eq_re_inner ℂ, RCLike.inner_apply, map_div₀, mul_assoc,
    div_mul_cancel₀ _ ((map_ne_zero _).mpr hn), Complex.mul_conj']
  change ((‖b‖:ℂ)^2).re = _
  rw [← Complex.ofReal_pow, Complex.ofReal_re]


/-- Quantitative form of (6) and (7). Here Q is P', W is P'', B is
the derivative divided by n. The estimate applies to any disk maximizer. -/
theorem peakBound {P Q W : ℂ → ℂ} {n : ℕ} {B y : ℂ} {R T : ℝ}
    (hn : 0 < n) (ha : 0 < ‖P 0‖) (hb : Q 0 = (n:ℂ)*B)
    (hr : ‖B‖ / ‖P 0‖ ≤ R) (ht : 2*n*‖B‖^2 ≤ T) (hu : 2*T ≤ ‖P 0‖^2)
    (hP : ∀ w : ℂ, ‖w‖ ≤ R → HasDerivAt P (Q w) w)
    (hQ : ∀ w : ℂ, ‖w‖ ≤ R → HasDerivAt Q (W w) w)
    (hk : ∀ w : ℂ, ‖w‖ ≤ R → ‖P w‖ * ‖W w‖ + ‖Q w‖ ^ 2 ≤ n*T)
    (hy : ‖y‖ ≤ R) (hm : ∀ z : ℂ, ‖z‖ ≤ R → score P n z ≤ score P n y) :
    ‖y‖ ≤ 4*‖B‖ / ‖P 0‖ ∧
    |score P n y - ‖P 0‖^2 - n*‖B‖^2| ≤ 2*n*‖B‖^2*T/‖P 0‖^2 := by
  have hR := (norm_nonneg y).trans hy
  have hN : (0:ℝ) < n := by exact_mod_cast hn
  have ht' : 0 ≤ T := le_trans (by positivity) ht
  have h0 : 0 ≤ score P n y - ‖P 0‖^2 := by
    apply sub_nonneg.mpr
    simpa [score] using hm 0 (by simpa using hR)
  have hlin (z : ℂ) : ⟪P 0, Q 0*z⟫ = (n:ℝ)*⟪P 0, B*z⟫ := by
    rw [hb, mul_assoc, ← Complex.ofReal_natCast, ← Complex.real_smul, real_inner_smul_right]
  have hcap : score P n y - ‖P 0‖^2 ≤
      n*(2*‖P 0‖*‖B‖*‖y‖ - (‖P 0‖^2-T)*‖y‖^2) := by
    have hd : 1 + (n:ℝ)*‖y‖^2 ≤ (1+‖y‖^2)^n :=
      one_add_mul_le_pow (by nlinarith [sq_nonneg ‖y‖]) n
    have hs : score P n y * (1+‖y‖^2)^n = ‖P y‖^2 := by
      exact div_mul_cancel₀ _ (by positivity)
    have hi := (abs_le.mp (diskTaylor hP hQ hk hy)).2
    rw [hlin] at hi
    have hc := (le_abs_self _).trans (abs_real_inner_le_norm (P 0) (B*y))
    rw [norm_mul] at hc
    have hj : 1 ≤ (1+‖y‖^2)^n := le_trans (by nlinarith) hd
    linarith only [hi, hs, mul_le_mul_of_nonneg_left hc hN.le,
      mul_le_mul_of_nonneg_left hj h0, mul_le_mul_of_nonneg_left hd (sq_nonneg ‖P 0‖)]
  obtain ⟨r,up⟩ := quadratic ha (norm_nonneg B) (norm_nonneg y) hN ht' hu h0 hcap
  refine ⟨r, abs_le.mpr ⟨?_, up⟩⟩
  let z := conj (B/P 0)
  have hz : ‖z‖ = ‖B‖ / ‖P 0‖ := by unfold z; rw [Complex.norm_conj, norm_div]
  have hz' := hz.le.trans hr
  have hl := (abs_le.mp (diskTaylor hP hQ hk hz')).1
  have he : ⟪P 0, B*z⟫ = ‖B‖^2 := direction (P 0) B ha
  rw [hlin, he, hz, div_pow] at hl
  have hj := hm z hz'
  unfold score at hj
  rw [hz, div_pow] at hj
  exact lowerTrial (by positivity) (sq_nonneg ‖B‖) ht hu (sq_nonneg ‖P z‖) (by linarith) hj

end HyperPeak
