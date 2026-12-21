import Mathlib

/-! From grouped finite exponentials to the first correction on any
filter refining atTop, in particular along one arithmetic progression. -/
noncomputable section
namespace HyperPeak
open Filter Topology Finset
set_option maxHeartbeats 600000

/-- The sum with the coefficient at the largest candidate base isolated. -/
def expansion (l a : ℝ) (s : Finset ℝ) (b : ℝ → ℝ) (n : ℕ) : ℝ :=
  a*l^n + ∑ x ∈ s, b x*x^n

/-- A nonzero coefficient in the slope square gives the extra n factor. -/
def extent (l v : ℝ) (n : ℕ) : ℝ := if v = 0 then l^n else n*l^n

variable {s : Finset ℝ} {l : ℝ}

private lemma lowerTerms (hl : 0 < l) (hs : ∀ x ∈ s, 0 ≤ x ∧ x < l)
    (b : ℝ → ℝ) (k : ℕ) :
    Tendsto (fun n : ℕ => (n:ℝ)^k * (∑ x ∈ s, b x*x^n) / l^n) atTop (𝓝 0) := by
  have ht (x : ℝ) (hx : x ∈ s) :
      Tendsto (fun n : ℕ => b x * ((n:ℝ)^k * (x/l)^n)) atTop (𝓝 0) := by
    have hj := tendsto_pow_const_mul_const_pow_of_lt_one k
      (div_nonneg (hs x hx).1 hl.le) ((div_lt_one hl).mpr (hs x hx).2)
    simpa using hj.const_mul (b x)
  have h := tendsto_finsetSum (f := fun x (n : ℕ) => b x * ((n:ℝ)^k * (x/l)^n))
    (a := fun _ => (0:ℝ)) s ht
  rw [sum_const_zero] at h
  apply h.congr'
  filter_upwards with n
  rw [mul_sum, sum_div]
  apply sum_congr rfl
  intro x _
  rw [div_pow]
  ring

private lemma ordinary (hl : 0 < l) (hs : ∀ x ∈ s, 0 ≤ x ∧ x < l)
    (a : ℝ) (b : ℝ → ℝ) :
    Tendsto (fun n : ℕ => expansion l a s b n / l^n) atTop (𝓝 a) := by
  have h := (lowerTerms hl hs b 0).const_add a
  rw [add_zero] at h
  apply h.congr'
  filter_upwards with n
  simp [expansion, add_div, hl.ne']

private lemma extent_pos (hl : 0 < l) (v : ℝ) :
    ∀ᶠ n in atTop, 0 < extent l v n := by
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  unfold extent
  split <;> positivity

private lemma extent_zero (hl : 0 < l) (hu : l < 1) (v : ℝ) :
    Tendsto (extent l v) atTop (𝓝 0) := by
  unfold extent
  by_cases hv : v = 0
  · simpa only [if_pos hv] using tendsto_pow_atTop_nhds_zero_of_lt_one hl.le hu
  · simpa only [if_neg hv, pow_one] using tendsto_pow_const_mul_const_pow_of_lt_one 1 hl.le hu

private lemma parts (hl : 0 < l) (hs : ∀ x ∈ s, 0 ≤ x ∧ x < l)
    (u v : ℝ) (a b : ℝ → ℝ) :
    Tendsto (fun n => expansion l u s a n / extent l v n)
      atTop (𝓝 (if v = 0 then u else 0)) ∧
    Tendsto (fun n => n * expansion l v s b n / extent l v n) atTop (𝓝 v) := by
  by_cases hv : v = 0
  · exact ⟨by simpa [extent, hv] using ordinary hl hs u a,
      by simpa [extent, hv, expansion] using lowerTerms hl hs b 1⟩
  · constructor
    · have h := (ordinary hl hs u a).mul
        (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
      rw [mul_zero] at h
      rw [if_neg hv]
      apply h.congr'
      filter_upwards with n
      rw [extent, if_neg hv]
      ring
    · apply (ordinary hl hs v b).congr'
      filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
      have hp : 0 < (n:ℝ) := by positivity
      rw [extent, if_neg hv]
      field_simp

/-- A local squared peak p² differs from C²+U+nV by at most e n times nV.
U and V are the grouped expansions of the center correction and slope square.
The coefficient u or v may vanish, including an exact zero slope. -/
theorem leading {F : Filter ℕ} (hF : F ≤ atTop) {p e : ℕ → ℝ} {C u v : ℝ}
    {a b : ℝ → ℝ} (hc : 0 < C) (hl : 0 < l) (hu : l < 1)
    (hs : ∀ x ∈ s, 0 ≤ x ∧ x < l) (he : Tendsto e F (𝓝 0))
    (hp : ∀ᶠ n in F, 0 ≤ p n)
    (herr : ∀ᶠ n in F, |p n^2-C^2-expansion l u s a n-n*expansion l v s b n| ≤
      e n*(n*expansion l v s b n)) :
    Tendsto (fun n => (p n-C)/extent l v n) F (𝓝 ((if v = 0 then u else v)/(2*C))) := by
  obtain ⟨h₁,h₂⟩ := parts hl hs u v a b
  have hd := (extent_pos hl v).filter_mono hF
  have ha := h₁.mono_left hF
  have hb := h₂.mono_left hF
  have hz := he.mul hb
  rw [zero_mul] at hz
  have hr : Tendsto (fun n => (p n^2-C^2-expansion l u s a n-n*expansion l v s b n) /
      extent l v n) F (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero' (.of_forall (fun _ => abs_nonneg _)) ?_ hz
    filter_upwards [herr, hd] with n hn hn'
    rw [Function.comp_apply, abs_div, abs_of_pos hn', ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hn hn'.le
  have hsq : Tendsto (fun n => (p n^2-C^2)/extent l v n) F
      (𝓝 (if v = 0 then u else v)) := by
    have h := (hr.add ha).add hb
    rw [zero_add, show (if v = 0 then u else 0)+v = (if v = 0 then u else v)
      by split <;> simp_all only [add_zero, zero_add]] at h
    apply h.congr'
    filter_upwards with n
    ring
  have hconv : Tendsto (fun n => p n^2) F (𝓝 (C^2)) := by
    have h := (hsq.mul ((extent_zero hl hu v).mono_left hF)).add_const (C^2)
    rw [mul_zero, zero_add] at h
    apply h.congr'
    filter_upwards [hd] with n hn
    rw [div_mul_cancel₀ _ hn.ne', sub_add_cancel]
  have hc' : Tendsto p F (𝓝 C) := by
    have h := hconv.sqrt
    rw [Real.sqrt_sq hc.le] at h
    apply h.congr'
    filter_upwards [hp] with n hn using Real.sqrt_sq hn
  have hv := hc'.add_const C
  rw [← two_mul] at hv
  apply (hsq.div hv (by positivity)).congr'
  filter_upwards [hp, hd] with n hn hn'
  simp only [Pi.div_apply]
  have hpos : 0 < p n+C := by positivity
  field_simp
  ring

end HyperPeak
