import Mathlib

/-!
# The Hornich-Hlawka inequality for functions of the norm

For every real or complex inner product space and every function `f`, continuous on `[0, ∞)`, with
`f' ≥ 0`, `f'' ≤ 0`, `f''' ≥ 0` on `(0, ∞)`:

`f ‖x + y‖ + f ‖y + z‖ + f ‖z + x‖ + f 0 ≤ f ‖x‖ + f ‖y‖ + f ‖z‖ + f ‖x + y + z‖`.
-/

open Set Filter Topology

namespace HlawkaNorm

/-! ### Step 1: eight numbers -/

/-- The square of the positive part. -/
def pp (u : ℝ) : ℝ := max u 0 ^ 2

lemma pp_nonneg (u : ℝ) : 0 ≤ pp u := sq_nonneg _

lemma pp_of_nonpos {u : ℝ} (h : u ≤ 0) : pp u = 0 := by simp [pp, max_eq_right h]

lemma pp_of_nonneg {u : ℝ} (h : 0 ≤ u) : pp u = u ^ 2 := by simp [pp, max_eq_left h]

lemma pp_le_pp {u v : ℝ} (h : u ≤ v) : pp u ≤ pp v :=
  pow_le_pow_left₀ (le_max_right _ _) (max_le_max_right 0 h) 2

lemma pp_sub_pp_neg (u : ℝ) : pp u = u ^ 2 - pp (-u) := by
  rcases le_total u 0 with h | h
  · rw [pp_of_nonpos h, pp_of_nonneg (by linarith)]; ring
  · rw [pp_of_nonneg h, pp_of_nonpos (by linarith)]; ring

lemma convexOn_pp : ConvexOn ℝ univ pp :=
  ((convexOn_id convex_univ).sup (convexOn_const 0 convex_univ)).pow
    (fun _ _ => le_max_right _ _) 2

/-- The parts of a convex combination. -/
lemma pp_comb (u v l m : ℝ) (hl : 0 ≤ l) (hm : 0 ≤ m) (hlm : l + m = 1) :
    pp (l * u + m * v) ≤ l * pp u + m * pp v := by
  simpa using convexOn_pp.2 (mem_univ u) (mem_univ v) hl hm hlm

/-- Four numbers `a ≥ b ≥ c ≥ d` against `p ≥ q ≥ r` and `0`. -/
lemma core {a b c d p q r s : ℝ} (hd : 0 ≤ d) (hdc : d ≤ c) (hcb : c ≤ b) (hba : b ≤ a)
    (hr : 0 ≤ r) (hrq : r ≤ q) (hqp : q ≤ p) (T : r ≤ c + d)
    (E : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = p ^ 2 + q ^ 2 + r ^ 2) (H : p + q + r ≤ a + b + c + d)
    (hs : 0 ≤ s) :
    pp (s - a) + pp (s - b) + pp (s - c) + pp (s - d)
      ≤ pp (s - p) + pp (s - q) + pp (s - r) + s ^ 2 := by
  -- the claim for `s ≤ b`
  have left : ∀ s, 0 ≤ s → s ≤ b → pp (s - a) + pp (s - b) + pp (s - c) + pp (s - d)
      ≤ pp (s - p) + pp (s - q) + pp (s - r) + s ^ 2 := by
    intro s hs hsb
    rw [pp_of_nonpos (by linarith : s - a ≤ 0), pp_of_nonpos (by linarith : s - b ≤ 0)]
    have h1 := pp_nonneg (s - p)
    have h2 := pp_nonneg (s - q)
    have h3 := pp_nonneg (s - r)
    rcases le_total s c with h | h
    · rw [pp_of_nonpos (by linarith : s - c ≤ 0)]
      have : pp (s - d) ≤ pp s := pp_le_pp (by linarith)
      rw [pp_of_nonneg hs] at this
      linarith
    · rw [pp_of_nonneg (by linarith : 0 ≤ s - c), pp_of_nonneg (by linarith : 0 ≤ s - d)]
      rcases le_total s (c + d) with h' | h'
      · nlinarith [mul_nonneg (sub_nonneg.2 h) (by linarith : (0:ℝ) ≤ s - d)]
      · have : pp (s - c - d) ≤ pp (s - r) := pp_le_pp (by linarith)
        rw [pp_of_nonneg (by linarith : 0 ≤ s - c - d)] at this
        nlinarith [mul_nonneg hd (hd.trans hdc)]
  -- the claim for large `s`
  have right : ∀ s, 0 ≤ s → b ≤ s → q ≤ s → (p ≤ a ∨ p ≤ s) →
      pp (s - a) + pp (s - b) + pp (s - c) + pp (s - d)
        ≤ pp (s - p) + pp (s - q) + pp (s - r) + s ^ 2 := by
    intro s hs hb hq hp
    have h : pp (p - s) ≤ pp (a - s) := by
      rcases hp with hp | hp
      · exact pp_le_pp (by linarith)
      · rw [pp_of_nonpos (by linarith : p - s ≤ 0)]; exact pp_nonneg _
    rw [pp_sub_pp_neg (s - a), pp_sub_pp_neg (s - p), neg_sub, neg_sub,
      pp_of_nonneg (by linarith : 0 ≤ s - b), pp_of_nonneg (by linarith : 0 ≤ s - c),
      pp_of_nonneg (by linarith : 0 ≤ s - d), pp_of_nonneg (by linarith : 0 ≤ s - q),
      pp_of_nonneg (by linarith : 0 ≤ s - r)]
    nlinarith [mul_nonneg hs (sub_nonneg.2 H)]
  rcases le_total s b with hsb | hsb
  · exact left s hs hsb
  have hb : 0 ≤ b := by linarith
  rcases le_total p a with hpa | hpa
  · rcases le_total q s with hqs | hqs
    · exact right s hs hsb hqs (Or.inl hpa)
    · -- convex on `[b, q]`
      have hbq : b ≤ q := hsb.trans hqs
      obtain ⟨l, m, hl0, hm0, hlm, hsv⟩ : s ∈ segment ℝ b q := by
        rw [segment_eq_Icc hbq]; exact ⟨hsb, hqs⟩
      rw [smul_eq_mul, smul_eq_mul] at hsv
      have e1 := left b hb le_rfl
      have e2 := right q (by linarith) hbq le_rfl (Or.inl hpa)
      have k := pp_comb (r - b) (r - q) l m hl0 hm0 hlm
      rw [show l * (r - b) + m * (r - q) = r - s by rw [← hsv]; linear_combination r * hlm] at k
      rw [pp_of_nonpos (by linarith : b - a ≤ 0), pp_of_nonpos (by linarith : b - q ≤ 0),
        pp_of_nonpos (by linarith : b - p ≤ 0),
        pp_of_nonneg (by linarith : 0 ≤ b - b), pp_of_nonneg (by linarith : 0 ≤ b - c),
        pp_of_nonneg (by linarith : 0 ≤ b - d), pp_sub_pp_neg (b - r), neg_sub] at e1
      rw [pp_of_nonpos (by linarith : q - a ≤ 0), pp_of_nonpos (by linarith : q - p ≤ 0),
        pp_of_nonneg (by linarith : 0 ≤ q - q), pp_of_nonneg (by linarith : 0 ≤ q - b),
        pp_of_nonneg (by linarith : 0 ≤ q - c), pp_of_nonneg (by linarith : 0 ≤ q - d),
        pp_sub_pp_neg (q - r), neg_sub] at e2
      rw [pp_of_nonpos (by linarith : s - a ≤ 0), pp_of_nonpos (by linarith : s - p ≤ 0),
        pp_of_nonpos (by linarith : s - q ≤ 0),
        pp_of_nonneg (by linarith : 0 ≤ s - b), pp_of_nonneg (by linarith : 0 ≤ s - c),
        pp_of_nonneg (by linarith : 0 ≤ s - d), pp_sub_pp_neg (s - r), neg_sub]
      have e1' := mul_le_mul_of_nonneg_left e1 hl0
      have e2' := mul_le_mul_of_nonneg_left e2 hm0
      have hm1 : m = 1 - l := by linarith
      have hlmn : 0 ≤ l * m * (q - b) ^ 2 := by positivity
      rw [hm1] at e2' k hlmn hsv
      subst hsv
      linear_combination e1' + e2' + k + hlmn
  · rcases le_total p s with hps | hps
    · exact right s hs hsb (by linarith) (Or.inr hps)
    · -- convex on `[b, p]`
      have hbp : b ≤ p := hsb.trans hps
      obtain ⟨l, m, hl0, hm0, hlm, hsv⟩ : s ∈ segment ℝ b p := by
        rw [segment_eq_Icc hbp]; exact ⟨hsb, hps⟩
      rw [smul_eq_mul, smul_eq_mul] at hsv
      have e1 := left b hb le_rfl
      have e2 := right p (by linarith) hbp hqp (Or.inr le_rfl)
      have k1 := pp_comb (r - b) (r - p) l m hl0 hm0 hlm
      have k2 := pp_comb (q - b) (q - p) l m hl0 hm0 hlm
      have k3 := pp_comb (b - a) (p - a) l m hl0 hm0 hlm
      rw [show l * (r - b) + m * (r - p) = r - s by rw [← hsv]; linear_combination r * hlm] at k1
      rw [show l * (q - b) + m * (q - p) = q - s by rw [← hsv]; linear_combination q * hlm] at k2
      rw [show l * (b - a) + m * (p - a) = s - a by rw [← hsv]; linear_combination -a * hlm] at k3
      rw [pp_of_nonpos (by linarith : b - p ≤ 0),
        pp_of_nonneg (by linarith : 0 ≤ b - b), pp_of_nonneg (by linarith : 0 ≤ b - c),
        pp_of_nonneg (by linarith : 0 ≤ b - d), pp_sub_pp_neg (b - r), neg_sub,
        pp_sub_pp_neg (b - q), neg_sub] at e1
      rw [pp_of_nonneg (by linarith : 0 ≤ p - p), pp_of_nonneg (by linarith : 0 ≤ p - b),
        pp_of_nonneg (by linarith : 0 ≤ p - c), pp_of_nonneg (by linarith : 0 ≤ p - d),
        pp_sub_pp_neg (p - r), neg_sub, pp_sub_pp_neg (p - q), neg_sub] at e2
      rw [pp_of_nonpos (by linarith : s - p ≤ 0),
        pp_of_nonneg (by linarith : 0 ≤ s - b), pp_of_nonneg (by linarith : 0 ≤ s - c),
        pp_of_nonneg (by linarith : 0 ≤ s - d), pp_sub_pp_neg (s - r), neg_sub,
        pp_sub_pp_neg (s - q), neg_sub]
      have e1' := mul_le_mul_of_nonneg_left e1 hl0
      have e2' := mul_le_mul_of_nonneg_left e2 hm0
      have hm1 : m = 1 - l := by linarith
      rw [hm1] at e2' k1 k2 k3 hsv
      subst hsv
      linear_combination e1' + e2' + k1 + k2 + k3

/-- What we need to know about the norms `a, b, c, d` of `x, y, z, x + y + z` and the norms
`p, q, r` of `x + y, y + z, z + x`. -/
structure Norms (a b c d p q r : ℝ) : Prop where
  a0 : 0 ≤ a
  b0 : 0 ≤ b
  c0 : 0 ≤ c
  d0 : 0 ≤ d
  p0 : 0 ≤ p
  q0 : 0 ≤ q
  r0 : 0 ≤ r
  pab : p ≤ a + b
  pcd : p ≤ c + d
  qbc : q ≤ b + c
  qad : q ≤ a + d
  rca : r ≤ c + a
  rbd : r ≤ b + d
  /-- Fréchet's identity -/
  E : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = p ^ 2 + q ^ 2 + r ^ 2
  /-- The Hornich-Hlawka inequality -/
  H : p + q + r ≤ a + b + c + d

lemma sort4 (P : ℝ → ℝ → ℝ → ℝ → Prop) (h12 : ∀ a b c d, P a b c d → P b a c d)
    (h23 : ∀ a b c d, P a b c d → P a c b d) (h34 : ∀ a b c d, P a b c d → P a b d c)
    (hs : ∀ a b c d, b ≤ a → c ≤ b → d ≤ c → P a b c d) (a b c d : ℝ) : P a b c d := by
  have A : ∀ a b c d, b ≤ a → d ≤ c → c ≤ a → P a b c d := by
    intro a b c d h1 h2 h3
    rcases le_total c b with h | h
    · exact hs a b c d h1 h h2
    · rcases le_total d b with h' | h'
      · exact h23 _ _ _ _ (hs a c b d h3 h h')
      · exact h23 _ _ _ _ (h34 _ _ _ _ (hs a c d b h3 h2 h'))
  have B : ∀ a b c d, b ≤ a → d ≤ c → P a b c d := by
    intro a b c d h1 h2
    rcases le_total c a with h | h
    · exact A a b c d h1 h2 h
    · exact h23 _ _ _ _ (h12 _ _ _ _ (h34 _ _ _ _ (h23 _ _ _ _ (A c d a b h2 h1 h))))
  have C : ∀ a b c d, b ≤ a → P a b c d := by
    intro a b c d h1
    rcases le_total d c with h | h
    · exact B a b c d h1 h
    · exact h34 _ _ _ _ (B a b d c h1 h)
  rcases le_total b a with h | h
  · exact C a b c d h
  · exact h12 _ _ _ _ (C b a c d h)

/-- The inequality for the function `-(s - t)₊²`, up to the term `s ^ 2`. -/
theorem Norms.kernel {a b c d p q r : ℝ} (h : Norms a b c d p q r) {s : ℝ} (hs : 0 ≤ s) :
    pp (s - a) + pp (s - b) + pp (s - c) + pp (s - d)
      ≤ pp (s - p) + pp (s - q) + pp (s - r) + s ^ 2 := by
  revert p q r
  refine sort4 (fun a b c d => ∀ {p q r : ℝ}, Norms a b c d p q r →
    pp (s - a) + pp (s - b) + pp (s - c) + pp (s - d)
      ≤ pp (s - p) + pp (s - q) + pp (s - r) + s ^ 2) ?_ ?_ ?_ ?_ a b c d
  · intro a b c d IH p q r h
    have := @IH p r q ⟨h.b0, h.a0, h.c0, h.d0, h.p0, h.r0, h.q0, by linarith [h.pab], h.pcd,
      by linarith [h.rca], h.rbd, by linarith [h.qbc], h.qad, by linarith [h.E], by linarith [h.H]⟩
    linarith
  · intro a b c d IH p q r h
    have := @IH r q p ⟨h.a0, h.c0, h.b0, h.d0, h.r0, h.q0, h.p0, by linarith [h.rca], h.rbd,
      by linarith [h.qbc], h.qad, by linarith [h.pab], h.pcd, by linarith [h.E], by linarith [h.H]⟩
    linarith
  · intro a b c d IH p q r h
    have := @IH p r q ⟨h.a0, h.b0, h.d0, h.c0, h.p0, h.r0, h.q0, h.pab, by linarith [h.pcd],
      h.rbd, by linarith [h.rca], by linarith [h.qad], h.qbc, by linarith [h.E], by linarith [h.H]⟩
    linarith
  · intro a b c d hba hcb hdc p q r h
    have T := h.pcd
    have K : ∀ p q r, 0 ≤ r → r ≤ q → q ≤ p → r ≤ c + d →
        a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = p ^ 2 + q ^ 2 + r ^ 2 → p + q + r ≤ a + b + c + d →
        pp (s - a) + pp (s - b) + pp (s - c) + pp (s - d)
          ≤ pp (s - p) + pp (s - q) + pp (s - r) + s ^ 2 :=
      fun p q r h1 h2 h3 h4 h5 h6 => core h.d0 hdc hcb hba h1 h2 h3 h4 h5 h6 hs
    have hE := h.E
    have hH := h.H
    rcases le_total p q with h1 | h1 <;> rcases le_total q r with h2 | h2 <;>
      rcases le_total p r with h3 | h3
    · linarith [K r q p h.p0 h1 h2 T (by linarith) (by linarith)]
    · linarith [K r q p h.p0 h1 h2 T (by linarith) (by linarith)]
    · linarith [K q r p h.p0 h3 h2 T (by linarith) (by linarith)]
    · linarith [K q p r h.r0 h3 h1 (by linarith) (by linarith) (by linarith)]
    · linarith [K r p q h.q0 h1 h3 (by linarith) (by linarith) (by linarith)]
    · linarith [K p r q h.q0 h2 h3 (by linarith) (by linarith) (by linarith)]
    · linarith [K p q r h.r0 h2 h1 (by linarith) (by linarith) (by linarith)]
    · linarith [K p q r h.r0 h2 h1 (by linarith) (by linarith) (by linarith)]

/-! ### Step 2: from the kernels to all functions, by Taylor's formula -/

/-- `f` is continuous on `[0, ∞)` and three times differentiable on `(0, ∞)`, with `f' ≥ 0`,
`f'' ≤ 0` and `f''' ≥ 0`. The third derivative need not be continuous. -/
def Alternating3 (f : ℝ → ℝ) : Prop :=
  ContinuousOn f (Ici 0) ∧ ∃ f₁ f₂ f₃ : ℝ → ℝ, ∀ t > 0,
    HasDerivAt f (f₁ t) t ∧ HasDerivAt f₁ (f₂ t) t ∧ HasDerivAt f₂ (f₃ t) t ∧
      0 ≤ f₁ t ∧ f₂ t ≤ 0 ∧ 0 ≤ f₃ t

/-- `f t` for `s ≤ t`, and for `s > t` the value at `t` of the Taylor polynomial of `f` at `s`. -/
noncomputable def rho (f f₁ f₂ : ℝ → ℝ) (t s : ℝ) : ℝ :=
  if s ≤ t then f t else f s + f₁ s * (t - s) + f₂ s * (t - s) ^ 2 / 2

lemma hasDerivAt_rho {f f₁ f₂ f₃ : ℝ → ℝ} {t s : ℝ} (h1 : HasDerivAt f (f₁ s) s)
    (h2 : HasDerivAt f₁ (f₂ s) s) (h3 : HasDerivAt f₂ (f₃ s) s) :
    HasDerivAt (rho f f₁ f₂ t) (f₃ s / 2 * pp (s - t)) s := by
  have hR : HasDerivAt (fun s => f s + f₁ s * (t - s) + f₂ s * (t - s) ^ 2 / 2)
      (f₃ s / 2 * (s - t) ^ 2) s := by
    have hl : HasDerivAt (fun s : ℝ => t - s) (-1) s := by
      simpa using (hasDerivAt_id s).const_sub t
    have := ((h1.add (h2.mul hl)).add ((h3.mul (hl.pow 2)).div_const 2))
    refine this.congr_deriv ?_
    simp only [Pi.pow_apply]
    push_cast
    ring
  rcases lt_trichotomy s t with h | h | h
  · rw [pp_of_nonpos (by linarith), mul_zero]
    refine (hasDerivAt_const s (f t)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with u hu
    simp [rho, (mem_Iio.1 hu).le]
  · subst h
    rw [sub_self, pp_of_nonpos le_rfl, mul_zero]
    rw [sub_self] at hR
    have e1 : HasDerivWithinAt (rho f f₁ f₂ s) 0 (Iic s) s :=
      (hasDerivWithinAt_const s (Iic s) (f s)).congr (fun u hu => by simp [rho, mem_Iic.1 hu])
        (by simp [rho])
    have e2 : HasDerivWithinAt (rho f f₁ f₂ s) 0 (Ici s) s := by
      refine (hR.hasDerivWithinAt (s := Ici s)).congr_deriv (by simp) |>.congr ?_ (by simp [rho])
      intro u hu
      rcases eq_or_lt_of_le (mem_Ici.1 hu) with rfl | hu
      · simp [rho]
      · simp [rho, not_le.2 hu]
    have := e1.union e2
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at this
  · rw [pp_of_nonneg (by linarith)]
    refine hR.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with u hu
    simp [rho, not_le.2 (mem_Ioi.1 hu)]

/-- The inequality if `f` is differentiable three times also at `0`. -/
lemma Norms.smooth {a b c d p q r : ℝ} (h : Norms a b c d p q r) {f f₁ f₂ f₃ : ℝ → ℝ}
    (hf : ∀ t ≥ 0, HasDerivAt f (f₁ t) t ∧ HasDerivAt f₁ (f₂ t) t ∧ HasDerivAt f₂ (f₃ t) t ∧
      0 ≤ f₁ t ∧ f₂ t ≤ 0 ∧ 0 ≤ f₃ t) :
    f p + f q + f r + f 0 ≤ f a + f b + f c + f d := by
  set R := rho f f₁ f₂ with hR
  set M := a + b + c + d + 1 with hM
  have := h.a0; have := h.b0; have := h.c0; have := h.d0
  have := h.p0; have := h.q0; have := h.r0; have := h.H
  have hM0 : 0 ≤ M := by linarith
  set Q : ℝ → ℝ := fun s => R p s + R q s + R r s + R 0 s - R a s - R b s - R c s - R d s with hQ
  have hD : ∀ s ≥ 0, HasDerivAt Q (f₃ s / 2 * pp (s - p) + f₃ s / 2 * pp (s - q)
      + f₃ s / 2 * pp (s - r) + f₃ s / 2 * pp (s - 0) - f₃ s / 2 * pp (s - a)
      - f₃ s / 2 * pp (s - b) - f₃ s / 2 * pp (s - c) - f₃ s / 2 * pp (s - d)) s := by
    intro s hs
    obtain ⟨h1, h2, h3, -⟩ := hf s hs
    have D := fun t => hasDerivAt_rho (t := t) h1 h2 h3
    exact (((((((D p).add (D q)).add (D r)).add (D 0)).sub (D a)).sub (D b)).sub (D c)).sub (D d)
  have mono : MonotoneOn Q (Icc 0 M) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 M)
      (fun s hs => (hD s hs.1).continuousAt.continuousWithinAt)
      (fun s hs => ?_) (fun s hs => ?_)
    · rw [interior_Icc] at hs
      exact (hD s hs.1.le).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at hs
      rw [(hD s hs.1.le).deriv]
      have k := h.kernel hs.1.le
      have k3 := (hf s hs.1.le).2.2.2.2.2
      rw [sub_zero, pp_of_nonneg hs.1.le]
      nlinarith [mul_le_mul_of_nonneg_left k k3]
  have key := mono (left_mem_Icc.2 hM0) (right_mem_Icc.2 hM0) hM0
  obtain ⟨-, -, -, g1, g2, -⟩ := hf M hM0
  have e0 : ∀ t, 0 ≤ t → R t 0 = f t := fun t ht => by simp [hR, rho, ht]
  have eM : ∀ t, t < M → R t M = f M + f₁ M * (t - M) + f₂ M * (t - M) ^ 2 / 2 :=
    fun t ht => by simp [hR, rho, not_le.2 ht]
  simp only [hQ] at key
  rw [e0 p h.p0, e0 q h.q0, e0 r h.r0, e0 0 le_rfl, e0 a h.a0, e0 b h.b0, e0 c h.c0, e0 d h.d0,
    eM p (by linarith [h.pab]), eM q (by linarith [h.qbc]), eM r (by linarith [h.rca]),
    eM 0 (by linarith), eM a (by linarith), eM b (by linarith), eM c (by linarith),
    eM d (by linarith)] at key
  have hδ : 0 ≤ a + b + c + d - (p + q + r) := by linarith
  have k1 := mul_nonneg g1 hδ
  have k2 := mul_nonneg (mul_nonneg hM0 (neg_nonneg.2 g2)) hδ
  have hE := h.E
  linear_combination key + k1 + k2 - f₂ M / 2 * hE

/-- The inequality for eight numbers and all functions of the class. -/
theorem Norms.alternating {a b c d p q r : ℝ} (h : Norms a b c d p q r) {f : ℝ → ℝ}
    (hf : Alternating3 f) : f p + f q + f r + f 0 ≤ f a + f b + f c + f d := by
  obtain ⟨hc, f₁, f₂, f₃, hd⟩ := hf
  have L : ∀ t, 0 ≤ t → Tendsto (fun e => f (t + e)) (𝓝[>] 0) (𝓝 (f t)) := by
    intro t ht
    have h1 : Tendsto (fun e : ℝ => t + e) (𝓝[>] 0) (𝓝[Ici 0] t) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun e : ℝ => t + e) (𝓝 0) (𝓝 (t + 0)) :=
          (continuous_const.add continuous_id).tendsto 0
        rw [add_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with e he
        exact add_nonneg ht (le_of_lt he)
    exact (hc t ht).tendsto.comp h1
  refine le_of_tendsto_of_tendsto
    (((L p h.p0).add (L q h.q0)).add (L r h.r0) |>.add (L 0 le_rfl))
    (((L a h.a0).add (L b h.b0)).add (L c h.c0) |>.add (L d h.d0)) ?_
  filter_upwards [self_mem_nhdsWithin] with e he
  have he : 0 < e := he
  refine h.smooth (f := fun t => f (t + e)) (f₁ := fun t => f₁ (t + e)) (f₂ := fun t => f₂ (t + e))
    (f₃ := fun t => f₃ (t + e)) fun t ht => ?_
  obtain ⟨h1, h2, h3, h4⟩ := hd (t + e) (by linarith)
  exact ⟨h1.comp_add_const t e, h2.comp_add_const t e, h3.comp_add_const t e, h4⟩

/-! ### Step 3: vectors -/

section Vectors

variable (𝕜 : Type*) {H : Type*} [RCLike 𝕜] [SeminormedAddCommGroup H] [InnerProductSpace 𝕜 H]

include 𝕜

/-- Fréchet's identity. -/
theorem frechet (x y z : H) :
    ‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2 + ‖x + y + z‖ ^ 2
      = ‖x + y‖ ^ 2 + ‖y + z‖ ^ 2 + ‖z + x‖ ^ 2 := by
  have h1 := norm_add_sq (𝕜 := 𝕜) (x + y) z
  have h2 := norm_add_sq (𝕜 := 𝕜) x y
  have h3 := norm_add_sq (𝕜 := 𝕜) y z
  have h4 := norm_add_sq (𝕜 := 𝕜) z x
  rw [inner_add_left, map_add] at h1
  rw [inner_re_symm] at h4
  linarith

/-- The Hornich-Hlawka inequality, with Hlawka's identity. -/
theorem hornich_hlawka (x y z : H) :
    ‖x + y‖ + ‖y + z‖ + ‖z + x‖ ≤ ‖x‖ + ‖y‖ + ‖z‖ + ‖x + y + z‖ := by
  have E := frechet 𝕜 x y z
  have t1 := norm_add_le x y
  have t2 := norm_add_le y z
  have t3 := norm_add_le z x
  have u1 : ‖x + y‖ ≤ ‖z‖ + ‖x + y + z‖ := by
    calc ‖x + y‖ = ‖(x + y + z) - z‖ := by congr 1; abel
      _ ≤ _ := by linarith [norm_sub_le (x + y + z) z]
  have u2 : ‖y + z‖ ≤ ‖x‖ + ‖x + y + z‖ := by
    calc ‖y + z‖ = ‖(x + y + z) - x‖ := by congr 1; abel
      _ ≤ _ := by linarith [norm_sub_le (x + y + z) x]
  have u3 : ‖z + x‖ ≤ ‖y‖ + ‖x + y + z‖ := by
    calc ‖z + x‖ = ‖(x + y + z) - y‖ := by congr 1; abel
      _ ≤ _ := by linarith [norm_sub_le (x + y + z) y]
  have n1 := norm_nonneg x
  have n2 := norm_nonneg y
  have n3 := norm_nonneg z
  have n4 := norm_nonneg (x + y + z)
  generalize ‖x‖ = a at *
  generalize ‖y‖ = b at *
  generalize ‖z‖ = c at *
  generalize ‖x + y + z‖ = d at *
  generalize ‖x + y‖ = p at *
  generalize ‖y + z‖ = q at *
  generalize ‖z + x‖ = r at *
  rcases eq_or_lt_of_le (by positivity : 0 ≤ a + b + c + d) with h0 | h0
  · linarith
  · have id : (a + b + c + d - (p + q + r)) * (a + b + c + d)
        = (a + b - p) * (c + d - p) + (b + c - q) * (a + d - q) + (c + a - r) * (b + d - r) := by
      linear_combination E
    have : 0 ≤ (a + b + c + d - (p + q + r)) * (a + b + c + d) := by
      rw [id]
      have k1 := mul_nonneg (sub_nonneg.2 t1) (sub_nonneg.2 u1)
      have k2 := mul_nonneg (sub_nonneg.2 t2) (sub_nonneg.2 u2)
      have k3 := mul_nonneg (sub_nonneg.2 t3) (sub_nonneg.2 u3)
      linarith
    linarith [nonneg_of_mul_nonneg_left this h0]

theorem norms (x y z : H) :
    Norms ‖x‖ ‖y‖ ‖z‖ ‖x + y + z‖ ‖x + y‖ ‖y + z‖ ‖z + x‖ where
  a0 := norm_nonneg _
  b0 := norm_nonneg _
  c0 := norm_nonneg _
  d0 := norm_nonneg _
  p0 := norm_nonneg _
  q0 := norm_nonneg _
  r0 := norm_nonneg _
  pab := norm_add_le x y
  pcd := by
    calc ‖x + y‖ = ‖(x + y + z) - z‖ := by congr 1; abel
      _ ≤ _ := by linarith [norm_sub_le (x + y + z) z]
  qbc := norm_add_le y z
  qad := by
    calc ‖y + z‖ = ‖(x + y + z) - x‖ := by congr 1; abel
      _ ≤ _ := by linarith [norm_sub_le (x + y + z) x]
  rca := norm_add_le z x
  rbd := by
    calc ‖z + x‖ = ‖(x + y + z) - y‖ := by congr 1; abel
      _ ≤ _ := by linarith [norm_sub_le (x + y + z) y]
  E := frechet 𝕜 x y z
  H := hornich_hlawka 𝕜 x y z

/-- **Theorem 1.** The Hornich-Hlawka inequality for functions of the norm. -/
theorem hlawka_of_alternating3 {f : ℝ → ℝ} (hf : Alternating3 f) (x y z : H) :
    f ‖x + y‖ + f ‖y + z‖ + f ‖z + x‖ + f 0 ≤ f ‖x‖ + f ‖y‖ + f ‖z‖ + f ‖x + y + z‖ :=
  (norms 𝕜 x y z).alternating hf

/-- Theorem 1 with an additional term `b * t ^ 2`, where `b` is any real number. -/
theorem hlawka_of_alternating3_add_sq {f : ℝ → ℝ} (hf : Alternating3 f) (b : ℝ) (x y z : H) :
    (f ‖x + y‖ + b * ‖x + y‖ ^ 2) + (f ‖y + z‖ + b * ‖y + z‖ ^ 2) + (f ‖z + x‖ + b * ‖z + x‖ ^ 2)
      + f 0 ≤ (f ‖x‖ + b * ‖x‖ ^ 2) + (f ‖y‖ + b * ‖y‖ ^ 2) + (f ‖z‖ + b * ‖z‖ ^ 2)
      + (f ‖x + y + z‖ + b * ‖x + y + z‖ ^ 2) := by
  have h := hlawka_of_alternating3 𝕜 hf x y z
  have E := frechet 𝕜 x y z
  linear_combination h - b * E

/-- The case of the functions `s ^ 2 - (s - t)₊ ^ 2`, which are differentiable only once. -/
theorem hlawka_kernel {s : ℝ} (hs : 0 ≤ s) (x y z : H) :
    let f : ℝ → ℝ := fun t => s ^ 2 - max (s - t) 0 ^ 2
    f ‖x + y‖ + f ‖y + z‖ + f ‖z + x‖ + f 0 ≤ f ‖x‖ + f ‖y‖ + f ‖z‖ + f ‖x + y + z‖ := by
  have h := (norms 𝕜 x y z).kernel hs
  simp only [pp] at h
  simp only [sub_zero, max_eq_left hs]
  linarith

end Vectors

/-! ### Step 4: examples -/

lemma alternating3_log : Alternating3 (fun t => Real.log (1 + t)) := by
  refine ⟨fun t ht => ?_, fun t => (1 + t)⁻¹, fun t => -((1 + t) ^ 2)⁻¹,
    fun t => 2 * ((1 + t) ^ 3)⁻¹, fun t ht => ?_⟩
  · have : (1 + t) ≠ 0 := by have := mem_Ici.1 ht; positivity
    exact ((continuousAt_const.add continuousAt_id).log this).continuousWithinAt
  · have h0 : 0 < 1 + t := by linarith
    have h : HasDerivAt (fun t : ℝ => 1 + t) 1 t := by simpa using (hasDerivAt_id t).const_add 1
    refine ⟨?_, ?_, ?_, by positivity, by simp only [neg_nonpos]; positivity, by positivity⟩
    · simpa using h.log h0.ne'
    · refine (h.fun_inv h0.ne').congr_deriv ?_
      field_simp
    · refine ((h.fun_pow 2).fun_inv (by positivity)).fun_neg.congr_deriv ?_
      field_simp; norm_num; ring

lemma alternating3_div : Alternating3 (fun t => t / (1 + t)) := by
  refine ⟨fun t ht => ?_, fun t => ((1 + t) ^ 2)⁻¹, fun t => -2 * ((1 + t) ^ 3)⁻¹,
    fun t => 6 * ((1 + t) ^ 4)⁻¹, fun t ht => ?_⟩
  · have : (1 + t) ≠ 0 := by have := mem_Ici.1 ht; positivity
    exact (continuousAt_id.div (continuousAt_const.add continuousAt_id) this).continuousWithinAt
  · have h0 : 0 < 1 + t := by linarith
    have h : HasDerivAt (fun t : ℝ => 1 + t) 1 t := by simpa using (hasDerivAt_id t).const_add 1
    refine ⟨?_, ?_, ?_, by positivity, ?_, by positivity⟩
    · refine ((hasDerivAt_id t).fun_div h h0.ne').congr_deriv ?_
      simp only [id]; field_simp; ring
    · refine ((h.fun_pow 2).fun_inv (by positivity)).congr_deriv ?_
      field_simp; norm_num; ring
    · refine (((h.fun_pow 3).fun_inv (by positivity)).const_mul (-2)).congr_deriv ?_
      field_simp; norm_num; ring
    · have : 0 ≤ ((1 + t) ^ 3)⁻¹ := by positivity
      linarith

lemma alternating3_exp : Alternating3 (fun t => 1 - Real.exp (-t)) := by
  refine ⟨by fun_prop, fun t => Real.exp (-t), fun t => -Real.exp (-t),
    fun t => Real.exp (-t), fun t _ => ?_⟩
  have h : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-t)) t := by
    simpa using (hasDerivAt_neg t).exp
  have := Real.exp_pos (-t)
  refine ⟨?_, h, ?_, this.le, by linarith, this.le⟩
  · simpa using h.const_sub 1
  · simpa using h.fun_neg

lemma alternating3_rpow {a : ℝ} (h0 : 0 < a) (h1 : a ≤ 1) : Alternating3 (fun t => t ^ a) := by
  refine ⟨(Real.continuous_rpow_const h0.le).continuousOn, fun t => a * t ^ (a - 1),
    fun t => a * ((a - 1) * t ^ (a - 1 - 1)), fun t => a * ((a - 1) * ((a - 1 - 1) * t ^ (a - 1 - 1 - 1))),
    fun t ht => ?_⟩
  refine ⟨Real.hasDerivAt_rpow_const (Or.inl ht.ne'),
    (Real.hasDerivAt_rpow_const (Or.inl ht.ne')).const_mul a,
    ((Real.hasDerivAt_rpow_const (Or.inl ht.ne')).const_mul (a - 1)).const_mul a, by positivity, ?_, ?_⟩
  · have := Real.rpow_nonneg ht.le (a - 1 - 1)
    nlinarith [mul_nonneg (mul_nonneg h0.le (sub_nonneg.2 h1)) this]
  · have := Real.rpow_nonneg ht.le (a - 1 - 1 - 1)
    have k := mul_nonneg (mul_nonneg h0.le (sub_nonneg.2 h1)) (by linarith : 0 ≤ 2 - a)
    have := mul_nonneg k this
    linear_combination this

section Examples

variable (𝕜 : Type*) {H : Type*} [RCLike 𝕜] [SeminormedAddCommGroup H] [InnerProductSpace 𝕜 H]

include 𝕜

/-- The multiplicative form, from `f t = log (1 + t)`. -/
theorem hlawka_mul (x y z : H) :
    (1 + ‖x + y‖) * (1 + ‖y + z‖) * (1 + ‖z + x‖)
      ≤ (1 + ‖x‖) * (1 + ‖y‖) * (1 + ‖z‖) * (1 + ‖x + y + z‖) := by
  have h := hlawka_of_alternating3 𝕜 alternating3_log x y z
  have p : ∀ v : H, 0 < 1 + ‖v‖ := fun v => by positivity
  simp only [add_zero, Real.log_one] at h
  rw [← Real.log_mul (p _).ne' (p _).ne', ← Real.log_mul (mul_pos (p _) (p _)).ne' (p _).ne',
    ← Real.log_mul (p _).ne' (p _).ne', ← Real.log_mul (mul_pos (p _) (p _)).ne' (p _).ne',
    ← Real.log_mul (mul_pos (mul_pos (p _) (p _)) (p _)).ne' (p _).ne'] at h
  exact (Real.log_le_log_iff (mul_pos (mul_pos (p _) (p _)) (p _))
    (mul_pos (mul_pos (mul_pos (p _) (p _)) (p _)) (p _))).1 h

theorem hlawka_div (x y z : H) :
    ‖x + y‖ / (1 + ‖x + y‖) + ‖y + z‖ / (1 + ‖y + z‖) + ‖z + x‖ / (1 + ‖z + x‖)
      ≤ ‖x‖ / (1 + ‖x‖) + ‖y‖ / (1 + ‖y‖) + ‖z‖ / (1 + ‖z‖)
        + ‖x + y + z‖ / (1 + ‖x + y + z‖) := by
  simpa using hlawka_of_alternating3 𝕜 alternating3_div x y z

theorem hlawka_exp (x y z : H) :
    Real.exp (-‖x‖) + Real.exp (-‖y‖) + Real.exp (-‖z‖) + Real.exp (-‖x + y + z‖)
      ≤ 1 + Real.exp (-‖x + y‖) + Real.exp (-‖y + z‖) + Real.exp (-‖z + x‖) := by
  have h := hlawka_of_alternating3 𝕜 alternating3_exp x y z
  simp only [neg_zero, Real.exp_zero] at h
  linarith

theorem hlawka_rpow {a : ℝ} (h0 : 0 < a) (h1 : a ≤ 1) (x y z : H) :
    ‖x + y‖ ^ a + ‖y + z‖ ^ a + ‖z + x‖ ^ a
      ≤ ‖x‖ ^ a + ‖y‖ ^ a + ‖z‖ ^ a + ‖x + y + z‖ ^ a := by
  simpa [Real.zero_rpow h0.ne'] using hlawka_of_alternating3 𝕜 (alternating3_rpow h0 h1) x y z

end Examples

/-! ### Step 5: among functions with `f''' ≥ 0` the class is exact -/

/-- `f` is continuous on `[0, ∞)` and three times differentiable on `(0, ∞)`, with `f''' ≥ 0`. -/
def Convex3 (f : ℝ → ℝ) : Prop :=
  ContinuousOn f (Ici 0) ∧ ∃ f₁ f₂ f₃ : ℝ → ℝ, ∀ t > 0,
    HasDerivAt f (f₁ t) t ∧ HasDerivAt f₁ (f₂ t) t ∧ HasDerivAt f₂ (f₃ t) t ∧ 0 ≤ f₃ t

/-- A function with nonnegative derivative on `[T, ∞)` is at least its value at `T`. -/
lemma le_of_deriv {g g' : ℝ → ℝ} {T u : ℝ} (hu : T ≤ u) (hg : ∀ t ≥ T, HasDerivAt g (g' t) t)
    (h : ∀ t ≥ T, 0 ≤ g' t) : g T ≤ g u := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici T)
    (fun s hs => (hg s hs).continuousAt.continuousWithinAt) (fun s hs => ?_) (fun s hs => ?_)
    self_mem_Ici (mem_Ici.2 hu) hu
  · rw [interior_Ici] at hs
    exact (hg s (le_of_lt hs)).differentiableAt.differentiableWithinAt
  · rw [interior_Ici] at hs
    rw [(hg s (le_of_lt hs)).deriv]
    exact h s (le_of_lt hs)

lemma alternating3_of_growth {f : ℝ → ℝ} (hf : Convex3 f)
    (hg : ∀ t ≥ 0, f (2 * t) + 3 * f 0 ≤ 4 * f t) :
    ∃ b : ℝ, Alternating3 (fun t => f t - b * t ^ 2) := by
  obtain ⟨hc, f₁, f₂, f₃, hd⟩ := hf
  have hpow : ∀ (n : ℕ) (t : ℝ), 0 ≤ t → f (2 ^ n * t) - f 0 ≤ 4 ^ n * (f t - f 0) := by
    intro n
    induction n with
    | zero => intro t _; simp
    | succ n ih =>
      intro t ht
      have h1 := hg (2 ^ n * t) (by positivity)
      have h2 := ih t ht
      rw [show (2:ℝ) ^ (n + 1) * t = 2 * (2 ^ n * t) by ring, pow_succ]
      linarith
  have mono2 : ∀ T > 0, ∀ u ≥ T, f₂ T ≤ f₂ u := fun T hT u hu =>
    le_of_deriv hu (fun t ht => (hd t (lt_of_lt_of_le hT ht)).2.2.1)
      (fun t ht => (hd t (lt_of_lt_of_le hT ht)).2.2.2)
  -- the main estimate
  have main : ∀ T > 0, ∀ t > 0, f₂ T / 2 * t ^ 2 ≤ f t - f 0 := by
    intro T hT t ht
    set c := f₂ T with hcdef
    have low1 : ∀ u ≥ T, f₁ T - c * T ≤ f₁ u - c * u := fun u hu =>
      le_of_deriv (g := fun u => f₁ u - c * u) (g' := fun u => f₂ u - c) hu
        (fun s hs => by
          simpa using (hd s (lt_of_lt_of_le hT hs)).2.1.fun_sub ((hasDerivAt_id s).const_mul c))
        (fun s hs => sub_nonneg.2 (mono2 T hT s hs))
    have low : ∀ u ≥ T, f T ≤ f u - f₁ T * (u - T) - c / 2 * (u - T) ^ 2 := by
      intro u hu
      have := le_of_deriv (g := fun u => f u - f₁ T * (u - T) - c / 2 * (u - T) ^ 2)
        (g' := fun u => f₁ u - f₁ T - c * (u - T)) hu (fun s hs => ?_)
        (fun s hs => by linarith [low1 s hs])
      · simpa using this
      · have l : HasDerivAt (fun u : ℝ => u - T) 1 s := by simpa using (hasDerivAt_id s).sub_const T
        refine (((hd s (lt_of_lt_of_le hT hs)).1.sub (l.const_mul (f₁ T))).sub
          ((l.fun_pow 2).const_mul (c / 2))).congr_deriv ?_
        push_cast; ring
    set A := f₁ T * t - c * t * T with hA
    set B := f T - f 0 - f₁ T * T + c / 2 * T ^ 2 with hB
    have lim : Tendsto (fun n : ℕ => c / 2 * t ^ 2 + A * (1 / 2 : ℝ) ^ n + B * ((1 / 2 : ℝ) ^ n) ^ 2)
        atTop (𝓝 (c / 2 * t ^ 2)) := by
      have h0 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa using ((tendsto_const_nhds (x := c / 2 * t ^ 2)).add (h0.const_mul A)).add
        ((h0.pow 2).const_mul B)
    refine le_of_tendsto lim ?_
    have ev : Tendsto (fun n : ℕ => (2 : ℝ) ^ n * t) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).atTop_mul_const ht
    filter_upwards [ev.eventually_ge_atTop T] with n hn
    have h1 := low _ hn
    have h2 := hpow n t ht.le
    have hv : (0:ℝ) < (1 / 2) ^ n := by positivity
    have hvv : (1 / 2 : ℝ) ^ n * 2 ^ n = 1 := by rw [← mul_pow]; norm_num
    have h4 : (4 : ℝ) ^ n = (2 ^ n) ^ 2 := by rw [← pow_mul, mul_comm n 2, pow_mul]; norm_num
    rw [h4] at h2
    generalize (1 / 2 : ℝ) ^ n = v at *
    generalize (2 : ℝ) ^ n = w at *
    have h3 := mul_le_mul_of_nonneg_left (h1.trans (sub_le_sub_right (sub_le_sub_right
      (sub_le_iff_le_add.1 h2) _) _)) (sq_nonneg v)
    have e : ∀ X, v ^ 2 * (w ^ 2 * X) = X := fun X => by
      rw [← mul_assoc, ← mul_pow, hvv]; ring
    have e' : ∀ X, v ^ 2 * (w * X) = v * X := fun X => by
      rw [pow_two, mul_assoc, ← mul_assoc v w, hvv]; ring
    have k1 := e (f t - f 0)
    have k2 := e (c / 2 * t ^ 2)
    have k3 := e' (f₁ T * t)
    have k4 := e' (c * t * T)
    rw [hA, hB]
    linear_combination h3 + k1 - k2 - k3 + k4
  set L := sSup (f₂ '' Ioi 0) with hL
  have bdd : ∀ t > 0, ∀ y ∈ f₂ '' Ioi 0, y ≤ 2 * (f t - f 0) / t ^ 2 := by
    rintro t ht _ ⟨T, hT, rfl⟩
    rw [le_div_iff₀ (by positivity)]
    linarith [main T hT t ht]
  have hLt : ∀ t > 0, f₂ t ≤ L := fun t ht =>
    le_csSup ⟨_, bdd 1 one_pos⟩ (mem_image_of_mem _ ht)
  have hLow : ∀ t > 0, L / 2 * t ^ 2 ≤ f t - f 0 := by
    intro t ht
    have : L ≤ _ := csSup_le (Set.Nonempty.image f₂ ⟨(1:ℝ), mem_Ioi.2 one_pos⟩) (bdd t ht)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hid : ∀ t : ℝ, HasDerivAt (fun t : ℝ => L * t) L t := fun t => by
    simpa using (hasDerivAt_id t).const_mul L
  refine ⟨L / 2, hc.sub (by fun_prop), fun t => f₁ t - L * t, fun t => f₂ t - L, f₃, fun t ht => ?_⟩
  have h1 : ∀ s > 0, HasDerivAt (fun t => f t - L / 2 * t ^ 2) (f₁ s - L * s) s := fun s hs =>
    ((hd s hs).1.sub ((hasDerivAt_pow 2 s).const_mul (L / 2))).congr_deriv (by push_cast; ring)
  have h2 : ∀ s > 0, HasDerivAt (fun t => f₁ t - L * t) (f₂ s - L) s := fun s hs =>
    (hd s hs).2.1.sub (hid s)
  refine ⟨h1 t ht, h2 t ht, by simpa using (hd t ht).2.2.1.sub_const L, ?_,
    sub_nonpos.2 (hLt t ht), (hd t ht).2.2.2⟩
  -- a concave function that is bounded below is nondecreasing
  by_contra hneg
  simp only [not_le] at hneg
  set m := f₁ t - L * t with hm
  have anti : ∀ u ≥ t, f₁ u - L * u ≤ m := fun u hu => by
    have := le_of_deriv (g := fun u => -(f₁ u - L * u)) (g' := fun u => -(f₂ u - L)) hu
      (fun s hs => (h2 s (lt_of_lt_of_le ht hs)).neg)
      (fun s hs => by linarith [hLt s (lt_of_lt_of_le ht hs)])
    linarith
  set K := f t - L / 2 * t ^ 2 - f 0 with hK
  have K0 : 0 ≤ K := by linarith [hLow t ht]
  have hu : t ≤ t + (K + 1) / (-m) := by
    have : 0 ≤ (K + 1) / (-m) := div_nonneg (by linarith) (by linarith)
    linarith
  have := le_of_deriv (g := fun u => m * (u - t) - (f u - L / 2 * u ^ 2))
    (g' := fun u => m - (f₁ u - L * u)) hu
    (fun s hs => ((((hasDerivAt_id s).sub_const t).const_mul m).sub
      (h1 s (lt_of_lt_of_le ht hs))).congr_deriv (by ring))
    (fun s hs => sub_nonneg.2 (anti s hs))
  have h3 := hLow _ (lt_of_lt_of_le ht hu)
  have h4 : m * ((K + 1) / (-m)) = -(K + 1) := by
    have := hneg.ne
    field_simp
  simp only [sub_self, mul_zero, add_sub_cancel_left, h4] at this
  linarith

/-- **Theorem 2.** Let `f''' ≥ 0`. If the inequality holds for all real numbers `x, y, z`, or only
for `x = y = -z`, then `f` is a function of Theorem 1 plus `b * t ^ 2`. The other direction is
`hlawka_of_alternating3_add_sq`. -/
theorem hlawka_iff {f : ℝ → ℝ} (hf : Convex3 f) :
    [∀ x y z : ℝ, f ‖x + y‖ + f ‖y + z‖ + f ‖z + x‖ + f 0
        ≤ f ‖x‖ + f ‖y‖ + f ‖z‖ + f ‖x + y + z‖,
      ∀ t ≥ 0, f (2 * t) + 3 * f 0 ≤ 4 * f t,
      ∃ b : ℝ, Alternating3 (fun t => f t - b * t ^ 2)].TFAE := by
  tfae_have 1 → 2 := by
    intro h t ht
    have := h t t (-t)
    rw [show t + t = 2 * t by ring, add_neg_cancel, neg_add_cancel, norm_neg,
      show 2 * t + -t = t by ring, norm_zero, Real.norm_of_nonneg ht,
      Real.norm_of_nonneg (by linarith)] at this
    linarith
  tfae_have 2 → 3 := alternating3_of_growth hf
  tfae_have 3 → 1 := by
    rintro ⟨b, hb⟩ x y z
    have := hlawka_of_alternating3_add_sq ℝ hb b x y z
    simpa using this
  tfae_finish

end HlawkaNorm

#print axioms HlawkaNorm.core
#print axioms HlawkaNorm.hornich_hlawka
#print axioms HlawkaNorm.hlawka_kernel
#print axioms HlawkaNorm.hlawka_of_alternating3
#print axioms HlawkaNorm.hlawka_of_alternating3_add_sq
#print axioms HlawkaNorm.hlawka_mul
#print axioms HlawkaNorm.hlawka_div
#print axioms HlawkaNorm.hlawka_exp
#print axioms HlawkaNorm.hlawka_rpow
#print axioms HlawkaNorm.hlawka_iff
