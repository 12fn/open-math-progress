/-
Algebraic steps of proof.md (the kernel lemma of Section 5 and the energy-condition dictionary).
Work by Anthropic Claude.
-/
import Mathlib

open Filter Topology

namespace LayerAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A small multiple of any vector can be added to a point of an open set. -/
lemma exists_step {U : Set E} (hU : IsOpen U) {u : E} (hu : u ∈ U) (v : E) :
    ∃ δ > 0, ∀ t : ℝ, |t| < δ → u + t • v ∈ U := by
  have hc : Continuous fun t : ℝ => u + t • v := by fun_prop
  have h0 : (fun t : ℝ => u + t • v) ⁻¹' U ∈ 𝓝 (0 : ℝ) :=
    hc.continuousAt.preimage_mem_nhds (by simpa using hU.mem_nhds hu)
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.mp h0
  exact ⟨δ, hδ, fun t ht => hb (by simpa [Real.dist_eq] using ht)⟩

lemma expand (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hB : ∀ x y, B x y = B y x) (u v : E) (t : ℝ) :
    B (u + t • v) (u + t • v) = B u u + 2 * t * B u v + t ^ 2 * B v v := by
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hB v u]
  ring

/-- The kernel lemma of Section 5: nonnegative on an open set of vectors, zero at one of them, so that vector is in the
kernel. Used with `B = Q` and `U` the open timelike cone. -/
theorem kernel_of_nonneg (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hB : ∀ x y, B x y = B y x) {U : Set E}
    (hU : IsOpen U) (hpos : ∀ w ∈ U, 0 ≤ B w w) {u : E} (hu : u ∈ U) (h0 : B u u = 0) (v : E) :
    B u v = 0 := by
  obtain ⟨δ, hδ, hs⟩ := exists_step hU hu v
  by_contra hne
  set b := B u v with hb
  set c := |B v v| + 1 with hc
  have hc0 : 0 < c := by positivity
  have hb0 : 0 < |b| := abs_pos.mpr hne
  set s := min (δ / 2) (|b| / c) with hsdef
  have hs0 : 0 < s := lt_min (by positivity) (by positivity)
  have hsδ : s < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hsb : s * c ≤ |b| := by
    have := min_le_right (δ / 2) (|b| / c)
    calc s * c ≤ |b| / c * c := by gcongr
      _ = |b| := by field_simp
  have key : ∀ t : ℝ, |t| = s → 0 ≤ 2 * t * b + s ^ 2 * B v v := by
    intro t ht
    have h := hpos _ (hs t (by rw [ht]; exact hsδ))
    rw [expand B hB, h0, ← sq_abs t, ht] at h
    linarith
  have hv : B v v < c := by have := le_abs_self (B v v); linarith
  have hsq : s ^ 2 * B v v < s * |b| := by
    calc s ^ 2 * B v v < s ^ 2 * c := by gcongr
      _ = s * (s * c) := by ring
      _ ≤ s * |b| := by gcongr
  rcases le_total 0 b with h | h
  · have := key (-s) (by rw [abs_neg, abs_of_pos hs0])
    rw [abs_of_nonneg h] at hsq hb0
    nlinarith [mul_pos hs0 hb0]
  · have := key s (abs_of_pos hs0)
    rw [abs_of_nonpos h] at hsq hb0
    nlinarith [mul_pos hs0 hb0]

/-- Lemma 1: a symmetric form vanishing on a nonempty open set of vectors is zero. Used with
`B = K⁺ + K⁻`. -/
theorem zero_of_open (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hB : ∀ x y, B x y = B y x) {U : Set E}
    (hU : IsOpen U) (hne : U.Nonempty) (hz : ∀ w ∈ U, B w w = 0) : B = 0 := by
  obtain ⟨u, hu⟩ := hne
  have hk : ∀ w ∈ U, ∀ v, B w v = 0 := fun w hw v =>
    kernel_of_nonneg B hB hU (fun x hx => (hz x hx).ge) hw (hz w hw) v
  ext x y
  obtain ⟨δ, hδ, hs⟩ := exists_step hU hu x
  have h1 := hk _ (hs (δ / 2) (by rw [abs_of_pos (by positivity)]; linarith)) y
  rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hk u hu y, zero_add,
    smul_eq_mul] at h1
  simpa using (mul_eq_zero.mp h1).resolve_left (by positivity)

/-- `Q(u,u) = S(u,u) + (S/2)(u₀² - u₁² - u₂²)` in an orthonormal frame, `S = diag(σ,P₁,P₂)`,
`S = -σ+P₁+P₂` (spacetime dimension 4). -/
noncomputable def Q (σ P₁ P₂ a b c : ℝ) : ℝ :=
  σ * a ^ 2 + P₁ * b ^ 2 + P₂ * c ^ 2 + (-σ + P₁ + P₂) / 2 * (a ^ 2 - b ^ 2 - c ^ 2)

/-- The surface strong energy condition in terms of σ, P₁, P₂. -/
theorem sec_iff (σ P₁ P₂ : ℝ) :
    (∀ a b c : ℝ, b ^ 2 + c ^ 2 < a ^ 2 → 0 ≤ Q σ P₁ P₂ a b c) ↔
      0 ≤ σ + P₁ + P₂ ∧ 0 ≤ σ + P₁ ∧ 0 ≤ σ + P₂ := by
  constructor
  · intro h
    have h0 := h 1 0 0 (by norm_num)
    refine ⟨by unfold Q at h0; linarith, ?_, ?_⟩
    · by_contra hn
      push Not at hn
      set e := σ + P₁ with he
      have h1 : 0 ≤ σ + P₁ + P₂ := by unfold Q at h0; linarith
      set s := (σ + P₁ + P₂) + 1 with hs
      have hs0 : 0 < s := by linarith
      -- u = (1 + s/(-e)) in squares
      have hsq := Real.sq_sqrt (show (0:ℝ) ≤ s / (-e) by
        apply div_nonneg <;> linarith)
      have h2 := h (Real.sqrt (1 + s / (-e))) (Real.sqrt (s / (-e))) 0 (by
        rw [hsq, Real.sq_sqrt (by have : 0 ≤ s / (-e) := div_nonneg (by linarith) (by linarith)
                                  linarith)]; linarith)
      unfold Q at h2
      rw [hsq, Real.sq_sqrt (by have : 0 ≤ s / (-e) := div_nonneg (by linarith) (by linarith)
                                linarith)] at h2
      have h3 : s / (-e) * e = -s := by
        have hne : e ≠ 0 := hn.ne
        field_simp
      nlinarith
    · by_contra hn
      push Not at hn
      set e := σ + P₂ with he
      have h1 : 0 ≤ σ + P₁ + P₂ := by unfold Q at h0; linarith
      set s := (σ + P₁ + P₂) + 1 with hs
      have hs0 : 0 < s := by linarith
      have hsq := Real.sq_sqrt (show (0:ℝ) ≤ s / (-e) by
        apply div_nonneg <;> linarith)
      have h2 := h (Real.sqrt (1 + s / (-e))) 0 (Real.sqrt (s / (-e))) (by
        rw [hsq, Real.sq_sqrt (by have : 0 ≤ s / (-e) := div_nonneg (by linarith) (by linarith)
                                  linarith)]; linarith)
      unfold Q at h2
      rw [hsq, Real.sq_sqrt (by have : 0 ≤ s / (-e) := div_nonneg (by linarith) (by linarith)
                                linarith)] at h2
      have h3 : s / (-e) * e = -s := by
        have hne : e ≠ 0 := hn.ne
        field_simp
      nlinarith
  · rintro ⟨h0, h1, h2⟩ a b c hu
    have : Q σ P₁ P₂ a b c =
        (σ + P₁ + P₂) / 2 * (a ^ 2 - b ^ 2 - c ^ 2) + (σ + P₁) * b ^ 2 + (σ + P₂) * c ^ 2 := by
      unfold Q; ring
    rw [this]
    have : 0 ≤ (σ + P₁ + P₂) / 2 * (a ^ 2 - b ^ 2 - c ^ 2) :=
      mul_nonneg (by linarith) (by linarith)
    positivity

/-- Strictness: if `σ+P₁+P₂ > 0` and the other two are nonnegative, `Q(u,u) > 0` for every
timelike `u`, so equality on a timelike vector needs `σ+P₁+P₂ = 0`. -/
theorem sec_strict {σ P₁ P₂ : ℝ} (h0 : 0 < σ + P₁ + P₂) (h1 : 0 ≤ σ + P₁) (h2 : 0 ≤ σ + P₂)
    (a b c : ℝ) (hu : b ^ 2 + c ^ 2 < a ^ 2) : 0 < Q σ P₁ P₂ a b c := by
  have : Q σ P₁ P₂ a b c =
      (σ + P₁ + P₂) / 2 * (a ^ 2 - b ^ 2 - c ^ 2) + (σ + P₁) * b ^ 2 + (σ + P₂) * c ^ 2 := by
    unfold Q; ring
  rw [this]
  have : 0 < (σ + P₁ + P₂) / 2 * (a ^ 2 - b ^ 2 - c ^ 2) := mul_pos (by linarith) (by linarith)
  positivity

/-- Equality for a timelike `u` that is not at rest in the frame (`b ≠ 0`, `c ≠ 0`) under the
energy condition forces the whole stress tensor to vanish. -/
theorem zero_of_equality_moving {σ P₁ P₂ : ℝ} (h0 : 0 ≤ σ + P₁ + P₂) (h1 : 0 ≤ σ + P₁)
    (h2 : 0 ≤ σ + P₂) {a b c : ℝ} (hu : b ^ 2 + c ^ 2 < a ^ 2) (hb : b ≠ 0) (hc : c ≠ 0)
    (hz : Q σ P₁ P₂ a b c = 0) : σ = 0 ∧ P₁ = 0 ∧ P₂ = 0 := by
  have e : Q σ P₁ P₂ a b c =
      (σ + P₁ + P₂) / 2 * (a ^ 2 - b ^ 2 - c ^ 2) + (σ + P₁) * b ^ 2 + (σ + P₂) * c ^ 2 := by
    unfold Q; ring
  rw [e] at hz
  have p0 : 0 ≤ (σ + P₁ + P₂) / 2 * (a ^ 2 - b ^ 2 - c ^ 2) :=
    mul_nonneg (by linarith) (by linarith)
  have p1 : 0 ≤ (σ + P₁) * b ^ 2 := by positivity
  have p2 : 0 ≤ (σ + P₂) * c ^ 2 := by positivity
  have z0 : (σ + P₁ + P₂) / 2 = 0 :=
    (mul_eq_zero.mp (by linarith : (σ + P₁ + P₂) / 2 * (a ^ 2 - b ^ 2 - c ^ 2) = 0)).resolve_right
      (by linarith)
  have z1 : σ + P₁ = 0 :=
    (mul_eq_zero.mp (by linarith : (σ + P₁) * b ^ 2 = 0)).resolve_right (by positivity)
  have z2 : σ + P₂ = 0 :=
    (mul_eq_zero.mp (by linarith : (σ + P₂) * c ^ 2 = 0)).resolve_right (by positivity)
  exact ⟨by linarith, by linarith, by linarith⟩

end LayerAlgebra

#print axioms LayerAlgebra.kernel_of_nonneg
#print axioms LayerAlgebra.zero_of_open
#print axioms LayerAlgebra.sec_iff
#print axioms LayerAlgebra.sec_strict
#print axioms LayerAlgebra.zero_of_equality_moving
