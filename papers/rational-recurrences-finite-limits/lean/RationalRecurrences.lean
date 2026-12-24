import Mathlib

/-!
# Nine rational recurrences whose solutions have finite limits

A. M. Amleh, E. Camouzis and G. Ladas, *On the dynamics of a rational difference equation, Part 2*,
Int. J. Difference Equ. 3 (2008), 195-225, conjecture that every solution, or every positive solution,
of nine equations of the form

  x (n+2) = (α + β x (n+1) x n + γ x n) / (A + B x (n+1) x n + C x n)

has a finite limit: Conjectures 2.3, 4.3, 7.1, 13.1, 14.1, 15.1, 16.1, 18.1 and 19.1. They are proved
here (`conjecture_2_3`, ...), as special cases of `converges_beta_zero` (`β = 0`; `α, B > 0`;
`A + γ > 0`) and `converges_beta_pos` (`β, B > 0`).

Not in this file: stability of the equilibrium, the number of equilibria, and zero initial values
except in 2.3, 4.3 and 7.1.

Lean 4.33.1, Mathlib v4.33.1. Licence: Apache 2.0.
-/

open Filter Topology Set

namespace RationalRecurrence

/-! ## The equation -/

/-- The right-hand side of the difference equation, `x` the current term, `y` the one before it. -/
noncomputable def step (α β γ A B C x y : ℝ) : ℝ :=
  (α + β * x * y + γ * y) / (A + B * x * y + C * y)

/-- `x` satisfies `x (n+2) = (α + β x (n+1) x n + γ x n) / (A + B x (n+1) x n + C x n)`. -/
def IsSolution (α β γ A B C : ℝ) (x : ℕ → ℝ) : Prop :=
  ∀ n, x (n + 2) =
    (α + β * x (n + 1) * x n + γ * x n) / (A + B * x (n + 1) * x n + C * x n)

/-! ## Lemma L: a strict Lyapunov function forces convergence -/

/-- A sequence in a compact set whose limit points, taken along consecutive pairs, are diagonal and
lie in a finite set `F`, converges. -/
theorem tendsto_of_pairs {K F : Set ℝ} (hK : IsCompact K) (hF : F.Finite) {x : ℕ → ℝ}
    (hx : ∀ᶠ n in atTop, x n ∈ K)
    (hpair : ∀ (φ : ℕ → ℕ) (p q : ℝ), Tendsto φ atTop atTop →
      Tendsto (fun k => x (φ k + 1)) atTop (𝓝 p) → Tendsto (fun k => x (φ k)) atTop (𝓝 q) →
      p = q ∧ p ∈ F) :
    ∃ L ∈ F, Tendsto x atTop (𝓝 L) := by
  have hconv : ∃ L, Tendsto x atTop (𝓝 L) := by
    obtain ⟨m, hm⟩ := hK.bddBelow
    obtain ⟨M, hM⟩ := hK.bddAbove
    refine tendsto_of_no_upcrossings (s := univ) dense_univ ?_
      (isBoundedUnder_of_eventually_le (hx.mono fun n hn => hM hn))
      (isBoundedUnder_of_eventually_ge (hx.mono fun n hn => hm hn))
    rintro a - b - hab ⟨h1, h2⟩
    obtain ⟨c, ⟨hac, hcb⟩, hcF⟩ := ((Ioo_infinite hab).sdiff hF).nonempty
    have hcross : ∃ᶠ n in atTop, x n < c ∧ c ≤ x (n + 1) := by
      rw [frequently_atTop]
      by_contra hcon
      push Not at hcon
      obtain ⟨N, hN⟩ := hcon
      obtain ⟨n, hn, hxn⟩ := frequently_atTop.1 h1 N
      have hstay : ∀ m, n ≤ m → x m < c := by
        intro m hm
        induction m, hm using Nat.le_induction with
        | base => exact hxn.trans hac
        | succ m hm ih => exact hN m (hn.trans hm) ih
      obtain ⟨m, hm, hxm⟩ := frequently_atTop.1 h2 n
      exact absurd (hstay m hm) (not_lt.2 (hcb.trans hxm).le)
    obtain ⟨φ, hφ, hφc⟩ := extraction_of_frequently_atTop hcross
    have hφt := hφ.tendsto_atTop
    have hmem : ∀ᶠ k in atTop, (x (φ k + 1), x (φ k)) ∈ K ×ˢ K := by
      filter_upwards [(tendsto_add_atTop_nat 1).comp hφt |>.eventually hx, hφt.eventually hx]
        with k h1 h2 using ⟨h1, h2⟩
    obtain ⟨⟨p, q⟩, -, ψ, hψ, hlim⟩ := (hK.prod hK).tendsto_subseq' hmem.frequently
    have hp : Tendsto (fun k => x (φ (ψ k) + 1)) atTop (𝓝 p) :=
      (continuous_fst.tendsto _).comp hlim
    have hq : Tendsto (fun k => x (φ (ψ k))) atTop (𝓝 q) :=
      (continuous_snd.tendsto _).comp hlim
    obtain ⟨hpq, hpF⟩ := hpair (φ ∘ ψ) p q (hφt.comp hψ.tendsto_atTop) hp hq
    have h3 : c ≤ p := ge_of_tendsto' hp fun k => (hφc _).2
    have h4 : q ≤ c := le_of_tendsto' hq fun k => (hφc _).1.le
    have : p = c := le_antisymm (hpq ▸ h4) h3
    exact hcF (this ▸ hpF)
  obtain ⟨L, hL⟩ := hconv
  exact ⟨L, (hpair id L L tendsto_id (hL.comp (tendsto_add_atTop_nat 1)) hL).2, hL⟩

/-- **Lemma L.** Let the terms of `x (n+2) = f (x (n+1)) (x n)` finally lie in a compact set `K`, with
`f` continuous on `K × K`. Let `V` be continuous on `K × K`, never increase along the planar map
`(u, v) ↦ (f u v, u)`, and decrease strictly unless `f u v = v`. If there is no proper period-two
cycle in `K` and there are only finitely many fixed points in `K`, then `x` converges to one of them. -/
theorem tendsto_of_lyapunov {K : Set ℝ} (hK : IsCompact K) {f V : ℝ → ℝ → ℝ} {x : ℕ → ℝ}
    (hx : ∀ᶠ n in atTop, x n ∈ K)
    (hrec : ∀ᶠ n in atTop, x (n + 2) = f (x (n + 1)) (x n))
    (hf : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (K ×ˢ K))
    (hV : ContinuousOn (fun p : ℝ × ℝ => V p.1 p.2) (K ×ˢ K))
    (hle : ∀ u ∈ K, ∀ v ∈ K, f u v ∈ K → V (f u v) u ≤ V u v)
    (hlt : ∀ u ∈ K, ∀ v ∈ K, f u v ∈ K → f u v ≠ v → V (f u v) u < V u v)
    (htwo : ∀ p ∈ K, ∀ q ∈ K, f q p = p → f p q = q → p = q)
    (hfin : {e | e ∈ K ∧ f e e = e}.Finite) :
    ∃ L ∈ K, f L L = L ∧ Tendsto x atTop (𝓝 L) := by
  -- continuity along sequences
  have hcont : ∀ g : ℝ → ℝ → ℝ, ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (K ×ˢ K) →
      ∀ (φ : ℕ → ℕ) (p q : ℝ), Tendsto φ atTop atTop →
      Tendsto (fun k => x (φ k + 1)) atTop (𝓝 p) → Tendsto (fun k => x (φ k)) atTop (𝓝 q) →
      Tendsto (fun k => g (x (φ k + 1)) (x (φ k))) atTop (𝓝 (g p q)) := by
    intro g hg φ p q hφ hp hq
    have m1 : ∀ᶠ k in atTop, x (φ k + 1) ∈ K :=
      ((tendsto_add_atTop_nat 1).comp hφ).eventually hx
    have m2 : ∀ᶠ k in atTop, x (φ k) ∈ K := hφ.eventually hx
    have hpK : p ∈ K := hK.isClosed.mem_of_tendsto hp m1
    have hqK : q ∈ K := hK.isClosed.mem_of_tendsto hq m2
    have h := hg (p, q) ⟨hpK, hqK⟩
    refine Tendsto.comp (f := fun k => (x (φ k + 1), x (φ k))) h ?_
    refine tendsto_nhdsWithin_iff.2 ⟨hp.prodMk_nhds hq, ?_⟩
    filter_upwards [m1, m2] with k h1 h2 using ⟨h1, h2⟩
  -- the Lyapunov function converges along the solution
  have hW : ∃ l, Tendsto (fun n => V (x (n + 1)) (x n)) atTop (𝓝 l) := by
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hx.and hrec)
    obtain ⟨m, hm⟩ := (hK.prod hK).bddBelow_image hV
    have hanti : Antitone fun n => V (x (n + N + 1)) (x (n + N)) := by
      refine antitone_nat_of_succ_le fun n => ?_
      have h1 := hN (n + N) (by omega)
      have h2 := (hN (n + N + 1) (by omega)).1
      have h3 := (hN (n + N + 2) (by omega)).1
      have := hle _ h2 _ h1.1 (h1.2 ▸ h3)
      rw [← h1.2] at this
      rw [show n + 1 + N + 1 = n + N + 2 by ring, show n + 1 + N = n + N + 1 by ring]
      exact this
    have hbdd : BddBelow (range fun n => V (x (n + N + 1)) (x (n + N))) := by
      refine ⟨m, ?_⟩
      rintro _ ⟨n, rfl⟩
      exact hm ⟨(x (n + N + 1), x (n + N)),
        ⟨(hN (n + N + 1) (by omega)).1, (hN (n + N) (by omega)).1⟩, rfl⟩
    exact ⟨_, (tendsto_add_atTop_iff_nat (f := fun n => V (x (n + 1)) (x n)) N).1
      (tendsto_atTop_ciInf hanti hbdd)⟩
  obtain ⟨l, hl⟩ := hW
  obtain ⟨L, ⟨hLK, hLf⟩, hL⟩ := tendsto_of_pairs hK hfin hx (by
    intro φ p q hφ hp hq
    have hφ1 : Tendsto (fun k => φ k + 1) atTop atTop := (tendsto_add_atTop_nat 1).comp hφ
    have hφ2 : Tendsto (fun k => φ k + 2) atTop atTop := (tendsto_add_atTop_nat 2).comp hφ
    have hpK : p ∈ K := hK.isClosed.mem_of_tendsto hp (hφ1.eventually hx)
    have hqK : q ∈ K := hK.isClosed.mem_of_tendsto hq (hφ.eventually hx)
    have hr : Tendsto (fun k => x (φ k + 2)) atTop (𝓝 (f p q)) :=
      (hcont f hf φ p q hφ hp hq).congr' ((hφ.eventually hrec).mono fun k hk => hk.symm)
    have hrK : f p q ∈ K := hK.isClosed.mem_of_tendsto hr (hφ2.eventually hx)
    have hs : Tendsto (fun k => x (φ k + 3)) atTop (𝓝 (f (f p q) p)) :=
      (hcont f hf _ _ _ hφ1 hr hp).congr' ((hφ1.eventually hrec).mono fun k hk => hk.symm)
    have hsK : f (f p q) p ∈ K :=
      hK.isClosed.mem_of_tendsto hs (((tendsto_add_atTop_nat 3).comp hφ).eventually hx)
    have v0 : V p q = l := tendsto_nhds_unique (hcont V hV φ _ _ hφ hp hq) (hl.comp hφ)
    have v1 : V (f p q) p = l :=
      tendsto_nhds_unique (hcont V hV _ _ _ hφ1 hr hp) (hl.comp hφ1)
    have v2 : V (f (f p q) p) (f p q) = l :=
      tendsto_nhds_unique (hcont V hV _ _ _ hφ2 hs hr) (hl.comp hφ2)
    have e1 : f p q = q := by
      by_contra h
      exact absurd (hlt p hpK q hqK hrK h) (by rw [v0, v1]; exact lt_irrefl _)
    have e2 : f (f p q) p = p := by
      by_contra h
      exact absurd (hlt _ hrK p hpK hsK h) (by rw [v1, v2]; exact lt_irrefl _)
    rw [e1] at e2
    have hpq : p = q := htwo p hpK q hqK e2 e1
    refine ⟨hpq, hpK, ?_⟩
    rw [← hpq] at e2
    exact e2)
  exact ⟨L, hLK, hLf, hL⟩

/-! ## Elementary facts about the equation -/

/-- A cubic with non-zero leading coefficient has finitely many roots. -/
theorem finite_cubic {a : ℝ} (ha : a ≠ 0) (b c d : ℝ) :
    {t : ℝ | a * t ^ 3 + b * t ^ 2 + c * t + d = 0}.Finite := by
  classical
  let P : Polynomial ℝ := Polynomial.C a * Polynomial.X ^ 3 + Polynomial.C b * Polynomial.X ^ 2
    + Polynomial.C c * Polynomial.X + Polynomial.C d
  have hP : P ≠ 0 := by
    intro h
    have : P.coeff 3 = a := by
      simp [P]
    rw [h] at this
    exact ha (by simpa using this.symm)
  refine (P.roots.toFinset.finite_toSet).subset fun t ht => ?_
  simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP, Polynomial.IsRoot.def]
  simpa [P] using ht

section
variable {α β γ A B C : ℝ}

/-- The denominator is positive at positive arguments. -/
theorem den_pos (hA : 0 ≤ A) (hB : 0 < B) (hC : 0 ≤ C) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    0 < A + B * x * y + C * y := by positivity

/-- **Lemma (P).** There is no proper period-two cycle of positive numbers. -/
theorem period_two (hβ : 0 ≤ β) (hA : 0 ≤ A) (hB : 0 < B) (hC : 0 ≤ C) (hα : 0 ≤ α)
    (h0 : 0 < α ∨ 0 < β) {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (h1 : step α β γ A B C q p = p) (h2 : step α β γ A B C p q = q) : p = q := by
  have hd1 := den_pos hA hB hC hq hp
  have hd2 := den_pos hA hB hC hp hq
  rw [step, div_eq_iff hd1.ne'] at h1
  rw [step, div_eq_iff hd2.ne'] at h2
  have hpq : 0 < p * q := mul_pos hp hq
  have hc : 0 < α + β * (p * q) := by
    rcases h0 with h | h
    · positivity
    · positivity
  have key : (p - q) * (C * (p * q) + (α + β * (p * q))) = 0 := by
    linear_combination p * h2 - q * h1
  rcases mul_eq_zero.1 key with h | h
  · linarith
  · have : 0 ≤ C * (p * q) := by positivity
    linarith

/-- The fixed points are roots of the cubic. -/
theorem step_self_iff (hA : 0 ≤ A) (hB : 0 < B) (hC : 0 ≤ C) {e : ℝ} (he : 0 < e) :
    step α β γ A B C e e = e ↔ B * e ^ 3 + (C - β) * e ^ 2 + (A - γ) * e + -α = 0 := by
  rw [step, div_eq_iff (den_pos hA hB hC he he).ne']
  constructor <;> intro h <;> linear_combination -h

theorem finite_fixed (hA : 0 ≤ A) (hB : 0 < B) (hC : 0 ≤ C) {K : Set ℝ} (hK : ∀ e ∈ K, 0 < e) :
    {e | e ∈ K ∧ step α β γ A B C e e = e}.Finite :=
  (finite_cubic hB.ne' (C - β) (A - γ) (-α)).subset fun e he =>
    (step_self_iff hA hB hC (hK e he.1)).1 he.2

theorem continuousOn_step (hA : 0 ≤ A) (hB : 0 < B) (hC : 0 ≤ C) {K : Set ℝ}
    (hK : ∀ e ∈ K, 0 < e) :
    ContinuousOn (fun p : ℝ × ℝ => step α β γ A B C p.1 p.2) (K ×ˢ K) := by
  unfold step
  refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
  rintro ⟨u, v⟩ ⟨hu, hv⟩
  exact (den_pos hA hB hC (hK u hu) (hK v hv)).ne'

/-- Positive initial values give a positive solution (`α > 0` or `β > 0`). -/
theorem IsSolution.pos {x : ℕ → ℝ} (h : IsSolution α β γ A B C x) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hγ : 0 ≤ γ) (hA : 0 ≤ A) (hB : 0 < B) (hC : 0 ≤ C) (h0 : 0 < α ∨ 0 < β)
    (hx0 : 0 < x 0) (hx1 : 0 < x 1) (n : ℕ) : 0 < x n := by
  have : 0 < x n ∧ 0 < x (n + 1) := by
    induction n with
    | zero => exact ⟨hx0, hx1⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      obtain ⟨h1, h2⟩ := ih
      rw [h n]
      refine div_pos ?_ (den_pos hA hB hC h2 h1)
      rcases h0 with h | h <;> positivity
  exact this.1

end

/-! ## The case `β = 0` -/

section BetaZero
variable {α γ A B C : ℝ}

/-- The Lyapunov function for `β = 0`. -/
noncomputable def V₀ (α γ A B C x y : ℝ) : ℝ :=
  B * x * y + C * (x + y) + α * (1 / x + 1 / y) + (A - γ) * (Real.log x + Real.log y)

theorem one_sub_add_log_le {t : ℝ} (ht : 0 < t) : 1 - t + Real.log t ≤ 0 := by
  linarith [Real.log_le_sub_one_of_pos ht]

theorem one_sub_add_log_lt {t : ℝ} (ht : 0 < t) (h1 : t ≠ 1) : 1 - t + Real.log t < 0 := by
  linarith [Real.log_lt_sub_one_of_pos ht h1]

theorem one_sub_inv_sub_log_le {t : ℝ} (ht : 0 < t) : 1 - t⁻¹ - Real.log t ≤ 0 := by
  have := one_sub_add_log_le (inv_pos.2 ht)
  rw [Real.log_inv] at this
  linarith

theorem one_sub_inv_sub_log_lt {t : ℝ} (ht : 0 < t) (h1 : t ≠ 1) :
    1 - t⁻¹ - Real.log t < 0 := by
  have := one_sub_add_log_lt (inv_pos.2 ht) (by simpa using h1)
  rw [Real.log_inv] at this
  linarith

/-- The change of `V₀` in one step, in closed form. -/
theorem V₀_step (hA : 0 ≤ A) (hB : 0 < B) (hC : 0 ≤ C) {x y z : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < z) (h : step α 0 γ A B C x y = z) :
    V₀ α γ A B C z x - V₀ α γ A B C x y =
      A * (1 - z / y + Real.log (z / y)) + γ * (1 - (z / y)⁻¹ - Real.log (z / y)) := by
  have hd := den_pos hA hB hC hx hy
  rw [step, div_eq_iff hd.ne'] at h
  rw [Real.log_div hz.ne' hy.ne', V₀, V₀]
  have hx' : x = (α + γ * y - A * z - C * y * z) / (B * y * z) := by
    rw [eq_div_iff (by positivity)]
    linear_combination -h
  have key : B * z * x - B * x * y + C * (z - y) + α * (1 / z - 1 / y)
      = A * (1 - z / y) + γ * (1 - (z / y)⁻¹) := by
    rw [hx']
    field_simp
    ring
  linear_combination key

/-- `D log s ≤ ε s + c`. -/
theorem log_absorb {D ε : ℝ} (hD : 0 ≤ D) (hε : 0 < ε) :
    ∃ c, ∀ s, 0 < s → D * Real.log s ≤ ε * s + c := by
  refine ⟨-(D * Real.log (ε / (D + 1))), fun s hs => ?_⟩
  have hδ : 0 < ε / (D + 1) := by positivity
  have h1 := Real.log_le_sub_one_of_pos (mul_pos hδ hs)
  rw [Real.log_mul hδ.ne' hs.ne'] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 hD
  have h3 : D * (ε / (D + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  have h4 := mul_le_mul_of_nonneg_right h3 hs.le
  nlinarith

/-- `V₀` is proper: a bound on `V₀` confines the arguments to a compact interval. -/
theorem V₀_proper (hα : 0 < α) (hB : 0 < B) (hC : 0 ≤ C) (c : ℝ) :
    ∃ a b, 0 < a ∧ ∀ x y, 0 < x → 0 < y → V₀ α γ A B C x y ≤ c → x ∈ Icc a b ∧ y ∈ Icc a b := by
  obtain ⟨c₁, h₁⟩ := log_absorb (abs_nonneg (A - γ)) (half_pos hB)
  obtain ⟨c₂, h₂⟩ := log_absorb (abs_nonneg (A - γ)) (half_pos hα)
  let c' := |c| + |c₁| + 2 * |c₂| + 1
  have hc' : 0 < c' := by positivity
  -- lower bound for `V₀`
  have low : ∀ x y, 0 < x → 0 < y → V₀ α γ A B C x y ≤ c →
      B / 2 * (x * y) + α / 2 * (1 / x + 1 / y) ≤ c' := by
    intro x y hx hy h
    rw [V₀] at h
    have hxy := h₁ (x * y) (mul_pos hx hy)
    have h5 := h₂ (1 / x) (by positivity)
    have h6 := h₂ (1 / y) (by positivity)
    rw [Real.log_mul hx.ne' hy.ne'] at hxy
    rw [one_div, Real.log_inv] at h5 h6
    have hn1 : 0 ≤ C * (x + y) := by positivity
    have hn2 : 0 ≤ B * (x * y) := by positivity
    have hn3 : 0 ≤ α * (1 / x + 1 / y) := by positivity
    simp only [one_div] at h hn3 ⊢
    have a0 := le_abs_self c
    have a1 := le_abs_self c₁
    have a2 := le_abs_self c₂
    have a3 := abs_nonneg c₁
    have a4 := abs_nonneg c₂
    have hc'' : c' = |c| + |c₁| + 2 * |c₂| + 1 := rfl
    rcases le_total 0 (A - γ) with hs | hs
    · rw [abs_of_nonneg hs] at hxy h5 h6
      nlinarith
    · rw [abs_of_nonpos hs] at hxy h5 h6
      nlinarith
  refine ⟨α / (2 * c'), 4 * c' ^ 2 / (B * α), by positivity, fun x y hx hy h => ?_⟩
  have hl := low x y hx hy h
  have hx1 : 0 < 1 / x := by positivity
  have hy1 : 0 < 1 / y := by positivity
  have hxy : 0 < x * y := mul_pos hx hy
  have lowb : ∀ t, 0 < t → α / 2 * (1 / t) ≤ c' → α / (2 * c') ≤ t := by
    intro t ht h
    rw [div_le_iff₀ (by positivity)]
    rw [mul_one_div, div_le_iff₀ ht] at h
    linarith
  have lx : α / (2 * c') ≤ x := lowb x hx (by nlinarith [mul_pos hα hy1, mul_pos hB hxy])
  have ly : α / (2 * c') ≤ y := lowb y hy (by nlinarith [mul_pos hα hx1, mul_pos hB hxy])
  have hprod : B / 2 * (x * y) ≤ c' := by nlinarith [mul_pos hα hx1, mul_pos hα hy1]
  have upb : ∀ s t, 0 < s → α / (2 * c') ≤ t → B / 2 * (s * t) ≤ c' →
      s ≤ 4 * c' ^ 2 / (B * α) := by
    intro s t hs ht h
    rw [le_div_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at ht
    nlinarith [mul_le_mul_of_nonneg_left ht (mul_pos hB hs).le]
  exact ⟨⟨lx, upb x y hx ly hprod⟩, ⟨ly, upb y x hy lx (by rwa [mul_comm y x])⟩⟩

/-- Two positive roots of the equilibrium cubic coincide. -/
theorem root_unique (hα : 0 < α) (hB : 0 < B) (hC : 0 ≤ C) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (h1 : B * s ^ 3 + C * s ^ 2 + (A - γ) * s - α = 0)
    (h2 : B * t ^ 3 + C * t ^ 2 + (A - γ) * t - α = 0) : s = t := by
  have key : (s - t) * (B * s * t * (s + t) + C * s * t + α) = 0 := by
    linear_combination t * h1 - s * h2
  rcases mul_eq_zero.1 key with h | h
  · linarith
  · have : 0 < B * s * t * (s + t) + C * s * t + α := by positivity
    linarith

/-- **Theorem (`β = 0`).** Let `α, B > 0`, `γ, A, C ≥ 0`, `A + γ > 0`. Every solution of
`x (n+2) = (α + γ x n) / (A + B x (n+1) x n + C x n)` with positive initial values converges to a
positive number `L`, the unique positive root of `B t³ + C t² + (A - γ) t - α`. -/
theorem converges_beta_zero (hα : 0 < α) (hγ : 0 ≤ γ) (hA : 0 ≤ A) (hB : 0 < B) (hC : 0 ≤ C)
    (hAγ : 0 < A + γ) {x : ℕ → ℝ} (hx0 : 0 < x 0) (hx1 : 0 < x 1)
    (h : ∀ n, x (n + 2) = (α + γ * x n) / (A + B * x (n + 1) * x n + C * x n)) :
    ∃ L, 0 < L ∧ B * L ^ 3 + C * L ^ 2 + (A - γ) * L - α = 0 ∧
      (∀ t, 0 < t → B * t ^ 3 + C * t ^ 2 + (A - γ) * t - α = 0 → t = L) ∧
      Tendsto x atTop (𝓝 L) := by
  have hsol : IsSolution α 0 γ A B C x := fun n => by simpa using h n
  have hpos := hsol.pos hα.le le_rfl hγ hA hB hC (Or.inl hα) hx0 hx1
  have hrec : ∀ n, step α 0 γ A B C (x (n + 1)) (x n) = x (n + 2) := fun n => (hsol n).symm
  -- one step does not increase `V₀`
  have hle : ∀ u v, 0 < u → 0 < v → 0 < step α 0 γ A B C u v →
      V₀ α γ A B C (step α 0 γ A B C u v) u ≤ V₀ α γ A B C u v := by
    intro u v hu hv hz
    have h1 := V₀_step hA hB hC hu hv hz rfl
    have h2 := mul_nonpos_of_nonneg_of_nonpos hA (one_sub_add_log_le (div_pos hz hv))
    have h3 := mul_nonpos_of_nonneg_of_nonpos hγ (one_sub_inv_sub_log_le (div_pos hz hv))
    linarith
  have hlt : ∀ u v, 0 < u → 0 < v → 0 < step α 0 γ A B C u v → step α 0 γ A B C u v ≠ v →
      V₀ α γ A B C (step α 0 γ A B C u v) u < V₀ α γ A B C u v := by
    intro u v hu hv hz hne
    have h1 := V₀_step hA hB hC hu hv hz rfl
    have hne' : step α 0 γ A B C u v / v ≠ 1 := by rwa [Ne, div_eq_one_iff_eq hv.ne']
    have h2 := mul_nonpos_of_nonneg_of_nonpos hA (one_sub_add_log_le (div_pos hz hv))
    have h3 := mul_nonpos_of_nonneg_of_nonpos hγ (one_sub_inv_sub_log_le (div_pos hz hv))
    rcases hA.lt_or_eq with hA' | hA'
    · have := mul_neg_of_pos_of_neg hA' (one_sub_add_log_lt (div_pos hz hv) hne')
      linarith
    · have hγ' : 0 < γ := by linarith
      have := mul_neg_of_pos_of_neg hγ' (one_sub_inv_sub_log_lt (div_pos hz hv) hne')
      linarith
  have hbd : ∀ n, V₀ α γ A B C (x (n + 1)) (x n) ≤ V₀ α γ A B C (x 1) (x 0) := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      have := hle _ _ (hpos (n + 1)) (hpos n) (by rw [hrec]; exact hpos _)
      rw [hrec] at this
      exact this.trans ih
  obtain ⟨a, b, ha, hab⟩ :=
    V₀_proper (α := α) (γ := γ) (A := A) (B := B) (C := C) hα hB hC (V₀ α γ A B C (x 1) (x 0))
  have hK : ∀ e ∈ Icc a b, 0 < e := fun e he => ha.trans_le he.1
  obtain ⟨L, hL, hfix, hlim⟩ := tendsto_of_lyapunov (K := Icc a b) isCompact_Icc
    (f := step α 0 γ A B C) (V := V₀ α γ A B C) (x := x)
    (Eventually.of_forall fun n => (hab _ _ (hpos (n + 1)) (hpos n) (hbd n)).2)
    (Eventually.of_forall fun n => (hrec n).symm)
    (continuousOn_step hA hB hC hK)
    (by
      unfold V₀
      have h1 : ∀ p ∈ Icc a b ×ˢ Icc a b, (p : ℝ × ℝ).1 ≠ 0 := fun p hp => (hK _ hp.1).ne'
      have h2 : ∀ p ∈ Icc a b ×ˢ Icc a b, (p : ℝ × ℝ).2 ≠ 0 := fun p hp => (hK _ hp.2).ne'
      fun_prop (disch := assumption))
    (fun u hu v hv hz => hle u v (hK u hu) (hK v hv) (hK _ hz))
    (fun u hu v hv hz hne => hlt u v (hK u hu) (hK v hv) (hK _ hz) hne)
    (fun p hp q hq h1 h2 => period_two le_rfl hA hB hC hα.le (Or.inl hα) (hK p hp) (hK q hq) h1 h2)
    (finite_fixed hA hB hC hK)
  have hL0 := hK L hL
  have hcub := (step_self_iff hA hB hC hL0).1 hfix
  have hcub' : B * L ^ 3 + C * L ^ 2 + (A - γ) * L - α = 0 := by linear_combination hcub
  exact ⟨L, hL0, hcub', fun t ht h => root_unique hα hB hC ht hL0 h hcub', hlim⟩

end BetaZero

/-! ### The three conjectures with `β = 0`

A. M. Amleh, E. Camouzis, G. Ladas, *On the dynamics of a rational difference equation, Part 2*,
Int. J. Difference Equ. 3 (2008), 195-225. In the paper the parameters named in an equation are
positive, and the solutions are those with non-negative initial values for which all denominators are
positive ("every solution") or those with positive terms ("every positive solution"). The paper's
`x₋₁, x₀, x₁, …` are `x 0, x 1, x 2, …` here. -/

/-- **Conjecture 4.3** (Equation #15). Every solution of
`xₙ₊₁ = (α + xₙ₋₁) / ((1 + B xₙ) xₙ₋₁)` has a finite limit. -/
theorem conjecture_4_3 (α B : ℝ) (hα : 0 < α) (hB : 0 < B) (x : ℕ → ℝ)
    (hx0 : 0 ≤ x 0) (hx1 : 0 ≤ x 1) (hden : ∀ n, 0 < (1 + B * x (n + 1)) * x n)
    (h : ∀ n, x (n + 2) = (α + x n) / ((1 + B * x (n + 1)) * x n)) :
    ∃ L, Tendsto x atTop (𝓝 L) := by
  have p0 : 0 < x 0 := hx0.lt_of_ne fun h0 => by simpa [← h0] using hden 0
  have p1 : 0 < x 1 := hx1.lt_of_ne fun h0 => by simpa [← h0] using hden 1
  obtain ⟨L, -, -, -, hL⟩ := converges_beta_zero (α := α) (γ := 1) (A := 0) (B := B) (C := 1) hα
    zero_le_one le_rfl hB zero_le_one (by norm_num) p0 p1 fun n => by
      rw [h n]; congr 1 <;> ring
  exact ⟨L, hL⟩

/-- **Conjecture 7.1** (Equation #18). Every solution of
`xₙ₊₁ = α / (1 + xₙ xₙ₋₁ + C xₙ₋₁)` has a finite limit. -/
theorem conjecture_7_1 (α C : ℝ) (hα : 0 < α) (hC : 0 < C) (x : ℕ → ℝ)
    (_hx0 : 0 ≤ x 0) (_hx1 : 0 ≤ x 1) (hden : ∀ n, 0 < 1 + x (n + 1) * x n + C * x n)
    (h : ∀ n, x (n + 2) = α / (1 + x (n + 1) * x n + C * x n)) :
    ∃ L, Tendsto x atTop (𝓝 L) := by
  have p2 : 0 < x 2 := by rw [h 0]; exact div_pos hα (hden 0)
  have p3 : 0 < x 3 := by rw [h 1]; exact div_pos hα (hden 1)
  obtain ⟨L, -, -, -, hL⟩ := converges_beta_zero (α := α) (γ := 0) (A := 1) (B := 1) (C := C) hα
    le_rfl zero_le_one zero_lt_one hC.le (by norm_num) (x := fun n => x (n + 2)) p2 p3 fun n => by
      rw [h (n + 2), show n + 1 + 2 = n + 2 + 1 by ring]; congr 1 <;> ring
  exact ⟨L, (tendsto_add_atTop_iff_nat 2).1 hL⟩

/-- **Conjecture 14.1** (Equation #25). Every positive solution of
`xₙ₊₁ = (α + γ xₙ₋₁) / (1 + B xₙ xₙ₋₁ + xₙ₋₁)` has a finite limit. -/
theorem conjecture_14_1 (α γ B : ℝ) (hα : 0 < α) (hγ : 0 < γ) (hB : 0 < B) (x : ℕ → ℝ)
    (hpos : ∀ n, 0 < x n)
    (h : ∀ n, x (n + 2) = (α + γ * x n) / (1 + B * x (n + 1) * x n + x n)) :
    ∃ L, Tendsto x atTop (𝓝 L) := by
  obtain ⟨L, -, -, -, hL⟩ := converges_beta_zero (α := α) (γ := γ) (A := 1) (B := B) (C := 1) hα
    hγ.le zero_le_one hB zero_le_one (by linarith) (hpos 0) (hpos 1) fun n => by
      rw [h n, one_mul]
  exact ⟨L, hL⟩

/-! ## `β > 0`, normalised to `B = 1`; the parameter `β` is then called `b`

With `a' = α - b A` and `c' = γ - b C` one has `f(x,y) - b = (a' + c' y) / D`. The four sign patterns
of `a'` and `c'` are the four cases. -/

section Normalised
variable {α b γ A C : ℝ}

/-- `(f(x,y) - b) D = (α - b A) + (γ - b C) y`. -/
theorem step_sub_b (hA : 0 ≤ A) (hC : 0 ≤ C) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    step α b γ A 1 C x y - b = ((α - b * A) + (γ - b * C) * y) / (A + 1 * x * y + C * y) := by
  have hd := den_pos hA one_pos hC hx hy
  rw [step, eq_div_iff hd.ne', sub_mul, div_mul_cancel₀ _ hd.ne']
  ring

/-! ### Case I: `α ≥ b A` and `γ ≥ b C` -/

/-- The Lyapunov function of Case I, on `x, y > b`. -/
noncomputable def V₁ (α b γ A C x y : ℝ) : ℝ :=
  x * y + C * (x + y) + α / b * (Real.log x + Real.log y)
    - (α - b * A + b * (γ - b * C)) / b * (Real.log (x - b) + Real.log (y - b))

/-- The change of `V₁` in one step, in closed form. -/
theorem V₁_step (hb : 0 < b) (hA : 0 ≤ A) (hC : 0 ≤ C) {x y z : ℝ} (hx : b < x) (hy : b < y)
    (hz : b < z) (h : step α b γ A 1 C x y = z) :
    V₁ α b γ A C z x - V₁ α b γ A C x y =
      A * (1 - z / y + Real.log (z / y))
      + (γ - b * C) * (1 - ((z - b) / (y - b))⁻¹ - Real.log ((z - b) / (y - b)))
      + (α - b * A) / b *
        (1 - (z / y) / ((z - b) / (y - b)) + Real.log ((z / y) / ((z - b) / (y - b)))) := by
  have hx0 := hb.trans hx
  have hy0 := hb.trans hy
  have hz0 := hb.trans hz
  have hyb := sub_pos.2 hy
  have hzb := sub_pos.2 hz
  have hd := den_pos hA one_pos hC hx0 hy0
  rw [step, div_eq_iff hd.ne'] at h
  have ht : 0 < z / y := div_pos hz0 hy0
  have hu : 0 < (z - b) / (y - b) := div_pos hzb hyb
  rw [Real.log_div ht.ne' hu.ne', Real.log_div hz0.ne' hy0.ne', Real.log_div hzb.ne' hyb.ne',
    V₁, V₁]
  have hx' : x = (α + γ * y - A * z - C * y * z) / (y * (z - b)) := by
    rw [eq_div_iff (by positivity)]
    linear_combination -h
  have key : z * x - x * y + C * (z - y)
      = A * (1 - z / y) + (γ - b * C) * (1 - ((z - b) / (y - b))⁻¹)
        + (α - b * A) / b * (1 - (z / y) / ((z - b) / (y - b))) := by
    rw [hx']
    have := hzb.ne'
    have := hyb.ne'
    field_simp
    ring
  have hα : α / b = A + (α - b * A) / b := by field_simp; ring
  have hκ : (α - b * A + b * (γ - b * C)) / b = (α - b * A) / b + (γ - b * C) := by field_simp
  rw [hα, hκ]
  linear_combination key

/-- **Case I.** -/
theorem case_I (hb : 0 < b) (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (ha' : 0 ≤ α - b * A) (hc' : 0 ≤ γ - b * C) {x : ℕ → ℝ} (hx0 : 0 < x 0) (hx1 : 0 < x 1)
    (hsol : IsSolution α b γ A 1 C x) : ∃ L, Tendsto x atTop (𝓝 L) := by
  have hpos := hsol.pos hα hb.le hγ hA one_pos hC (Or.inr hb) hx0 hx1
  have hrec : ∀ n, step α b γ A 1 C (x (n + 1)) (x n) = x (n + 2) := fun n => (hsol n).symm
  have hsub : ∀ n, x (n + 2) - b = ((α - b * A) + (γ - b * C) * x n) /
      (A + 1 * x (n + 1) * x n + C * x n) := fun n => by
    rw [← hrec]; exact step_sub_b hA hC (hpos _) (hpos _)
  by_cases h00 : α - b * A = 0 ∧ γ - b * C = 0
  · refine ⟨b, (tendsto_add_atTop_iff_nat 2).1 ?_⟩
    have : (fun n => x (n + 2)) = fun _ => b := by
      funext n
      have := hsub n
      rw [h00.1, h00.2] at this
      simp only [zero_mul, add_zero, zero_div] at this
      linarith
    rw [this]
    exact tendsto_const_nhds
  have hs : ∀ y, 0 < y → 0 < (α - b * A) + (γ - b * C) * y := by
    intro y hy
    rcases ha'.lt_or_eq with h | h
    · positivity
    · have : 0 < γ - b * C := lt_of_le_of_ne hc' fun h' => h00 ⟨h.symm, h'.symm⟩
      positivity
  have hgt : ∀ n, b < x (n + 2) := fun n => by
    have := hsub n
    have h2 := div_pos (hs _ (hpos n)) (den_pos hA one_pos hC (hpos (n + 1)) (hpos n))
    linarith
  set M := b + (α - b * A) / b ^ 2 + (γ - b * C) / b with hM
  have hbM : b ≤ M := by
    have : 0 ≤ (α - b * A) / b ^ 2 := by positivity
    have : 0 ≤ (γ - b * C) / b := by positivity
    linarith
  have hM0 : 0 < M := hb.trans_le hbM
  have hup : ∀ n, x (n + 4) ≤ M := fun n => by
    have h1 : b < x (n + 2) := hgt n
    have h2 : b < x (n + 3) := hgt (n + 1)
    have p1 := hpos (n + 2)
    have p2 := hpos (n + 3)
    have h3 : x (n + 4) - b = _ := hsub (n + 2)
    have hd := den_pos hA one_pos hC (x := x (n + 2 + 1)) (hpos (n + 3)) p1
    have : x (n + 4) - b ≤ (α - b * A) / b ^ 2 + (γ - b * C) / b := by
      rw [h3, div_le_iff₀ hd]
      have hprod : b ^ 2 ≤ x (n + 3) * x (n + 2) := by nlinarith
      have hD : x (n + 3) * x (n + 2) ≤ A + 1 * x (n + 2 + 1) * x (n + 2) + C * x (n + 2) := by
        have : 0 ≤ C * x (n + 2) := by positivity
        have e : x (n + 2 + 1) = x (n + 3) := rfl
        rw [e]; linarith
      have e1 : α - b * A ≤ (α - b * A) / b ^ 2 * (x (n + 3) * x (n + 2)) := by
        calc α - b * A = (α - b * A) / b ^ 2 * b ^ 2 := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left hprod (by positivity)
      have e2 : (γ - b * C) * x (n + 2) ≤ (γ - b * C) / b * (x (n + 3) * x (n + 2)) := by
        calc (γ - b * C) * x (n + 2) = (γ - b * C) / b * (b * x (n + 2)) := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      calc _ ≤ ((α - b * A) / b ^ 2 + (γ - b * C) / b) * (x (n + 3) * x (n + 2)) := by linarith
        _ ≤ _ := mul_le_mul_of_nonneg_left hD (by positivity)
    linarith
  set δ := ((α - b * A) + (γ - b * C) * b) / (A + M * M + C * M) with hδ
  have hδ0 : 0 < δ := div_pos (hs b hb) (by positivity)
  have hlow : ∀ n, b + δ ≤ x (n + 6) := fun n => by
    have h3 : x (n + 6) - b = _ := hsub (n + 4)
    have p1 := hpos (n + 4)
    have p2 := hpos (n + 5)
    have u1 : x (n + 4) ≤ M := hup n
    have u2 : x (n + 5) ≤ M := hup (n + 1)
    have : δ ≤ x (n + 6) - b := by
      rw [h3, hδ]
      have e : x (n + 4 + 1) = x (n + 5) := rfl
      rw [e]
      refine div_le_div₀ (hs _ p1).le ?_ (by positivity) ?_
      · have : b < x (n + 4) := hgt (n + 2)
        nlinarith
      · have := mul_le_mul u2 u1 p1.le hM0.le
        have := mul_le_mul_of_nonneg_left u1 hC
        linarith
    linarith
  have hK : ∀ e ∈ Icc (b + δ) M, b < e := fun e he => by linarith [he.1]
  have hK0 : ∀ e ∈ Icc (b + δ) M, 0 < e := fun e he => hb.trans (hK e he)
  have hstep := fun u hu v hv (hz : step α b γ A 1 C u v ∈ Icc (b + δ) M) =>
    V₁_step hb hA hC (hK u hu) (hK v hv) (hK _ hz) rfl
  have hab : 0 ≤ (α - b * A) / b := by positivity
  obtain ⟨L, -, -, hlim⟩ := tendsto_of_lyapunov (K := Icc (b + δ) M) isCompact_Icc
    (f := step α b γ A 1 C) (V := V₁ α b γ A C) (x := x)
    (by
      filter_upwards [eventually_ge_atTop 6] with n hn
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      exact ⟨hlow m, hup (m + 2)⟩)
    (Eventually.of_forall fun n => (hrec n).symm)
    (continuousOn_step hA one_pos hC hK0)
    (by
      unfold V₁
      have h1 : ∀ p ∈ Icc (b + δ) M ×ˢ Icc (b + δ) M, (p : ℝ × ℝ).1 ≠ 0 :=
        fun p hp => (hK0 _ hp.1).ne'
      have h2 : ∀ p ∈ Icc (b + δ) M ×ˢ Icc (b + δ) M, (p : ℝ × ℝ).2 ≠ 0 :=
        fun p hp => (hK0 _ hp.2).ne'
      have h3 : ∀ p ∈ Icc (b + δ) M ×ˢ Icc (b + δ) M, (p : ℝ × ℝ).1 - b ≠ 0 :=
        fun p hp => (sub_pos.2 (hK _ hp.1)).ne'
      have h4 : ∀ p ∈ Icc (b + δ) M ×ˢ Icc (b + δ) M, (p : ℝ × ℝ).2 - b ≠ 0 :=
        fun p hp => (sub_pos.2 (hK _ hp.2)).ne'
      fun_prop (disch := assumption))
    (by
      intro u hu v hv hz
      have h1 := hstep u hu v hv hz
      have ht := div_pos (hK0 _ hz) (hK0 v hv)
      have hu' := div_pos (sub_pos.2 (hK _ hz)) (sub_pos.2 (hK v hv))
      have k1 := mul_nonpos_of_nonneg_of_nonpos hA (one_sub_add_log_le ht)
      have k2 := mul_nonpos_of_nonneg_of_nonpos hc' (one_sub_inv_sub_log_le hu')
      have k3 := mul_nonpos_of_nonneg_of_nonpos hab (one_sub_add_log_le (div_pos ht hu'))
      linarith)
    (by
      intro u hu v hv hz hne
      have h1 := hstep u hu v hv hz
      have hv0 := hK0 v hv
      have hvb := sub_pos.2 (hK v hv)
      have hzb := sub_pos.2 (hK _ hz)
      have ht := div_pos (hK0 _ hz) hv0
      have hu' := div_pos hzb hvb
      have k1 := mul_nonpos_of_nonneg_of_nonpos hA (one_sub_add_log_le ht)
      have k2 := mul_nonpos_of_nonneg_of_nonpos hc' (one_sub_inv_sub_log_le hu')
      have k3 := mul_nonpos_of_nonneg_of_nonpos hab (one_sub_add_log_le (div_pos ht hu'))
      rcases hc'.lt_or_eq with h | h
      · have := mul_neg_of_pos_of_neg h (one_sub_inv_sub_log_lt hu' (by
          rw [Ne, div_eq_one_iff_eq hvb.ne']; intro h'; exact hne (by linarith)))
        linarith
      · have h' : 0 < α - b * A := lt_of_le_of_ne ha' fun h' => h00 ⟨h'.symm, h.symm⟩
        have := mul_neg_of_pos_of_neg (div_pos h' hb)
          (one_sub_add_log_lt (div_pos ht hu') (by
            rw [Ne, div_eq_one_iff_eq hu'.ne', div_eq_div_iff hv0.ne' hvb.ne']
            intro h''
            exact hne (mul_left_cancel₀ hb.ne' (by linear_combination -h''))))
        linarith)
    (fun p hp q hq h1 h2 =>
      period_two hb.le hA one_pos hC hα (Or.inr hb) (hK0 p hp) (hK0 q hq) h1 h2)
    (finite_fixed hA one_pos hC hK0)
  exact ⟨L, hlim⟩

end Normalised

/-! ## Tools for Cases II, III and IV -/

/-- For a sequence `x (n+2) = f (x (n+1)) (x n)` in a compact interval there are `I ≤ S` (the lower
and the upper limit) which finally enclose the sequence up to any `ε`, and both are values of `f` at
points of `[I, S]²`. -/
theorem exists_extreme_values {a b : ℝ} {f : ℝ → ℝ → ℝ} {x : ℕ → ℝ}
    (hx : ∀ᶠ n in atTop, x n ∈ Icc a b)
    (hrec : ∀ᶠ n in atTop, x (n + 2) = f (x (n + 1)) (x n))
    (hf : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (Icc a b ×ˢ Icc a b)) :
    ∃ I S, a ≤ I ∧ I ≤ S ∧ S ≤ b ∧
      (∀ ε, 0 < ε → ∀ᶠ n in atTop, I - ε < x n ∧ x n < S + ε) ∧
      (∃ u ∈ Icc I S, ∃ v ∈ Icc I S, f u v = S) ∧
      (∃ u ∈ Icc I S, ∃ v ∈ Icc I S, f u v = I) := by
  have hK : IsCompact (Icc a b) := isCompact_Icc
  let W : Set ℝ := {p | MapClusterPt p atTop x}
  have hWcl : IsClosed W := isClosed_setOfPred_clusterPt
  have hWK : W ⊆ Icc a b := fun p hp => by
    obtain ⟨ψ, hψ, hψl⟩ := MapClusterPt.tendsto_subseq hp
    exact hK.isClosed.mem_of_tendsto hψl (hψ.tendsto_atTop.eventually hx)
  have hWc : IsCompact W := hK.of_isClosed_subset hWcl hWK
  have hWne : W.Nonempty := by
    obtain ⟨p, -, hp⟩ := hK.exists_mapClusterPt_of_frequently hx.frequently
    exact ⟨p, hp⟩
  have hval : ∀ p ∈ W, ∃ u ∈ W, ∃ v ∈ W, f u v = p := by
    intro p hp
    obtain ⟨ψ, hψ, hψl⟩ := MapClusterPt.tendsto_subseq hp
    let φ : ℕ → ℕ := fun k => ψ (k + 2) - 2
    have hφ2 : ∀ k, φ k + 2 = ψ (k + 2) := fun k => by
      have := hψ.id_le (k + 2)
      simp only [id] at this
      simp only [φ]; omega
    have hφ : Tendsto φ atTop atTop := by
      refine tendsto_atTop_mono (fun k => ?_) tendsto_id
      have := hψ.id_le (k + 2)
      simp only [id, φ] at this ⊢; omega
    have hφ1 : Tendsto (fun k => φ k + 1) atTop atTop := (tendsto_add_atTop_nat 1).comp hφ
    have hlim2 : Tendsto (fun k => x (φ k + 2)) atTop (𝓝 p) := by
      simp only [hφ2]
      exact hψl.comp (tendsto_add_atTop_nat 2)
    have hmem : ∀ᶠ k in atTop, (x (φ k + 1), x (φ k)) ∈ Icc a b ×ˢ Icc a b := by
      filter_upwards [hφ1.eventually hx, hφ.eventually hx] with k h1 h2 using ⟨h1, h2⟩
    obtain ⟨⟨u, v⟩, huv, χ, hχ, hlim⟩ := (hK.prod hK).tendsto_subseq' hmem.frequently
    have hχt := hχ.tendsto_atTop
    have hu : Tendsto (fun k => x (φ (χ k) + 1)) atTop (𝓝 u) := (continuous_fst.tendsto _).comp hlim
    have hv : Tendsto (fun k => x (φ (χ k))) atTop (𝓝 v) := (continuous_snd.tendsto _).comp hlim
    refine ⟨u, hu.mapClusterPt.of_comp (hφ1.comp hχt), v, hv.mapClusterPt.of_comp (hφ.comp hχt), ?_⟩
    have h1 : Tendsto (fun k => f (x (φ (χ k) + 1)) (x (φ (χ k)))) atTop (𝓝 (f u v)) := by
      refine Tendsto.comp (f := fun k => (x (φ (χ k) + 1), x (φ (χ k)))) (hf (u, v) huv) ?_
      exact tendsto_nhdsWithin_iff.2 ⟨hlim, hχt.eventually hmem⟩
    have h2 : Tendsto (fun k => f (x (φ (χ k) + 1)) (x (φ (χ k)))) atTop (𝓝 p) :=
      (hlim2.comp hχt).congr' (((hφ.comp hχt).eventually hrec).mono fun k hk => hk)
    exact tendsto_nhds_unique h1 h2
  have hS := hWc.sSup_mem hWne
  have hI := hWc.sInf_mem hWne
  have hWIS : ∀ p ∈ W, p ∈ Icc (sInf W) (sSup W) := fun p hp =>
    ⟨csInf_le hWc.bddBelow hp, le_csSup hWc.bddAbove hp⟩
  refine ⟨sInf W, sSup W, (hWK hI).1, (hWIS _ hS).1, (hWK hS).2, ?_, ?_, ?_⟩
  · intro ε hε
    have h1 : ∀ᶠ n in atTop, sInf W - ε < x n := by
      by_contra hcon
      rw [not_eventually] at hcon
      obtain ⟨p, hpK, hp⟩ := (hK.inter_right (isClosed_Iic (a := sInf W - ε)))
        |>.exists_mapClusterPt_of_frequently (f := x)
          ((hcon.and_eventually hx).mono fun n hn => ⟨hn.2, not_lt.1 hn.1⟩)
      have h3 : p ≤ sInf W - ε := hpK.2
      linarith [(hWIS p hp).1]
    have h2 : ∀ᶠ n in atTop, x n < sSup W + ε := by
      by_contra hcon
      rw [not_eventually] at hcon
      obtain ⟨p, hpK, hp⟩ := (hK.inter_right (isClosed_Ici (a := sSup W + ε)))
        |>.exists_mapClusterPt_of_frequently (f := x)
          ((hcon.and_eventually hx).mono fun n hn => ⟨hn.2, not_lt.1 hn.1⟩)
      have h3 : sSup W + ε ≤ p := hpK.2
      linarith [(hWIS p hp).2]
    exact h1.and h2
  · obtain ⟨u, hu, v, hv, h⟩ := hval _ hS
    exact ⟨u, hWIS u hu, v, hWIS v hv, h⟩
  · obtain ⟨u, hu, v, hv, h⟩ := hval _ hI
    exact ⟨u, hWIS u hu, v, hWIS v hv, h⟩

/-- If the two bounds `I`, `S` coincide, the sequence converges. -/
theorem tendsto_of_bounds {x : ℕ → ℝ} {I S : ℝ} (hSI : S ≤ I)
    (h : ∀ ε, 0 < ε → ∀ᶠ n in atTop, I - ε < x n ∧ x n < S + ε) :
    Tendsto x atTop (𝓝 I) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h ε hε] with n hn
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [hn.1, hn.2]

/-- A continuous function on an open interval has an antiderivative there. -/
theorem exists_antideriv {J : Set ℝ} (hJ : IsOpen J) (hJc : J.OrdConnected) {M : ℝ → ℝ}
    (hM : ContinuousOn M J) : ∃ G : ℝ → ℝ, ∀ s ∈ J, HasDerivAt G (M s) s := by
  rcases J.eq_empty_or_nonempty with rfl | ⟨c, hc⟩
  · exact ⟨0, fun s hs => absurd hs (notMem_empty s)⟩
  · exact ⟨fun s => ∫ t in c..s, M t, fun s hs =>
      intervalIntegral.integral_hasDerivAt_right
        ((hM.mono (hJc.uIcc_subset hc hs)).intervalIntegrable)
        (hM.stronglyMeasurableAtFilter hJ s hs) (hM.continuousAt (hJ.mem_nhds hs))⟩

section
variable {α b γ A C : ℝ}

theorem step_sub_x (hA : 0 ≤ A) (hC : 0 ≤ C) {x x' y : ℝ} (hx : 0 < x) (hx' : 0 < x')
    (hy : 0 < y) : step α b γ A 1 C x' y - step α b γ A 1 C x y =
      ((α - b * A) + (γ - b * C) * y) * y * (x - x') /
        ((A + 1 * x' * y + C * y) * (A + 1 * x * y + C * y)) := by
  have h1 := (den_pos hA one_pos hC hx hy).ne'
  have h2 := (den_pos hA one_pos hC hx' hy).ne'
  rw [step, step, div_sub_div _ _ h2 h1]
  congr 1
  ring

theorem step_sub_y (hA : 0 ≤ A) (hC : 0 ≤ C) {x y y' : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hy' : 0 < y') : step α b γ A 1 C x y' - step α b γ A 1 C x y =
      ((α - b * A) * x + (α * C - γ * A)) * (y - y') /
        ((A + 1 * x * y' + C * y') * (A + 1 * x * y + C * y)) := by
  have h1 := (den_pos hA one_pos hC hx hy).ne'
  have h2 := (den_pos hA one_pos hC hx hy').ne'
  rw [step, step, div_sub_div _ _ h2 h1]
  congr 1
  ring

/-- `f` is non-increasing in `x` where `a' + c' y ≥ 0`. -/
theorem step_anti_x (hA : 0 ≤ A) (hC : 0 ≤ C) {x x' y : ℝ} (hx : 0 < x) (hxx : x ≤ x')
    (hy : 0 < y) (h : 0 ≤ (α - b * A) + (γ - b * C) * y) :
    step α b γ A 1 C x' y ≤ step α b γ A 1 C x y := by
  have hx' := hx.trans_le hxx
  have := step_sub_x (α := α) (b := b) (γ := γ) hA hC hx hx' hy
  have h2 := div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg h hy.le) (sub_nonpos.2 hxx))
    (mul_pos (den_pos hA one_pos hC hx' hy) (den_pos hA one_pos hC hx hy)).le
  linarith

/-- `f` is non-decreasing in `x` where `a' + c' y ≤ 0`. -/
theorem step_mono_x (hA : 0 ≤ A) (hC : 0 ≤ C) {x x' y : ℝ} (hx : 0 < x) (hxx : x ≤ x')
    (hy : 0 < y) (h : (α - b * A) + (γ - b * C) * y ≤ 0) :
    step α b γ A 1 C x y ≤ step α b γ A 1 C x' y := by
  have hx' := hx.trans_le hxx
  have := step_sub_x (α := α) (b := b) (γ := γ) hA hC hx hx' hy
  have h2 := div_nonneg
    (mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonpos_of_nonneg h hy.le) (sub_nonpos.2 hxx))
    (mul_pos (den_pos hA one_pos hC hx' hy) (den_pos hA one_pos hC hx hy)).le
  linarith

/-- `f` is non-increasing in `y` where `a' x + (α C - γ A) ≥ 0`. -/
theorem step_anti_y (hA : 0 ≤ A) (hC : 0 ≤ C) {x y y' : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hyy : y ≤ y') (h : 0 ≤ (α - b * A) * x + (α * C - γ * A)) :
    step α b γ A 1 C x y' ≤ step α b γ A 1 C x y := by
  have hy' := hy.trans_le hyy
  have := step_sub_y (α := α) (b := b) (γ := γ) hA hC hx hy hy'
  have h2 := div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos h (sub_nonpos.2 hyy))
    (mul_pos (den_pos hA one_pos hC hx hy') (den_pos hA one_pos hC hx hy)).le
  linarith

/-- `f` is non-decreasing in `y` where `a' x + (α C - γ A) ≤ 0`. -/
theorem step_mono_y (hA : 0 ≤ A) (hC : 0 ≤ C) {x y y' : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hyy : y ≤ y') (h : (α - b * A) * x + (α * C - γ * A) ≤ 0) :
    step α b γ A 1 C x y ≤ step α b γ A 1 C x y' := by
  have hy' := hy.trans_le hyy
  have := step_sub_y (α := α) (b := b) (γ := γ) hA hC hx hy hy'
  have h2 := div_nonneg
    (mul_nonneg_of_nonpos_of_nonpos h (sub_nonpos.2 hyy))
    (mul_pos (den_pos hA one_pos hC hx hy') (den_pos hA one_pos hC hx hy)).le
  linarith

/-- From `S ≤ f(S,I)` and `f(I,S) ≤ I` it follows that `S ≤ I`. -/
theorem squeeze_mixed (hγ : 0 ≤ γ) (hA : 0 ≤ A) (hC : 0 ≤ C) {I S : ℝ} (hI : 0 < I) (hS : 0 < S)
    (h1 : S ≤ step α b γ A 1 C S I) (h2 : step α b γ A 1 C I S ≤ I) : S ≤ I := by
  rw [step, le_div_iff₀ (den_pos hA one_pos hC hS hI)] at h1
  rw [step, div_le_iff₀ (den_pos hA one_pos hC hI hS)] at h2
  have h3 : (S - I) * (A + S * I + γ) ≤ 0 := by nlinarith
  have h4 : 0 < A + S * I + γ := by positivity
  by_contra h
  exact absurd (mul_pos (sub_pos.2 (not_le.1 h)) h4) (not_lt.2 h3)

/-- From `S ≤ f(I,I)` and `f(I,S) ≤ I` it follows that `S ≤ I`. -/
theorem squeeze_low (hb : 0 < b) (hγ : 0 ≤ γ) (hA : 0 ≤ A) (hC : 0 ≤ C) {I S : ℝ} (hI : 0 < I)
    (hS : 0 < S) (h1 : S ≤ step α b γ A 1 C I I) (h2 : step α b γ A 1 C I S ≤ I) : S ≤ I := by
  rw [step, le_div_iff₀ (den_pos hA one_pos hC hI hI)] at h1
  rw [step, div_le_iff₀ (den_pos hA one_pos hC hI hS)] at h2
  have h3 : (S - I) * (A + b * I + γ) ≤ 0 := by nlinarith
  have h4 : 0 < A + b * I + γ := by positivity
  by_contra h
  exact absurd (mul_pos (sub_pos.2 (not_le.1 h)) h4) (not_lt.2 h3)

end

/-! ### Case IV: `a = α - b A > 0` and `g = b C - γ > 0`

`y₀ = a / g`; the interval `J` is `{s | b < s, s < y₀, A s < α}`. -/

/-- `pt(s) = (α - A s)(1 - s/y₀) / (s (s - b))` times `1/a` (with `a = α - b A`). -/
noncomputable def pt (α b A a g s : ℝ) : ℝ := (α - A * s) * (a - g * s) / (a * s * (s - b))

/-- `θ(s) = (1 - b/s) / (1 - s/y₀)`. -/
noncomputable def th (b a g s : ℝ) : ℝ := a * (s - b) / (s * (a - g * s))

/-- `M = pt` where `θ ≤ 1`, and `M = g/b - θ (g/b - pt)` where `θ ≥ 1`. -/
noncomputable def MM (α b A a g s : ℝ) : ℝ :=
  pt α b A a g s - max (th b a g s - 1) 0 * (g / b - pt α b A a g s)

/-- The interval `J`. -/
def JJ (α b A a g : ℝ) : Set ℝ := {s | b < s ∧ g * s < a ∧ A * s < α}

theorem isOpen_JJ (α b A a g : ℝ) : IsOpen (JJ α b A a g) :=
  (isOpen_lt continuous_const continuous_id).inter
    ((isOpen_lt (continuous_const.mul continuous_id) continuous_const).inter
      (isOpen_lt (continuous_const.mul continuous_id) continuous_const))

theorem ordConnected_JJ {α b A a g : ℝ} (hg : 0 ≤ g) (hA : 0 ≤ A) :
    (JJ α b A a g).OrdConnected := by
  refine ⟨fun u hu v hv s hs => ⟨hu.1.trans_le hs.1, ?_, ?_⟩⟩
  · exact (mul_le_mul_of_nonneg_left hs.2 hg).trans_lt hv.2.1
  · exact (mul_le_mul_of_nonneg_left hs.2 hA).trans_lt hv.2.2

section
variable {α b A a g : ℝ}

theorem continuousOn_MM (hb : 0 < b) (ha : 0 < a) :
    ContinuousOn (MM α b A a g) (JJ α b A a g) := by
  have h1 : ∀ s ∈ JJ α b A a g, a * s * (s - b) ≠ 0 := fun s hs =>
    (mul_pos (mul_pos ha (hb.trans hs.1)) (sub_pos.2 hs.1)).ne'
  have h2 : ∀ s ∈ JJ α b A a g, s * (a - g * s) ≠ 0 := fun s hs =>
    (mul_pos (hb.trans hs.1) (sub_pos.2 hs.2.1)).ne'
  have c1 : ContinuousOn (pt α b A a g) (JJ α b A a g) := by
    unfold pt; exact ContinuousOn.div (by fun_prop) (by fun_prop) h1
  have c2 : ContinuousOn (th b a g) (JJ α b A a g) := by
    unfold th; exact ContinuousOn.div (by fun_prop) (by fun_prop) h2
  unfold MM
  exact c1.sub (((c2.sub continuousOn_const).sup continuousOn_const).mul
    (continuousOn_const.sub c1))

/-- `θ(s) ≥ 1` implies `pt(s) ≤ g/b`. -/
theorem pt_le_of_th (hb : 0 < b) (ha : 0 < a) (hA : 0 ≤ A) (haα : α = a + b * A) {s : ℝ}
    (hs : s ∈ JJ α b A a g) (h : 1 ≤ th b a g s) : pt α b A a g s ≤ g / b := by
  obtain ⟨h1, h2, h3⟩ := hs
  have s0 : 0 < s := hb.trans h1
  have hsb := sub_pos.2 h1
  have hT := sub_pos.2 h2
  rw [th, le_div_iff₀ (mul_pos s0 hT)] at h
  rw [pt, div_le_div_iff₀ (by positivity) hb]
  have hm : α - A * s ≤ a := by nlinarith
  have e1 : (α - A * s) * (a - g * s) ≤ a * (a - g * s) := mul_le_mul_of_nonneg_right hm hT.le
  have e2 : (a - g * s) * b ≤ g * (s * (s - b)) := by nlinarith
  nlinarith

/-- `b θ(y) y (g/b - pt(y)) ≥ a (θ(y) - 1)`. -/
theorem th_gap (hb : 0 < b) (ha : 0 < a) (hA : 0 ≤ A) (haα : α = a + b * A) {y : ℝ}
    (hy : y ∈ JJ α b A a g) :
    a * (th b a g y - 1) ≤ b * th b a g y * y * (g / b - pt α b A a g y) := by
  obtain ⟨h1, h2, h3⟩ := hy
  have y0 : 0 < y := hb.trans h1
  have hyb := sub_pos.2 h1
  have hT := sub_pos.2 h2
  have hm : (α - A * y) / a ≤ 1 := by rw [div_le_one ha]; nlinarith
  have hP : pt α b A a g y = (α - A * y) / a * ((a - g * y) / (y * (y - b))) := by
    rw [pt]; field_simp
  have hθ : 0 < th b a g y := by unfold th; positivity
  have h5 : pt α b A a g y ≤ (a - g * y) / (y * (y - b)) := by
    rw [hP]; exact mul_le_of_le_one_left (by positivity) hm
  have h6 : b * th b a g y * y * (g / b - (a - g * y) / (y * (y - b))) = a * (th b a g y - 1) := by
    have := hyb.ne'
    unfold th
    obtain ⟨T, hT'⟩ : ∃ T, T = a - g * y := ⟨_, rfl⟩
    rw [← hT'] at hT ⊢
    field_simp
    linear_combination (y - b) * hT'
  rw [← h6]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

set_option maxHeartbeats 1000000 in
/-- The key estimate (*): `x, y, z` are in `J`, `z = f(x,y)`, `X = x + k`, and `a X / D²` is the
absolute value of the derivative of `f` in `y`. The derivative of `H(f(x,y)) - H(y)` is positive for
`y < z` and negative for `z < y`. -/
theorem star {C x y z D X : ℝ} (hb : 0 < b) (ha : 0 < a) (hg : 0 < g) (hA : 0 ≤ A)
    (hγ : 0 ≤ b * C - g) (haα : α = a + b * A)
    (hx : 0 < x) (hy : y ∈ JJ α b A a g) (hz : z ∈ JJ α b A a g)
    (hD : D = A + x * y + C * y) (hzD : (z - b) * D = a - g * y) (hX : X = x + (C + A * g / a)) :
    (y < z → 0 < -(a * X / D ^ 2) * (X - MM α b A a g z) - (X - MM α b A a g y)) ∧
    (z < y → -(a * X / D ^ 2) * (X - MM α b A a g z) - (X - MM α b A a g y) < 0) := by
  have hy' := hy
  have hz' := hz
  obtain ⟨y1, y2, y3⟩ := hy
  obtain ⟨z1, z2, z3⟩ := hz
  have y0 : 0 < y := hb.trans y1
  have z0 : 0 < z := hb.trans z1
  have hyb := sub_pos.2 y1
  have hzb := sub_pos.2 z1
  have hTy := sub_pos.2 y2
  have hTz := sub_pos.2 z2
  have hC : 0 < C := by
    by_contra h
    have : b * C ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb.le (not_lt.1 h)
    linarith
  have hD0 : 0 < D := by rw [hD]; positivity
  have hX0 : 0 < X := by rw [hX]; positivity
  -- (4)
  have hD4 : a * D = A * (a - g * y) + a * (X * y) := by
    rw [hD, hX]; field_simp; ring
  have hXy : X * y ≤ D := by
    have : 0 ≤ A * (a - g * y) := by positivity
    have : a * (X * y) ≤ a * D := by linarith
    exact le_of_mul_le_mul_left this ha
  -- `X > g/b`
  have hXg : g / b < X := by
    rw [div_lt_iff₀ hb, hX]
    have : 0 ≤ A * g / a := by positivity
    nlinarith [mul_pos hx hb, mul_nonneg this hb.le]
  set δ := X - g / b with hδ
  have hδ0 : 0 < δ := sub_pos.2 hXg
  have hbδ : b * δ = b * X - g := by rw [hδ]; field_simp
  -- `z D = a + b D - g y ≥ a + b δ y`
  have hzD' : z * D = a + b * D - g * y := by linear_combination hzD
  have hzDge : a + b * δ * y ≤ z * D := by rw [hzD', hbδ]; nlinarith
  have hbδy : 0 < b * δ * y := by positivity
  -- (5) with (2)
  have R1 : (z - y) * D = y * (y - b) * (pt α b A a g y - X) := by
    have : y * (y - b) * pt α b A a g y = (α - A * y) * (a - g * y) / a := by
      have := hyb.ne'
      rw [pt]; field_simp
    rw [mul_sub, this, hX, haα]
    field_simp
    rw [hD] at hzD ⊢
    linear_combination a * hzD
  set Py := pt α b A a g y with hPy
  set Pz := pt α b A a g z with hPz
  set F := a * X / D ^ 2 with hF
  have hF0 : 0 < F := by positivity
  set q := F ^ 2 * (y * (y - b)) / (z * (z - b)) with hq
  have hq0 : 0 < q := by positivity
  -- (7)
  have R2 : F * (Pz - X) = q * (X - Py) := by
    have e1 : z * (z - b) * Pz = (α - A * z) * (a - g * z) / a := by
      have := hzb.ne'
      rw [hPz, pt]; field_simp
    have e2 : z * (z - b) * (Pz - X) = F * (y * (y - b)) * (X - Py) := by
      have e3 : F * (y * (y - b)) * (X - Py) = - F * ((z - y) * D) := by rw [R1]; ring
      rw [e3, mul_sub, e1, hF]
      have hzz : z = (a + b * D - g * y) / D := by rw [eq_div_iff hD0.ne', hzD']
      have hC' : C * y = D - A - x * y := by rw [hD]; ring
      have hXD : X = (a * D - A * (a - g * y)) / (a * y) := by
        rw [eq_div_iff (by positivity)]; linear_combination -hD4
      rw [haα, hzz, hXD]
      field_simp
      ring
    have : z * (z - b) ≠ 0 := by positivity
    rw [hq, div_mul_eq_mul_div (F ^ 2 * (y * (y - b))), eq_div_iff this]
    linear_combination F * e2
  -- (6)
  have h6 : g * y * z < a * b := by
    have : (a * b - g * y * z) * D = (a - g * y) * (b * D) - g * y * (a - g * y) := by
      linear_combination -g * y * hzD
    have h7 : 0 < b * D - g * y := by
      have : g * y ≤ b * C * y := by nlinarith
      rw [hD]
      have : 0 ≤ b * A := by positivity
      have : 0 < b * (x * y) := by positivity
      nlinarith
    have h8 : 0 < (a * b - g * y * z) * D := by rw [this]; nlinarith [mul_pos hTy h7]
    have := (mul_pos_iff_of_pos_right hD0).1 h8
    linarith
  set ty := th b a g y with hty
  set tz := th b a g z with htz
  have hty0 : 0 < ty := by rw [hty, th]; positivity
  have htz0 : 0 < tz := by rw [htz, th]; positivity
  -- the bound on `q`
  have hXy2 : (X * y) ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (by positivity) hXy 2
  have Q1 : q * (z * D) ≤ ty * a := by
    have e : q * (z * D) = ty * a * ((X * y) ^ 2 / D ^ 2) := by
      have hzb' : z - b = (a - g * y) / D := by rw [eq_div_iff hD0.ne', hzD]
      have := hTy.ne'
      rw [hq, hty, th, hF, hzb']
      field_simp
    rw [e]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 hXy2)
  have Q2 : q * (a + b * δ * y) ≤ ty * a :=
    (mul_le_mul_of_nonneg_left hzDge hq0.le).trans Q1
  have Q3 : q < ty := by nlinarith [mul_pos hq0 hbδy]
  have Q4 : q * tz < 1 := by
    have hzDa : a < z * D := by linarith
    have e : q * tz = (X * y) ^ 2 / D ^ 2 * (a ^ 2 / (z * D) ^ 2) *
        (a * (y - b) / (y * (a - g * z))) := by
      have := hTz.ne'
      have := hzb.ne'
      rw [hq, htz, th, hF]
      field_simp
    rw [e]
    have f1 : (X * y) ^ 2 / D ^ 2 ≤ 1 := (div_le_one (by positivity)).2 hXy2
    have f2 : a ^ 2 / (z * D) ^ 2 ≤ 1 :=
      (div_le_one (by positivity)).2 (pow_le_pow_left₀ ha.le hzDa.le 2)
    have f3 : a * (y - b) / (y * (a - g * z)) < 1 := by
      rw [div_lt_one (by positivity)]; nlinarith
    have f4 : (X * y) ^ 2 / D ^ 2 * (a ^ 2 / (z * D) ^ 2) ≤ 1 := mul_le_one₀ f1 (by positivity) f2
    calc _ ≤ 1 * (a * (y - b) / (y * (a - g * z))) := mul_le_mul_of_nonneg_right f4 (by positivity)
      _ < 1 := by rw [one_mul]; exact f3
  have K1 : 1 ≤ ty → Py ≤ g / b := pt_le_of_th hb ha hA haα hy'
  have K2 : 1 ≤ tz → Pz ≤ g / b := pt_le_of_th hb ha hA haα hz'
  have hMy : MM α b A a g y = Py - max (ty - 1) 0 * (g / b - Py) := rfl
  have hMz : MM α b A a g z = Pz - max (tz - 1) 0 * (g / b - Pz) := rfl
  rw [hMy, hMz]
  constructor
  · -- (a): `y < z`
    intro hyz
    have hPyX : X < Py := by
      have : 0 < y * (y - b) * (Py - X) := by rw [← R1]; exact mul_pos (sub_pos.2 hyz) hD0
      have := (mul_pos_iff_of_pos_left (mul_pos y0 hyb)).1 this
      linarith
    have hty1 : ty < 1 := by
      by_contra h
      linarith [K1 (not_lt.1 h)]
    have R2' : F * (X - Pz) = q * (Py - X) := by linear_combination -R2
    rw [max_eq_right (by linarith : ty - 1 ≤ 0)]
    rcases le_total tz 1 with h | h
    · rw [max_eq_right (by linarith : tz - 1 ≤ 0)]
      have : q * (Py - X) < 1 * (Py - X) :=
        mul_lt_mul_of_pos_right (Q3.trans hty1) (sub_pos.2 hPyX)
      linarith
    · rw [max_eq_left (by linarith : 0 ≤ tz - 1)]
      have e1 : X - (Pz - (tz - 1) * (g / b - Pz)) ≤ tz * (X - Pz) := by
        have : 0 ≤ (tz - 1) * δ := mul_nonneg (by linarith) hδ0.le
        rw [hδ] at this
        nlinarith
      have e2 := mul_le_mul_of_nonneg_left e1 hF0.le
      have e3 : F * (tz * (X - Pz)) = q * tz * (Py - X) := by linear_combination tz * R2'
      have : q * tz * (Py - X) < 1 * (Py - X) := mul_lt_mul_of_pos_right Q4 (sub_pos.2 hPyX)
      linarith
  · -- (b), (c): `z < y`
    intro hzy
    have hPyX : Py < X := by
      have : 0 < y * (y - b) * (X - Py) := by
        have : 0 < (y - z) * D := mul_pos (sub_pos.2 hzy) hD0
        linarith
      have := (mul_pos_iff_of_pos_left (mul_pos y0 hyb)).1 this
      linarith
    have hPzX : X < Pz := by
      have : 0 < F * (Pz - X) := by rw [R2]; exact mul_pos hq0 (sub_pos.2 hPyX)
      have := (mul_pos_iff_of_pos_left hF0).1 this
      linarith
    have htz1 : tz < 1 := by
      by_contra h
      linarith [K2 (not_lt.1 h)]
    rw [max_eq_right (by linarith : tz - 1 ≤ 0)]
    rcases le_total ty 1 with h | h
    · rw [max_eq_right (by linarith : ty - 1 ≤ 0)]
      have : q * (X - Py) < 1 * (X - Py) :=
        mul_lt_mul_of_pos_right (Q3.trans_le h) (sub_pos.2 hPyX)
      linarith
    · rw [max_eq_left (by linarith : 0 ≤ ty - 1)]
      have hgap : a * (ty - 1) ≤ b * ty * y * (g / b - Py) := th_gap hb ha hA haα hy'
      set η := g / b - Py with hη
      have hXP : X - Py = η + δ := by rw [hη, hδ]; ring
      -- `q (η + δ) < θ η + δ`
      have hη0 : 0 ≤ η := sub_nonneg.2 (K1 h)
      have main : q * (η + δ) < ty * η + δ := by
        have p1 : 0 < a + b * δ * y := by positivity
        have p2 : q * (a + b * δ * y) * (η + δ) ≤ ty * a * (η + δ) :=
          mul_le_mul_of_nonneg_right Q2 (by linarith)
        have p3 : ty * a * (η + δ) < (a + b * δ * y) * (ty * η + δ) := by
          have := mul_le_mul_of_nonneg_left hgap hδ0.le
          linarith [mul_pos hbδy hδ0]
        have : (a + b * δ * y) * (q * (η + δ)) < (a + b * δ * y) * (ty * η + δ) := by linarith
        exact lt_of_mul_lt_mul_left this p1.le
      rw [hXP] at R2
      have : X - (Py - (ty - 1) * η) = ty * η + δ := by linear_combination hXP
      linarith

end

section
variable {α b γ A C : ℝ}

/-- The derivative of `f` in its second argument. -/
theorem hasDerivAt_step (hA : 0 ≤ A) (hC : 0 ≤ C) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    HasDerivAt (fun t => step α b γ A 1 C x t)
      (-((α - b * A) * x + (α * C - γ * A)) / (A + 1 * x * y + C * y) ^ 2) y := by
  have hd := (den_pos hA one_pos hC hx hy).ne'
  have h1 : HasDerivAt (fun t => α + b * x * t + γ * t) (b * x * 1 + γ * 1) y :=
    (((hasDerivAt_id y).const_mul (b * x)).const_add α).add ((hasDerivAt_id y).const_mul γ)
  have h2 : HasDerivAt (fun t => A + 1 * x * t + C * t) (1 * x * 1 + C * 1) y :=
    (((hasDerivAt_id y).const_mul (1 * x)).const_add A).add ((hasDerivAt_id y).const_mul C)
  refine HasDerivAt.congr_deriv (h1.div h2 hd) ?_
  congr 1
  ring

/-- `f` maps `J × J` into `J`. -/
theorem step_mem_JJ (hb : 0 < b) (hγ : 0 ≤ γ) (hA : 0 ≤ A) (hC : 0 < C)
    (ha : 0 < α - b * A) (hg : 0 < b * C - γ) {x y : ℝ} (hx : 0 < x)
    (hy : y ∈ JJ α b A (α - b * A) (b * C - γ)) :
    step α b γ A 1 C x y ∈ JJ α b A (α - b * A) (b * C - γ) := by
  obtain ⟨y1, y2, y3⟩ := hy
  have y0 : 0 < y := hb.trans y1
  have hD := den_pos hA one_pos hC.le hx y0
  have hT := sub_pos.2 y2
  refine ⟨?_, ?_, ?_⟩
  · rw [step, lt_div_iff₀ hD]; nlinarith
  · rw [step, mul_div_assoc', div_lt_iff₀ hD]
    -- `g y z < a b < a y`
    have e : ((α - b * A) * (A + 1 * x * y + C * y) - (b * C - γ) * (α + b * x * y + γ * y))
        = A * ((α - b * A) - (b * C - γ) * y) + (α - b * A) * (x * y + C * y)
          - (b * C - γ) * ((α - b * A) + b * A + b * (x * y) - (b * C - γ) * y + b * C * y)
          + (b * C - γ) * y * A := by ring
    have k1 : (b * C - γ) * b < α - b * A := by nlinarith
    have k2 : 0 < x * y := mul_pos hx y0
    have k3 : 0 ≤ b * C * y - (b * C - γ) * y := by nlinarith
    have key : 0 < ((α - b * A) * b - (b * C - γ) * y * b) * C := by
      have : 0 < ((α - b * A) - (b * C - γ) * y) * b * C := by positivity
      linarith
    have k4 : (b * C - γ) * b * A ≤ (α - b * A) * A := mul_le_mul_of_nonneg_right k1.le hA
    have k5 : (b * C - γ) * b * (x * y) < (α - b * A) * (x * y) := mul_lt_mul_of_pos_right k1 k2
    -- remaining: `g a + g γ y ≤ a C y`
    have k6 : (b * C - γ) * (α - b * A) + (b * C - γ) * γ * y ≤ (α - b * A) * C * y := by
      have h1 : (b * C - γ) * (α - b * A) ≤ (α - b * A) * (C * b) - (α - b * A) * γ := by
        apply le_of_eq; ring
      have h2 : (b * C - γ) * y * γ ≤ (α - b * A) * γ := mul_le_mul_of_nonneg_right y2.le hγ
      have h3 : (α - b * A) * C * b ≤ (α - b * A) * C * y :=
        mul_le_mul_of_nonneg_left y1.le (by positivity)
      linarith
    linarith
  · rw [step, mul_div_assoc', div_lt_iff₀ hD]
    have : 0 < (α - b * A) * x * y := by positivity
    have : 0 ≤ (b * C - γ) * A * y := by positivity
    have : 0 < (α - b * A) * C * y := by positivity
    nlinarith

/-- The Lyapunov function of Case IV decreases: for `V(x,y) = x y + k (x + y) + G(x) + G(y)` with
`G' = -M` on `J`. -/
theorem V₄_lt (hb : 0 < b) (hγ : 0 ≤ γ) (hA : 0 ≤ A) (hC : 0 < C)
    (ha : 0 < α - b * A) (hg : 0 < b * C - γ) {G : ℝ → ℝ}
    (hG : ∀ s ∈ JJ α b A (α - b * A) (b * C - γ),
      HasDerivAt G (-MM α b A (α - b * A) (b * C - γ) s) s)
    {x y : ℝ} (hx : 0 < x) (hy : y ∈ JJ α b A (α - b * A) (b * C - γ))
    (hne : step α b γ A 1 C x y ≠ y) :
    (x + (C + A * (b * C - γ) / (α - b * A))) * step α b γ A 1 C x y
        + G (step α b γ A 1 C x y) <
      (x + (C + A * (b * C - γ) / (α - b * A))) * y + G y := by
  set J := JJ α b A (α - b * A) (b * C - γ) with hJ
  set X := x + (C + A * (b * C - γ) / (α - b * A)) with hX
  have hJc : J.OrdConnected := ordConnected_JJ hg.le hA
  have hJ0 : ∀ s ∈ J, 0 < s := fun s hs => hb.trans hs.1
  have hmaps : ∀ s ∈ J, step α b γ A 1 C x s ∈ J := fun s hs =>
    step_mem_JJ hb hγ hA hC ha hg hx hs
  have hE : 0 ≤ (α - b * A) * x + (α * C - γ * A) := by
    have h1 : 0 < (α - b * A) * x := by positivity
    have h2 : 0 < (α - b * A) * C := by positivity
    have h3 : 0 ≤ (b * C - γ) * A := by positivity
    nlinarith
  let h : ℝ → ℝ := fun s => (X * step α b γ A 1 C x s + G (step α b γ A 1 C x s)) - (X * s + G s)
  have hder : ∀ s ∈ J, HasDerivAt h
      (-((α - b * A) * X / (A + x * s + C * s) ^ 2) *
          (X - MM α b A (α - b * A) (b * C - γ) (step α b γ A 1 C x s))
        - (X - MM α b A (α - b * A) (b * C - γ) s)) s := by
    intro s hs
    have h1 := hasDerivAt_step (α := α) (b := b) (γ := γ) hA hC.le hx (hJ0 s hs)
    have h2 : HasDerivAt (fun t => G (step α b γ A 1 C x t)) _ s := (hG _ (hmaps s hs)).comp s h1
    have h3 := ((h1.const_mul X).add h2).sub (((hasDerivAt_id s).const_mul X).add (hG s hs))
    refine HasDerivAt.congr_deriv h3 ?_
    have : (α - b * A) * X = (α - b * A) * x + (α * C - γ * A) := by
      rw [hX]; field_simp; ring
    rw [this, one_mul]
    ring
  have hstar : ∀ s ∈ J, _ := fun s hs => star (α := α) (b := b) (A := A) (C := C) (x := x) (y := s)
    (z := step α b γ A 1 C x s) (D := A + x * s + C * s) (X := X) hb ha hg hA (by linarith)
    (by ring) hx hs (hmaps s hs) rfl (by
      have := step_sub_b (α := α) (b := b) (γ := γ) hA hC.le hx (hJ0 s hs)
      have hd := (den_pos hA one_pos hC.le hx (hJ0 s hs)).ne'
      rw [this, one_mul]
      rw [one_mul] at hd
      rw [div_mul_cancel₀ _ hd]; ring) hX
  have hcont : ContinuousOn h J := fun s hs => (hder s hs).continuousAt.continuousWithinAt
  have hanti : ∀ s ∈ J, ∀ t ∈ J, s ≤ t → step α b γ A 1 C x t ≤ step α b γ A 1 C x s :=
    fun s hs t _ hst => step_anti_y hA hC.le hx (hJ0 s hs) hst hE
  have hcs : ContinuousOn (fun s => step α b γ A 1 C x s - s) J := fun s hs =>
    ((hasDerivAt_step hA hC.le hx (hJ0 s hs)).continuousAt.sub continuousAt_id).continuousWithinAt
  set z := step α b γ A 1 C x y with hz
  have hzJ : z ∈ J := hmaps y hy
  suffices hs : h y < 0 by
    simp only [h] at hs
    linarith
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · -- `z < y`
    have hsub : Icc z y ⊆ J := hJc.out hzJ hy
    obtain ⟨φ, hφ, hφ0⟩ : (0 : ℝ) ∈ (fun s => step α b γ A 1 C x s - s) '' Icc z y := by
      refine intermediate_value_Icc' hlt.le (hcs.mono hsub) ⟨by linarith, ?_⟩
      have := hanti z hzJ y hy hlt.le
      linarith
    have hφf : step α b γ A 1 C x φ = φ := by simpa [sub_eq_zero] using hφ0
    have hφy : φ < y := lt_of_le_of_ne hφ.2 fun e => by rw [e] at hφf; exact hne hφf
    have hsub' : Icc φ y ⊆ J := hJc.out (hsub hφ) hy
    have hmon : StrictAntiOn h (Icc φ y) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (hcont.mono hsub') fun s hs => ?_
      rw [interior_Icc] at hs
      have hsJ := hsub' (Ioo_subset_Icc_self hs)
      rw [(hder s hsJ).deriv]
      refine (hstar s hsJ).2 ?_
      have := hanti φ (hsub hφ) s hsJ hs.1.le
      linarith [hs.1]
    have h0 : h φ = 0 := by simp only [h, hφf, sub_self]
    have := hmon (left_mem_Icc.2 hφy.le) (right_mem_Icc.2 hφy.le) hφy
    linarith
  · -- `y < z`
    have hsub : Icc y z ⊆ J := hJc.out hy hzJ
    have hgt' : y < z := hgt
    obtain ⟨φ, hφ, hφ0⟩ : (0 : ℝ) ∈ (fun s => step α b γ A 1 C x s - s) '' Icc y z := by
      refine intermediate_value_Icc' hgt'.le (hcs.mono hsub) ⟨?_, by linarith⟩
      have := hanti y hy z hzJ hgt'.le
      linarith
    have hφf : step α b γ A 1 C x φ = φ := by simpa [sub_eq_zero] using hφ0
    have hφy : y < φ := lt_of_le_of_ne hφ.1 fun e => by rw [← e] at hφf; exact hne hφf
    have hsub' : Icc y φ ⊆ J := hJc.out hy (hsub hφ)
    have hmon : StrictMonoOn h (Icc y φ) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (hcont.mono hsub') fun s hs => ?_
      rw [interior_Icc] at hs
      have hsJ := hsub' (Ioo_subset_Icc_self hs)
      rw [(hder s hsJ).deriv]
      refine (hstar s hsJ).1 ?_
      have := hanti s hsJ φ (hsub hφ) hs.2.le
      linarith [hs.2]
    have h0 : h φ = 0 := by simp only [h, hφf, sub_self]
    have := hmon (left_mem_Icc.2 hφy.le) (right_mem_Icc.2 hφy.le) hφy
    linarith

/-- In Case IV every positive solution is finally in a compact interval of positive numbers. -/
theorem bounds_IV (hb : 0 < b) (hγ : 0 ≤ γ) (hA : 0 ≤ A) (hC : 0 < C)
    (ha : 0 < α - b * A) (hg : 0 < b * C - γ) {x : ℕ → ℝ} (hpos : ∀ n, 0 < x n)
    (hsol : IsSolution α b γ A 1 C x) : ∃ l M, 0 < l ∧ ∀ᶠ n in atTop, x n ∈ Icc l M := by
  have hα : 0 < α := by have : 0 ≤ b * A := by positivity
                        linarith
  have hD : ∀ n, 0 < A + 1 * x (n + 1) * x n + C * x n := fun n =>
    den_pos hA one_pos hC.le (hpos _) (hpos _)
  rcases hA.lt_or_eq with hA' | hA'
  · -- `A > 0`
    have hup : ∀ n, x (n + 2) ≤ α / A := fun n => by
      rw [hsol n, div_le_div_iff₀ (hD n) hA']
      have h1 := hpos n
      have h2 := hpos (n + 1)
      have : 0 < (α - b * A) * (x (n + 1) * x n) := by positivity
      have : 0 ≤ (b * C - γ) * A * x n := by positivity
      have : 0 < (α - b * A) * C * x n := by positivity
      nlinarith
    have hM : 0 < α / A := by positivity
    refine ⟨α / (A + α / A * (α / A) + C * (α / A)), α / A, by positivity, ?_⟩
    filter_upwards [eventually_ge_atTop 4] with n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    refine ⟨?_, hup (m + 2)⟩
    have h1 := hpos (m + 2)
    have h2 := hpos (m + 3)
    have u1 : x (m + 2) ≤ α / A := hup m
    have u2 : x (m + 3) ≤ α / A := hup (m + 1)
    have h3 : x (m + 4) = _ := hsol (m + 2)
    rw [h3]
    have e : x (m + 2 + 1) = x (m + 3) := rfl
    rw [e]
    refine div_le_div₀ (by positivity) ?_ (by positivity) ?_
    · have : 0 < b * x (m + 3) * x (m + 2) := by positivity
      have : 0 ≤ γ * x (m + 2) := by positivity
      linarith
    · have := mul_le_mul u2 u1 h1.le hM.le
      have := mul_le_mul_of_nonneg_left u1 hC.le
      linarith
  subst hA'
  rcases hγ.lt_or_eq with hγ' | hγ'
  · -- `A = 0 < γ`
    have hlow : ∀ n, γ / C ≤ x (n + 2) := fun n => by
      rw [hsol n, div_le_div_iff₀ hC (hD n)]
      have h1 := hpos n
      have h2 := hpos (n + 1)
      have : 0 < (b * C - γ) * (x (n + 1) * x n) := by positivity
      have : 0 < α * C := by positivity
      nlinarith
    refine ⟨γ / C, b + α / γ, by positivity, ?_⟩
    filter_upwards [eventually_ge_atTop 4] with n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    refine ⟨hlow (m + 2), ?_⟩
    have h1 := hpos (m + 2)
    have h2 := hpos (m + 3)
    have l1 : γ / C ≤ x (m + 2) := hlow m
    have h3 : x (m + 4) = _ := hsol (m + 2)
    have e : x (m + 2 + 1) = x (m + 3) := rfl
    have hD' := hD (m + 2)
    rw [h3, div_le_iff₀ hD']
    rw [e]
    rw [div_le_iff₀ hC] at l1
    have k1 : α ≤ α / γ * (C * x (m + 2)) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hγ']
      nlinarith
    have k2 : 0 < α / γ * (x (m + 3) * x (m + 2)) := by positivity
    have k3 : γ * x (m + 2) ≤ b * C * x (m + 2) := by nlinarith
    nlinarith
  · -- `A = γ = 0`
    subst hγ'
    have h0 := hpos 0
    have h1 := hpos 1
    set T := b + α / (b * C) + x 0 + x 1 + α / (C * x 0) + α / (C * x 1) with hT
    have p1 : 0 < α / (b * C) := by positivity
    have p2 : 0 < α / (C * x 0) := by positivity
    have p3 : 0 < α / (C * x 1) := by positivity
    have hT0 : 0 < T := by positivity
    set l := α / (C * T) with hl
    have hl0 : 0 < l := by positivity
    have hlT : l * (C * T) = α := by rw [hl]; field_simp
    have inv : ∀ t, 0 < t → α / (C * t) ≤ T → l ≤ t := by
      intro t ht h
      rw [hl, div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ (by positivity)] at h
      linarith
    have hlb : l ≤ b := inv b hb (by rw [mul_comm C b]; linarith)
    refine ⟨l, T, hl0, Eventually.of_forall fun n => ?_⟩
    have : x n ∈ Icc l T ∧ x (n + 1) ∈ Icc l T := by
      induction n with
      | zero =>
        exact ⟨⟨inv _ h0 (by linarith), by linarith⟩, ⟨inv _ h1 (by linarith), by linarith⟩⟩
      | succ n ih =>
        refine ⟨ih.2, ?_⟩
        obtain ⟨⟨a1, a2⟩, -⟩ := ih
        have q1 := hpos n
        have q2 := hpos (n + 1)
        have hP : 0 < x (n + 1) * x n := by positivity
        rw [hsol n]
        constructor
        · rw [le_div_iff₀ (hD n)]
          have e1 : l * (C * x n) ≤ l * (C * T) := by gcongr
          have e2 : l * (x (n + 1) * x n) ≤ b * (x (n + 1) * x n) := by gcongr
          linarith
        · rw [div_le_iff₀ (hD n)]
          have e1 : l * (C * T) ≤ x n * (C * T) := by gcongr
          have e2 : b * (x (n + 1) * x n) ≤ T * (x (n + 1) * x n) := by
            have : b ≤ T := by linarith
            gcongr
          linarith
    exact this.1

/-- **Case IV.** -/
theorem case_IV (hb : 0 < b) (hγ : 0 ≤ γ) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (ha : 0 < α - b * A) (hc' : γ - b * C < 0) {x : ℕ → ℝ} (hx0 : 0 < x 0) (hx1 : 0 < x 1)
    (hsol : IsSolution α b γ A 1 C x) : ∃ L, Tendsto x atTop (𝓝 L) := by
  have hg : 0 < b * C - γ := by linarith
  have hC : 0 < C := by
    rcases hC.lt_or_eq with h | h
    · exact h
    · rw [← h] at hg; linarith
  have hα : 0 < α := by have : 0 ≤ b * A := by positivity
                        linarith
  have hpos := hsol.pos hα.le hb.le hγ hA one_pos hC.le (Or.inr hb) hx0 hx1
  have hrec : ∀ n, step α b γ A 1 C (x (n + 1)) (x n) = x (n + 2) := fun n => (hsol n).symm
  obtain ⟨l, M, hl, hlM⟩ := bounds_IV hb hγ hA hC ha hg hpos hsol
  have hK0 : ∀ e ∈ Icc l M, 0 < e := fun e he => hl.trans_le he.1
  obtain ⟨I, S, hlI, hIS, hSM, hbd, ⟨u, hu, v, hv, huv⟩, ⟨u', hu', v', hv', huv'⟩⟩ :=
    exists_extreme_values hlM (Eventually.of_forall fun n => (hrec n).symm)
      (continuousOn_step (α := α) (β := b) (γ := γ) hA one_pos hC.le hK0)
  have hI0 : 0 < I := hl.trans_le hlI
  have hS0 : 0 < S := hI0.trans_le hIS
  have hu0 := hI0.trans_le hu.1
  have hv0 := hI0.trans_le hv.1
  have hu0' := hI0.trans_le hu'.1
  have hv0' := hI0.trans_le hv'.1
  have hE : ∀ s, 0 < s → 0 < (α - b * A) * s + (α * C - γ * A) := by
    intro s hs
    have h1 : 0 < (α - b * A) * s := by positivity
    have h2 : 0 < (α - b * A) * C := by positivity
    have h3 : 0 ≤ (b * C - γ) * A := by positivity
    nlinarith
  rcases le_or_gt ((α - b * A) + (γ - b * C) * S) 0 with hSy | hSy
  · -- IV.1: `y₀ ≤ S`
    refine ⟨I, tendsto_of_bounds ?_ hbd⟩
    have h2 : step α b γ A 1 C I S ≤ I := by
      calc _ ≤ step α b γ A 1 C u' S := step_mono_x hA hC.le hI0 hu'.1 hS0 hSy
        _ ≤ step α b γ A 1 C u' v' := step_anti_y hA hC.le hu0' hv0' hv'.2 (hE _ hu0').le
        _ = I := huv'
    have h1 : S ≤ step α b γ A 1 C u I := by
      rw [← huv]; exact step_anti_y hA hC.le hu0 hI0 hv.1 (hE _ hu0).le
    rcases le_total ((α - b * A) + (γ - b * C) * I) 0 with hIy | hIy
    · exact squeeze_mixed hγ hA hC.le hI0 hS0
        (h1.trans (step_mono_x hA hC.le hu0 hu.2 hI0 hIy)) h2
    · exact squeeze_low hb hγ hA hC.le hI0 hS0
        (h1.trans (step_anti_x hA hC.le hI0 hu.1 hI0 hIy)) h2
  · -- IV.2: `S < y₀`
    set a := α - b * A with ha_def
    set g := b * C - γ with hg_def
    set S' := S + (a + (γ - b * C) * S) / (2 * g) with hS'
    have hε : 0 < (a + (γ - b * C) * S) / (2 * g) := by positivity
    have hgS' : g * S' < a := by
      have : g * S' = (a + g * S) / 2 := by
        have e : γ - b * C = -g := by rw [hg_def]; ring
        rw [hS', e]; field_simp; ring
      rw [this]; nlinarith
    have hS'0 : 0 < S' := by linarith
    -- finally `l ≤ x n ≤ S'`
    have hev : ∀ᶠ n in atTop, l ≤ x n ∧ x n ≤ S' := by
      filter_upwards [hlM, hbd _ hε] with n h1 h2 using ⟨h1.1, h2.2.le⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    set Dm := A + S' * S' + C * S' with hDm
    have hDm0 : 0 < Dm := by positivity
    have hDle : ∀ n, N ≤ n → A + 1 * x (n + 1) * x n + C * x n ≤ Dm := by
      intro n hn
      have h1 := (hN n hn).2
      have h2 := (hN (n + 1) (by omega)).2
      have := mul_le_mul h2 h1 (hpos n).le hS'0.le
      have := mul_le_mul_of_nonneg_left h1 hC.le
      linarith
    set δ := (a - g * S') / Dm with hδ
    have hδ0 : 0 < δ := div_pos (sub_pos.2 hgS') hDm0
    set η := a * l * l / Dm with hη
    have hη0 : 0 < η := by positivity
    let K : Set ℝ := Icc (b + δ) S' ∩ {s | A * s ≤ α - η}
    have hK : IsCompact K := isCompact_Icc.inter_right
      (isClosed_le (continuous_const.mul continuous_id) continuous_const)
    have hKJ : K ⊆ JJ α b A a g := fun s hs =>
      ⟨by linarith [hs.1.1], (mul_le_mul_of_nonneg_left hs.1.2 hg.le).trans_lt hgS',
        by have : A * s ≤ α - η := hs.2
           linarith⟩
    have hKp : ∀ e ∈ K, 0 < e := fun e he => hb.trans (hKJ he).1
    have hxK : ∀ n, N ≤ n → x (n + 2) ∈ K := by
      intro n hn
      have hd := den_pos hA one_pos hC.le (hpos (n + 1)) (hpos n)
      have hnl := hN n hn
      have hnl' := hN (n + 1) (by omega)
      have hp := hpos n
      have hp' := hpos (n + 1)
      refine ⟨⟨?_, (hN (n + 2) (by omega)).2⟩, ?_⟩
      · have h1 := step_sub_b (α := α) (b := b) (γ := γ) hA hC.le (hpos (n + 1)) (hpos n)
        rw [hrec] at h1
        have : δ ≤ x (n + 2) - b := by
          rw [h1]
          have k1 : a - g * S' ≤ (α - b * A) + (γ - b * C) * x n := by
            have := mul_le_mul_of_nonneg_left hnl.2 hg.le
            rw [ha_def, hg_def] at *
            linarith
          exact div_le_div₀ ((sub_pos.2 hgS').le.trans k1) k1 hd (hDle n hn)
        linarith
      · change A * x (n + 2) ≤ α - η
        have h1 : α - A * x (n + 2) =
            (a * x (n + 1) + (α * C - γ * A)) * x n / (A + 1 * x (n + 1) * x n + C * x n) := by
          rw [eq_div_iff hd.ne', hsol n, sub_mul, mul_assoc A, div_mul_cancel₀ _ hd.ne', ha_def]
          ring
        have : η ≤ α - A * x (n + 2) := by
          rw [h1, hη]
          have k0 : 0 ≤ α * C - γ * A := by
            have h2 : 0 < a * C := by positivity
            have h3 : 0 ≤ g * A := by positivity
            rw [ha_def] at h2; rw [hg_def] at h3
            nlinarith
          have k1 : a * l ≤ a * x (n + 1) := mul_le_mul_of_nonneg_left hnl'.1 ha.le
          have k2 : a * l * l ≤ (a * x (n + 1) + (α * C - γ * A)) * x n :=
            mul_le_mul (by linarith) hnl.1 hl.le (by positivity)
          exact div_le_div₀ ((by positivity : 0 ≤ a * l * l).trans k2) k2 hd (hDle n hn)
        linarith
    obtain ⟨G, hG⟩ := exists_antideriv (isOpen_JJ α b A a g) (ordConnected_JJ hg.le hA)
      (continuousOn_MM (α := α) (A := A) (g := g) hb ha).neg
    have hGc : ContinuousOn G K := fun s hs => (hG s (hKJ hs)).continuousAt.continuousWithinAt
    set k := C + A * g / a with hk
    have hVlt : ∀ u ∈ K, ∀ v ∈ K, step α b γ A 1 C u v ≠ v →
        step α b γ A 1 C u v * u + k * (step α b γ A 1 C u v + u) + G (step α b γ A 1 C u v) + G u <
          u * v + k * (u + v) + G u + G v := by
      intro u hu v hv hne
      have := V₄_lt hb hγ hA hC ha hg hG (hKp u hu) (hKJ hv) hne
      linarith
    obtain ⟨L, -, -, hlim⟩ := tendsto_of_lyapunov hK (f := step α b γ A 1 C)
      (V := fun u v => u * v + k * (u + v) + G u + G v) (x := x)
      (by
        filter_upwards [eventually_ge_atTop (N + 2)] with n hn
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ n by omega)
        exact hxK m (by omega))
      (Eventually.of_forall fun n => (hrec n).symm)
      (continuousOn_step hA one_pos hC.le hKp)
      (by
        have h1 : ContinuousOn (fun p : ℝ × ℝ => G p.1) (K ×ˢ K) :=
          hGc.comp continuousOn_fst fun p hp => hp.1
        have h2 : ContinuousOn (fun p : ℝ × ℝ => G p.2) (K ×ˢ K) :=
          hGc.comp continuousOn_snd fun p hp => hp.2
        have h3 : ContinuousOn (fun p : ℝ × ℝ => p.1 * p.2 + k * (p.1 + p.2)) (K ×ˢ K) := by
          fun_prop
        exact (h3.add h1).add h2)
      (by
        intro u hu v hv _
        by_cases hne : step α b γ A 1 C u v = v
        · simp only [hne]
          apply le_of_eq; ring
        · exact (hVlt u hu v hv hne).le)
      (fun u hu v hv _ hne => hVlt u hu v hv hne)
      (fun p hp q hq h1 h2 =>
        period_two hb.le hA one_pos hC.le hα.le (Or.inr hb) (hKp p hp) (hKp q hq) h1 h2)
      (finite_fixed hA one_pos hC.le hKp)
    exact ⟨L, hlim⟩

end

/-! ### Lemma M and the parity classes -/

/-- If the terms at even distance and at odd distance from `N` converge to the same limit, the
sequence converges to it. -/
theorem tendsto_of_parity_eq {x : ℕ → ℝ} {N : ℕ} {L : ℝ}
    (h0 : Tendsto (fun k => x (N + 2 * k)) atTop (𝓝 L))
    (h1 : Tendsto (fun k => x (N + 2 * k + 1)) atTop (𝓝 L)) : Tendsto x atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop] at h0 h1 ⊢
  intro ε hε
  obtain ⟨K0, hK0⟩ := h0 ε hε
  obtain ⟨K1, hK1⟩ := h1 ε hε
  refine ⟨N + 2 * (K0 + K1) + 1, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show N ≤ n by omega)
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · exact hK0 k (by omega)
  · exact hK1 k (by omega)

/-- A bounded sequence whose increments have a constant sign converges. -/
theorem converges_of_sign {u : ℕ → ℝ} {l U : ℝ} (hl : ∀ k, l ≤ u k) (hU : ∀ k, u k ≤ U)
    (h : (∀ k, u k ≤ u (k + 1)) ∨ (∀ k, u (k + 1) ≤ u k)) : ∃ p, Tendsto u atTop (𝓝 p) := by
  rcases h with h | h
  · exact ⟨_, tendsto_atTop_ciSup (monotone_nat_of_le_succ h) ⟨U, by rintro _ ⟨k, rfl⟩; exact hU k⟩⟩
  · exact ⟨_, tendsto_atTop_ciInf (antitone_nat_of_succ_le h) ⟨l, by rintro _ ⟨k, rfl⟩; exact hl k⟩⟩

/-- Sign pattern of the second differences when `f` increases in both arguments. -/
theorem sign_pattern_mono {d : ℕ → ℝ} {N : ℕ}
    (h1 : ∀ n, N ≤ n → 0 ≤ d n → 0 ≤ d (n + 1) → 0 ≤ d (n + 2))
    (h2 : ∀ n, N ≤ n → d n ≤ 0 → d (n + 1) ≤ 0 → d (n + 2) ≤ 0) :
    ∃ M, N ≤ M ∧ ((∀ k, 0 ≤ d (M + 2 * k)) ∨ (∀ k, d (M + 2 * k) ≤ 0)) ∧
      ((∀ k, 0 ≤ d (M + 2 * k + 1)) ∨ (∀ k, d (M + 2 * k + 1) ≤ 0)) := by
  by_cases c1 : ∃ n, N ≤ n ∧ 0 ≤ d n ∧ 0 ≤ d (n + 1)
  · obtain ⟨n, hn, a, b⟩ := c1
    have : ∀ j, 0 ≤ d (n + j) ∧ 0 ≤ d (n + j + 1) := by
      intro j
      induction j with
      | zero => exact ⟨a, b⟩
      | succ j ih => exact ⟨ih.2, h1 (n + j) (by omega) ih.1 ih.2⟩
    exact ⟨n, hn, Or.inl fun k => (this (2 * k)).1, Or.inl fun k => (this (2 * k)).2⟩
  by_cases c2 : ∃ n, N ≤ n ∧ d n ≤ 0 ∧ d (n + 1) ≤ 0
  · obtain ⟨n, hn, a, b⟩ := c2
    have : ∀ j, d (n + j) ≤ 0 ∧ d (n + j + 1) ≤ 0 := by
      intro j
      induction j with
      | zero => exact ⟨a, b⟩
      | succ j ih => exact ⟨ih.2, h2 (n + j) (by omega) ih.1 ih.2⟩
    exact ⟨n, hn, Or.inr fun k => (this (2 * k)).1, Or.inr fun k => (this (2 * k)).2⟩
  push Not at c1 c2
  have up : ∀ n, N ≤ n → 0 ≤ d n → d (n + 1) ≤ 0 := fun n hn h => (c1 n hn h).le
  have dn : ∀ n, N ≤ n → d n ≤ 0 → 0 ≤ d (n + 1) := fun n hn h => (c2 n hn h).le
  refine ⟨N, le_rfl, ?_⟩
  rcases le_total 0 (d N) with h | h
  · have : ∀ k, 0 ≤ d (N + 2 * k) := by
      intro k
      induction k with
      | zero => exact h
      | succ k ih => exact dn (N + 2 * k + 1) (by omega) (up (N + 2 * k) (by omega) ih)
    exact ⟨Or.inl this, Or.inr fun k => up _ (by omega) (this k)⟩
  · have : ∀ k, d (N + 2 * k) ≤ 0 := by
      intro k
      induction k with
      | zero => exact h
      | succ k ih => exact up (N + 2 * k + 1) (by omega) (dn (N + 2 * k) (by omega) ih)
    exact ⟨Or.inr this, Or.inl fun k => dn _ (by omega) (this k)⟩

/-- Sign pattern of the second differences when `f` decreases in `x` and increases in `y`. -/
theorem sign_pattern_anti {d : ℕ → ℝ} {N : ℕ}
    (h1 : ∀ n, N ≤ n → 0 ≤ d n → d (n + 1) ≤ 0 → 0 ≤ d (n + 2))
    (h2 : ∀ n, N ≤ n → d n ≤ 0 → 0 ≤ d (n + 1) → d (n + 2) ≤ 0) :
    ∃ M, N ≤ M ∧ ((∀ k, 0 ≤ d (M + 2 * k)) ∨ (∀ k, d (M + 2 * k) ≤ 0)) ∧
      ((∀ k, 0 ≤ d (M + 2 * k + 1)) ∨ (∀ k, d (M + 2 * k + 1) ≤ 0)) := by
  by_cases c1 : ∃ n, N ≤ n ∧ 0 ≤ d n ∧ d (n + 1) ≤ 0
  · obtain ⟨n, hn, a, b⟩ := c1
    have : ∀ k, 0 ≤ d (n + 2 * k) ∧ d (n + 2 * k + 1) ≤ 0 := by
      intro k
      induction k with
      | zero => exact ⟨a, b⟩
      | succ k ih =>
        have h3 := h1 (n + 2 * k) (by omega) ih.1 ih.2
        exact ⟨h3, h2 (n + 2 * k + 1) (by omega) ih.2 h3⟩
    exact ⟨n, hn, Or.inl fun k => (this k).1, Or.inr fun k => (this k).2⟩
  by_cases c2 : ∃ n, N ≤ n ∧ d n ≤ 0 ∧ 0 ≤ d (n + 1)
  · obtain ⟨n, hn, a, b⟩ := c2
    have : ∀ k, d (n + 2 * k) ≤ 0 ∧ 0 ≤ d (n + 2 * k + 1) := by
      intro k
      induction k with
      | zero => exact ⟨a, b⟩
      | succ k ih =>
        have h3 := h2 (n + 2 * k) (by omega) ih.1 ih.2
        exact ⟨h3, h1 (n + 2 * k + 1) (by omega) ih.2 h3⟩
    exact ⟨n, hn, Or.inr fun k => (this k).1, Or.inl fun k => (this k).2⟩
  push Not at c1 c2
  refine ⟨N, le_rfl, ?_⟩
  rcases le_total 0 (d N) with h | h
  · have : ∀ j, 0 ≤ d (N + j) := by
      intro j
      induction j with
      | zero => exact h
      | succ j ih => exact (c1 (N + j) (by omega) ih).le
    exact ⟨Or.inl fun k => this (2 * k), Or.inl fun k => this (2 * k + 1)⟩
  · have : ∀ j, d (N + j) ≤ 0 := by
      intro j
      induction j with
      | zero => exact h
      | succ j ih => exact (c2 (N + j) (by omega) ih).le
    exact ⟨Or.inr fun k => this (2 * k), Or.inr fun k => this (2 * k + 1)⟩

/-- A property that passes from `n` to `n + 2` finally has a constant truth value on each of the two
parity classes. -/
theorem parity_dichotomy {Q : ℕ → Prop} (h : ∀ n, Q n → Q (n + 2)) :
    ∃ N, ((∀ k, Q (N + 2 * k)) ∨ (∀ k, ¬ Q (N + 2 * k))) ∧
      ((∀ k, Q (N + 2 * k + 1)) ∨ (∀ k, ¬ Q (N + 2 * k + 1))) := by
  have hh : ∀ n j, Q n → Q (n + 2 * j) := by
    intro n j hn
    induction j with
    | zero => exact hn
    | succ j ih => exact h _ ih
  have hev : ∃ i, (∀ k, i ≤ k → Q (2 * k)) ∨ (∀ k, i ≤ k → ¬ Q (2 * k)) := by
    by_cases c : ∃ i, Q (2 * i)
    · obtain ⟨i, hi⟩ := c
      refine ⟨i, Or.inl fun k hk => ?_⟩
      have := hh _ (k - i) hi
      rwa [show 2 * i + 2 * (k - i) = 2 * k by omega] at this
    · push Not at c
      exact ⟨0, Or.inr fun k _ => c k⟩
  have hod : ∃ i, (∀ k, i ≤ k → Q (2 * k + 1)) ∨ (∀ k, i ≤ k → ¬ Q (2 * k + 1)) := by
    by_cases c : ∃ i, Q (2 * i + 1)
    · obtain ⟨i, hi⟩ := c
      refine ⟨i, Or.inl fun k hk => ?_⟩
      have := hh _ (k - i) hi
      rwa [show 2 * i + 1 + 2 * (k - i) = 2 * k + 1 by omega] at this
    · push Not at c
      exact ⟨0, Or.inr fun k _ => c k⟩
  obtain ⟨i, hi⟩ := hev
  obtain ⟨j, hj⟩ := hod
  refine ⟨2 * (i + j), hi.imp (fun hi k => ?_) (fun hi k => ?_),
    hj.imp (fun hj k => ?_) (fun hj k => ?_)⟩
  · rw [← mul_add]; exact hi _ (by omega)
  · rw [← mul_add]; exact hi _ (by omega)
  · rw [← mul_add]; exact hj _ (by omega)
  · rw [← mul_add]; exact hj _ (by omega)

section
variable {α b γ A C : ℝ}

/-- With `A > 0`, one parity class cannot tend to `0` while the other tends to a positive number. -/
theorem no_zero_limit (hb : 0 < b) (hA : 0 < A) (hC : 0 ≤ C) {x : ℕ → ℝ}
    (hpos : ∀ n, 0 < x n) (hsol : IsSolution α b γ A 1 C x) {N : ℕ} {q : ℝ} (hq : 0 < q)
    (h0 : Tendsto (fun k => x (N + 2 * k)) atTop (𝓝 0))
    (h1 : Tendsto (fun k => x (N + 2 * k + 1)) atTop (𝓝 q)) : False := by
  have h0' : Tendsto (fun k => x (N + 2 * k + 2)) atTop (𝓝 0) := h0.comp (tendsto_add_atTop_nat 1)
  have h1' : Tendsto (fun k => x (N + 2 * k + 3)) atTop (𝓝 q) := h1.comp (tendsto_add_atTop_nat 1)
  have hmul : ∀ n, x (n + 2) * (A + 1 * x (n + 1) * x n + C * x n)
      = α + b * x (n + 1) * x n + γ * x n := fun n => by
    rw [hsol n, div_mul_cancel₀ _ (den_pos hA.le one_pos hC (hpos _) (hpos _)).ne']
  -- the limits
  have e1 : α = 0 := by
    have l1 := h0'.mul (((h1.const_mul 1).mul h0).const_add A |>.add (h0.const_mul C))
    have l2 := ((h1.const_mul b).mul h0).const_add α |>.add (h0.const_mul γ)
    have := tendsto_nhds_unique (l1.congr fun k => hmul (N + 2 * k)) l2
    linarith
  have e2 : γ = A + C * q := by
    have l1 := h1'.mul (((h0'.const_mul 1).mul h1).const_add A |>.add (h1.const_mul C))
    have l2 := ((h0'.const_mul b).mul h1).const_add α |>.add (h1.const_mul γ)
    have := tendsto_nhds_unique (l1.congr fun k => hmul (N + 2 * k + 1)) l2
    rw [e1] at this
    have : q * (γ - (A + C * q)) = 0 := by linear_combination -this
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hq.ne'
    · linarith
  have l3 : Tendsto (fun k => b * x (N + 2 * k + 1) + γ -
      (A + 1 * x (N + 2 * k + 1) * x (N + 2 * k) + C * x (N + 2 * k))) atTop
      (𝓝 (b * q + γ - (A + 1 * q * 0 + C * 0))) :=
    ((h1.const_mul b).add_const γ).sub
      (((h1.const_mul 1).mul h0).const_add A |>.add (h0.const_mul C))
  have hlim : 0 < b * q + γ - (A + 1 * q * 0 + C * 0) := by
    rw [e2]
    have : 0 < b * q := by positivity
    have : 0 ≤ C * q := by positivity
    linarith
  obtain ⟨K, hK⟩ := eventually_atTop.1 (l3.eventually (lt_mem_nhds hlim))
  have hstep : ∀ k, K ≤ k → x (N + 2 * k) ≤ x (N + 2 * (k + 1)) := by
    intro k hk
    have h2 := hK k hk
    have h3 := hmul (N + 2 * k)
    have hd := den_pos hA.le one_pos hC (hpos (N + 2 * k + 1)) (hpos (N + 2 * k))
    have h4 := mul_pos (hpos (N + 2 * k)) h2
    rw [e1] at h3
    change x (N + 2 * k) ≤ x (N + 2 * k + 2)
    refine le_of_mul_le_mul_right ?_ hd
    rw [h3]
    linarith
  have hge : ∀ k, K ≤ k → x (N + 2 * K) ≤ x (N + 2 * k) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih => exact ih.trans (hstep k hk)
  have := ge_of_tendsto h0 (eventually_atTop.2 ⟨K, hge⟩)
  exact absurd (hpos (N + 2 * K)) (not_lt.2 this)

/-- If both parity classes converge, the solution converges, provided `A > 0` or both limits are
positive. -/
theorem converges_of_parity (hb : 0 < b) (hα : 0 ≤ α) (hA : 0 ≤ A) (hC : 0 ≤ C) {x : ℕ → ℝ}
    (hpos : ∀ n, 0 < x n) (hsol : IsSolution α b γ A 1 C x) {N : ℕ} {p q : ℝ}
    (h0 : Tendsto (fun k => x (N + 2 * k)) atTop (𝓝 p))
    (h1 : Tendsto (fun k => x (N + 2 * k + 1)) atTop (𝓝 q))
    (h : 0 < A ∨ (0 < p ∧ 0 < q)) : ∃ L, Tendsto x atTop (𝓝 L) := by
  have h0' : Tendsto (fun k => x (N + 2 * k + 2)) atTop (𝓝 p) := h0.comp (tendsto_add_atTop_nat 1)
  have h1' : Tendsto (fun k => x (N + 2 * k + 3)) atTop (𝓝 q) := h1.comp (tendsto_add_atTop_nat 1)
  have hp : 0 ≤ p := ge_of_tendsto' h0 fun k => (hpos _).le
  have hq : 0 ≤ q := ge_of_tendsto' h1 fun k => (hpos _).le
  suffices hpq : p = q by
    subst hpq
    exact ⟨p, tendsto_of_parity_eq h0 h1⟩
  have hboth : 0 < p → 0 < q → p = q := by
    intro hp hq
    have hd1 := (den_pos hA one_pos hC hq hp).ne'
    have hd2 := (den_pos hA one_pos hC hp hq).ne'
    refine period_two (β := b) (γ := γ) hb.le hA one_pos hC hα (Or.inr hb) hp hq ?_ ?_
    · have l := (((h1.const_mul b).mul h0).const_add α |>.add (h0.const_mul γ)).div
        (((h1.const_mul 1).mul h0).const_add A |>.add (h0.const_mul C)) hd1
      exact tendsto_nhds_unique l (h0'.congr fun k => hsol (N + 2 * k))
    · have l := (((h0'.const_mul b).mul h1).const_add α |>.add (h1.const_mul γ)).div
        (((h0'.const_mul 1).mul h1).const_add A |>.add (h1.const_mul C)) hd2
      exact tendsto_nhds_unique l (h1'.congr fun k => hsol (N + 2 * k + 1))
  rcases h with hA' | ⟨hp', hq'⟩
  · rcases hp.lt_or_eq with hp' | hp' <;> rcases hq.lt_or_eq with hq' | hq'
    · exact hboth hp' hq'
    · subst hq'
      refine (no_zero_limit (N := N + 1) hb hA' hC hpos hsol hp' ?_ ?_).elim
      · exact h1.congr fun k => by rw [show N + 1 + 2 * k = N + 2 * k + 1 by ring]
      · exact h0'.congr fun k => by rw [show N + 1 + 2 * k + 1 = N + 2 * k + 2 by ring]
    · subst hp'
      exact (no_zero_limit hb hA' hC hpos hsol hq' h0 h1).elim
    · rw [← hp', ← hq']
  · exact hboth hp' hq'

/-- **Lemma M.** Let the terms of a solution, from the index `N` on, lie in a set `J` of positive
numbers and be bounded by `U`. Let `f` be non-decreasing in `y` on `J`, and either non-decreasing or
non-increasing in `x` on `J`. If `A > 0`, or if the terms stay above a positive number, the solution
converges. -/
theorem lemma_M (hb : 0 < b) (hα : 0 ≤ α) (hA : 0 ≤ A) (hC : 0 ≤ C) {x : ℕ → ℝ}
    (hpos : ∀ n, 0 < x n) (hsol : IsSolution α b γ A 1 C x) {J : Set ℝ} {N : ℕ} {U : ℝ}
    (hJ : ∀ n, N ≤ n → x n ∈ J) (hU : ∀ n, N ≤ n → x n ≤ U)
    (hy : ∀ u ∈ J, ∀ v ∈ J, ∀ v' ∈ J, v ≤ v' → step α b γ A 1 C u v ≤ step α b γ A 1 C u v')
    (hx : (∀ u ∈ J, ∀ u' ∈ J, ∀ v ∈ J, u ≤ u' → step α b γ A 1 C u v ≤ step α b γ A 1 C u' v) ∨
      (∀ u ∈ J, ∀ u' ∈ J, ∀ v ∈ J, u ≤ u' → step α b γ A 1 C u' v ≤ step α b γ A 1 C u v))
    (h : 0 < A ∨ ∃ l, 0 < l ∧ ∀ n, N ≤ n → l ≤ x n) : ∃ L, Tendsto x atTop (𝓝 L) := by
  have hrec : ∀ n, step α b γ A 1 C (x (n + 1)) (x n) = x (n + 2) := fun n => (hsol n).symm
  have hrec' : ∀ n, step α b γ A 1 C (x (n + 3)) (x (n + 2)) = x (n + 4) := fun n => hrec (n + 2)
  let d : ℕ → ℝ := fun n => x (n + 2) - x n
  have hsign : ∃ M, N ≤ M ∧ ((∀ k, 0 ≤ d (M + 2 * k)) ∨ (∀ k, d (M + 2 * k) ≤ 0)) ∧
      ((∀ k, 0 ≤ d (M + 2 * k + 1)) ∨ (∀ k, d (M + 2 * k + 1) ≤ 0)) := by
    rcases hx with hx | hx
    · refine sign_pattern_mono (fun n hn h1 h2 => ?_) (fun n hn h1 h2 => ?_)
      · have k1 : x n ≤ x (n + 2) := sub_nonneg.1 h1
        have k2 : x (n + 1) ≤ x (n + 3) := sub_nonneg.1 h2
        refine sub_nonneg.2 (?_ : x (n + 2) ≤ x (n + 4))
        rw [← hrec n, ← hrec' n]
        exact (hy _ (hJ _ (by omega)) _ (hJ _ hn) _ (hJ _ (by omega)) k1).trans
          (hx _ (hJ _ (by omega)) _ (hJ _ (by omega)) _ (hJ _ (by omega)) k2)
      · have k1 : x (n + 2) ≤ x n := sub_nonpos.1 h1
        have k2 : x (n + 3) ≤ x (n + 1) := sub_nonpos.1 h2
        refine sub_nonpos.2 (?_ : x (n + 4) ≤ x (n + 2))
        rw [← hrec n, ← hrec' n]
        exact (hx _ (hJ _ (by omega)) _ (hJ _ (by omega)) _ (hJ _ (by omega)) k2).trans
          (hy _ (hJ _ (by omega)) _ (hJ _ (by omega)) _ (hJ _ hn) k1)
    · refine sign_pattern_anti (fun n hn h1 h2 => ?_) (fun n hn h1 h2 => ?_)
      · have k1 : x n ≤ x (n + 2) := sub_nonneg.1 h1
        have k2 : x (n + 3) ≤ x (n + 1) := sub_nonpos.1 h2
        refine sub_nonneg.2 (?_ : x (n + 2) ≤ x (n + 4))
        rw [← hrec n, ← hrec' n]
        exact (hy _ (hJ _ (by omega)) _ (hJ _ hn) _ (hJ _ (by omega)) k1).trans
          (hx _ (hJ _ (by omega)) _ (hJ _ (by omega)) _ (hJ _ (by omega)) k2)
      · have k1 : x (n + 2) ≤ x n := sub_nonpos.1 h1
        have k2 : x (n + 1) ≤ x (n + 3) := sub_nonneg.1 h2
        refine sub_nonpos.2 (?_ : x (n + 4) ≤ x (n + 2))
        rw [← hrec n, ← hrec' n]
        exact (hx _ (hJ _ (by omega)) _ (hJ _ (by omega)) _ (hJ _ (by omega)) k2).trans
          (hy _ (hJ _ (by omega)) _ (hJ _ (by omega)) _ (hJ _ hn) k1)
  obtain ⟨M, hM, s0, s1⟩ := hsign
  obtain ⟨p, hp⟩ := converges_of_sign (u := fun k => x (M + 2 * k)) (l := 0) (U := U)
    (fun k => (hpos _).le) (fun k => hU _ (by omega))
    (s0.imp (fun h k => sub_nonneg.1 (h k)) (fun h k => sub_nonpos.1 (h k)))
  obtain ⟨q, hq⟩ := converges_of_sign (u := fun k => x (M + 2 * k + 1)) (l := 0) (U := U)
    (fun k => (hpos _).le) (fun k => hU _ (by omega))
    (s1.imp (fun h k => sub_nonneg.1 (h k)) (fun h k => sub_nonpos.1 (h k)))
  refine converges_of_parity hb hα hA hC hpos hsol hp hq (h.imp_right ?_)
  rintro ⟨l, hl, hlx⟩
  exact ⟨hl.trans_le (ge_of_tendsto' hp fun k => hlx _ (by omega)),
    hl.trans_le (ge_of_tendsto' hq fun k => hlx _ (by omega))⟩

end

section
variable {α b γ A C : ℝ}

/-! ### Case III: `α ≤ b A` and `γ ≤ b C` -/

/-- **Case III.** -/
theorem case_III (hb : 0 < b) (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (ha' : α - b * A ≤ 0) (hc' : γ - b * C ≤ 0) {x : ℕ → ℝ} (hx0 : 0 < x 0) (hx1 : 0 < x 1)
    (hsol : IsSolution α b γ A 1 C x) : ∃ L, Tendsto x atTop (𝓝 L) := by
  have hpos := hsol.pos hα hb.le hγ hA one_pos hC (Or.inr hb) hx0 hx1
  have hrec : ∀ n, step α b γ A 1 C (x (n + 1)) (x n) = x (n + 2) := fun n => (hsol n).symm
  have hD : ∀ n, 0 < A + 1 * x (n + 1) * x n + C * x n := fun n =>
    den_pos hA one_pos hC (hpos _) (hpos _)
  have hs : ∀ y, 0 < y → (α - b * A) + (γ - b * C) * y ≤ 0 := fun y hy => by
    have := mul_nonpos_of_nonpos_of_nonneg hc' hy.le
    linarith
  have hup : ∀ n, x (n + 2) ≤ b := fun n => by
    have h1 := step_sub_b (α := α) (b := b) (γ := γ) hA hC (hpos (n + 1)) (hpos n)
    rw [hrec] at h1
    have h2 := div_nonpos_of_nonpos_of_nonneg (hs _ (hpos n)) (hD n).le
    linarith
  have hmonx : ∀ u, 0 < u → ∀ u' v, 0 < v → u ≤ u' →
      step α b γ A 1 C u v ≤ step α b γ A 1 C u' v :=
    fun u hu u' v hv h => step_mono_x hA hC hu h hv (hs v hv)
  rcases hA.lt_or_eq with hA' | hA'
  swap
  · -- `A = 0`: a first-order equation
    subst hA'
    have hα0 : α = 0 := by linarith
    subst hα0
    have hg : ∀ n, x (n + 2) = (b * x (n + 1) + γ) / (x (n + 1) + C) := fun n => by
      have h1 := hpos n
      have h2 := hpos (n + 1)
      rw [hsol n, div_eq_div_iff (hD n).ne' (by positivity)]
      ring
    have hmon : ∀ s t, 0 < s → s ≤ t → (b * s + γ) / (s + C) ≤ (b * t + γ) / (t + C) := by
      intro s t hs hst
      have ht := hs.trans_le hst
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg (sub_nonneg.2 hst) (sub_nonneg.2 (by linarith : γ ≤ b * C))]
    obtain ⟨p, hp⟩ := converges_of_sign (u := fun k => x (k + 2)) (l := 0) (U := b)
      (fun k => (hpos _).le) hup (by
        rcases le_total (x 1) (x 2) with h | h
        · left
          have : ∀ k, x (k + 1) ≤ x (k + 2) := by
            intro k
            induction k with
            | zero => exact h
            | succ k ih =>
              rw [hg k, hg (k + 1)]
              exact hmon _ _ (hpos _) ih
          exact fun k => this (k + 1)
        · right
          have : ∀ k, x (k + 2) ≤ x (k + 1) := by
            intro k
            induction k with
            | zero => exact h
            | succ k ih =>
              rw [hg k, hg (k + 1)]
              exact hmon _ _ (hpos _) ih
          exact fun k => this (k + 1))
    exact ⟨p, (tendsto_add_atTop_iff_nat 2).1 hp⟩
  -- `A > 0`; `E x = a' x + m` decides the monotonicity in `y`
  let E : ℝ → ℝ := fun s => (α - b * A) * s + (α * C - γ * A)
  -- the case where finally `E ≤ 0`
  have caseM : ∀ N, (∀ n, N ≤ n → E (x n) ≤ 0) → ∃ L, Tendsto x atTop (𝓝 L) := by
    intro N hN
    refine lemma_M hb hα hA hC hpos hsol (J := {s | 0 < s ∧ E s ≤ 0}) (N := N + 2) (U := b)
      (fun n hn => ⟨hpos n, hN n (by omega)⟩) (fun n hn => ?_)
      (fun u hu v hv v' _ h => step_mono_y hA hC hu.1 hv.1 h hu.2)
      (Or.inl fun u hu u' _ v hv h => hmonx u hu.1 u' v hv.1 h) (Or.inl hA')
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ n by omega)
    exact hup m
  -- the case where finally `E ≥ 0`
  have casem : 0 < α * C - γ * A → ∀ N, (∀ n, N ≤ n → 0 ≤ E (x n)) →
      ∃ L, Tendsto x atTop (𝓝 L) := by
    intro hm N hN
    have hα0 : 0 < α := by
      rcases hα.lt_or_eq with h | h
      · exact h
      · rw [← h] at hm
        have : 0 ≤ γ * A := by positivity
        linarith
    obtain ⟨U, hUb, hUE, hUmax⟩ : ∃ U, U ≤ b ∧ 0 ≤ E U ∧ ∀ s, s ≤ b → 0 ≤ E s → s ≤ U := by
      rcases ha'.lt_or_eq with h | h
      · refine ⟨min b ((α * C - γ * A) / -(α - b * A)), min_le_left _ _, ?_, ?_⟩
        · have h1 := min_le_right b ((α * C - γ * A) / -(α - b * A))
          rw [le_div_iff₀ (by linarith)] at h1
          simp only [E]
          linarith
        · intro s hs hE
          refine le_min hs ?_
          rw [le_div_iff₀ (by linarith)]
          simp only [E] at hE
          linarith
      · refine ⟨b, le_rfl, ?_, fun s hs _ => hs⟩
        simp only [E, h, zero_mul, zero_add]
        exact hm.le
    set l := α / (A + b * b + C * b) with hl
    have hl0 : 0 < l := by positivity
    have hmem : ∀ᶠ n in atTop, x n ∈ Icc l U := by
      filter_upwards [eventually_ge_atTop (N + 4)] with n hn
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 4 ≤ n by omega)
      refine ⟨?_, hUmax _ (hup (m + 2)) (hN _ (by omega))⟩
      have h1 := hpos (m + 2)
      have h2 := hpos (m + 3)
      have u1 : x (m + 2) ≤ b := hup m
      have u2 : x (m + 3) ≤ b := hup (m + 1)
      have h3 : x (m + 4) = _ := hsol (m + 2)
      have e : x (m + 2 + 1) = x (m + 3) := rfl
      rw [h3, hl, e]
      refine div_le_div₀ (by positivity) ?_ (by positivity) ?_
      · have : 0 < b * x (m + 3) * x (m + 2) := by positivity
        have : 0 ≤ γ * x (m + 2) := by positivity
        linarith
      · have := mul_le_mul u2 u1 h1.le hb.le
        have := mul_le_mul_of_nonneg_left u1 hC
        linarith
    have hK0 : ∀ e ∈ Icc l U, 0 < e := fun e he => hl0.trans_le he.1
    obtain ⟨I, S, hlI, hIS, hSU, hbd, ⟨u, hu, v, hv, huv⟩, ⟨u', hu', v', hv', huv'⟩⟩ :=
      exists_extreme_values hmem (Eventually.of_forall fun n => (hrec n).symm)
        (continuousOn_step (α := α) (β := b) (γ := γ) hA one_pos hC hK0)
    have hI0 : 0 < I := hl0.trans_le hlI
    have hS0 : 0 < S := hI0.trans_le hIS
    have hES : ∀ s, s ≤ S → 0 ≤ E s := by
      intro s hs
      have := mul_le_mul_of_nonpos_left (hs.trans hSU) ha'
      simp only [E] at hUE ⊢
      linarith
    refine ⟨I, tendsto_of_bounds (squeeze_mixed (α := α) (b := b) hγ hA hC hI0 hS0 ?_ ?_) hbd⟩
    · calc S = step α b γ A 1 C u v := huv.symm
        _ ≤ step α b γ A 1 C S v := hmonx u (hI0.trans_le hu.1) S v (hI0.trans_le hv.1) hu.2
        _ ≤ step α b γ A 1 C S I := step_anti_y hA hC hS0 hI0 hv.1 (hES S le_rfl)
    · calc step α b γ A 1 C I S ≤ step α b γ A 1 C I v' :=
            step_anti_y hA hC hI0 (hI0.trans_le hv'.1) hv'.2 (hES I hIS)
        _ ≤ step α b γ A 1 C u' v' := hmonx I hI0 u' v' (hI0.trans_le hv'.1) hu'.1
        _ = I := huv'
  rcases le_or_gt (α * C - γ * A) 0 with hm | hm
  · refine caseM 0 fun n _ => ?_
    have := mul_nonpos_of_nonpos_of_nonneg ha' (hpos n).le
    simp only [E]
    linarith
  -- how the sign of `E` passes from one term to the next
  have hEstep : ∀ n, E (x (n + 2)) * (A * (A + 1 * x (n + 1) * x n + C * x n)) =
      ((α - b * A) * α + (α * C - γ * A) * A) * (A + 1 * x (n + 1) * x n + C * x n)
        + -(α - b * A) * x n * E (x (n + 1)) := by
    intro n
    have h1 : x (n + 2) * (A + 1 * x (n + 1) * x n + C * x n)
        = α + b * x (n + 1) * x n + γ * x n := by rw [hsol n, div_mul_cancel₀ _ (hD n).ne']
    simp only [E]
    linear_combination (α - b * A) * A * h1
  have hAD : ∀ n, 0 < A * (A + 1 * x (n + 1) * x n + C * x n) := fun n => mul_pos hA' (hD n)
  rcases le_or_gt ((α - b * A) * α + (α * C - γ * A) * A) 0 with hw | hw
  · by_cases c : ∃ n, E (x (n + 1)) ≤ 0
    · obtain ⟨n, hn⟩ := c
      refine caseM (n + 1) fun j hj => ?_
      induction j, hj using Nat.le_induction with
      | base => exact hn
      | succ j hj ih =>
        obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ j by omega)
        have k1 := mul_nonpos_of_nonpos_of_nonneg hw (hD i).le
        have k2 := mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg (neg_nonneg.2 ha') (hpos i).le) ih
        have k3 := hEstep i
        by_contra hcon
        have := mul_pos (not_le.1 hcon) (hAD i)
        change 0 < E (x (i + 2)) * _ at this
        linarith
    · push Not at c
      refine casem hm 1 fun n hn => ?_
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hn
      exact (c i).le
  · by_cases c : ∃ n, 0 ≤ E (x (n + 1))
    · obtain ⟨n, hn⟩ := c
      refine casem hm (n + 1) fun j hj => ?_
      induction j, hj using Nat.le_induction with
      | base => exact hn
      | succ j hj ih =>
        obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ j by omega)
        have k1 := mul_nonneg hw.le (hD i).le
        have k2 := mul_nonneg (mul_nonneg (neg_nonneg.2 ha') (hpos i).le) ih
        have k3 := hEstep i
        by_contra hcon
        have := mul_neg_of_neg_of_pos (not_le.1 hcon) (hAD i)
        change E (x (i + 2)) * _ < 0 at this
        linarith
    · push Not at c
      refine caseM 1 fun n hn => ?_
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hn
      exact (c i).le

/-! ### Case II: `α < b A` and `γ > b C` -/

/-- Case II, mixed classes, first kind: `a' + c' b ≤ 0`; the terms at even distance from `N` are at
most `b`, those at odd distance satisfy `a' + c' x > 0`. -/
theorem mixed_II_1 (hb : 0 < b) (hα : 0 ≤ α) (hA : 0 < A) (hC : 0 ≤ C)
    (hc' : 0 < γ - b * C) {x : ℕ → ℝ} (hpos : ∀ n, 0 < x n)
    (hsol : IsSolution α b γ A 1 C x) (hbs : (α - b * A) + (γ - b * C) * b ≤ 0) {N : ℕ}
    (h0 : ∀ k, x (N + 2 * k) ≤ b)
    (h1 : ∀ k, 0 < (α - b * A) + (γ - b * C) * x (N + 2 * k + 1)) :
    ∃ L, Tendsto x atTop (𝓝 L) := by
  have hD : ∀ n, 0 < A + 1 * x (n + 1) * x n + C * x n := fun n =>
    den_pos hA.le one_pos hC (hpos _) (hpos _)
  have hmul : ∀ n, x (n + 2) * (A + 1 * x (n + 1) * x n + C * x n)
      = α + b * x (n + 1) * x n + γ * x n := fun n => by
    rw [hsol n, div_mul_cancel₀ _ (hD n).ne']
  have hv : ∀ k, b < x (N + 2 * k + 1) := fun k => by
    have : (γ - b * C) * b < (γ - b * C) * x (N + 2 * k + 1) := by linarith [h1 k]
    exact lt_of_mul_lt_mul_left this hc'.le
  -- the upper class decreases
  have hvdec : ∀ k, x (N + 2 * (k + 1) + 1) ≤ x (N + 2 * k + 1) := by
    intro k
    change x (N + 2 * k + 1 + 2) ≤ x (N + 2 * k + 1)
    set y := x (N + 2 * k + 1) with hy
    have hy0 : 0 < y := hpos _
    have hyb := hv k
    rw [← hy] at hyb
    have e := hmul (N + 2 * k + 1)
    rw [← hy] at e
    have hd := hD (N + 2 * k + 1)
    rw [← hy] at hd
    refine le_of_mul_le_mul_right ?_ hd
    rw [e]
    have hu := hpos (N + 2 * k + 1 + 1)
    have p1 : 0 < x (N + 2 * k + 1 + 1) * y * (y - b) :=
      mul_pos (mul_pos hu hy0) (sub_pos.2 hyb)
    -- `Q(y) = C y² + (A - γ) y - α ≥ 0`
    have p2 : 0 ≤ C * y ^ 2 + (A - γ) * y - α := by
      have : 0 ≤ b * (C * y ^ 2 + (A - γ) * y - α) := by
        have q1 : 0 ≤ (b * C * y + α) * (y - b) := by
          have := sub_pos.2 hyb
          positivity
        have q2 : 0 ≤ -((α - b * A) + (γ - b * C) * b) * y := by
          have : 0 ≤ -((α - b * A) + (γ - b * C) * b) := by linarith
          positivity
        linarith
      exact nonneg_of_mul_nonneg_right this hb
    linarith
  obtain ⟨q, hq⟩ := converges_of_sign (u := fun k => x (N + 2 * k + 1)) (l := b)
    (U := x (N + 1)) (fun k => (hv k).le) (fun k => by
      induction k with
      | zero => exact le_rfl
      | succ k ih => exact (hvdec k).trans ih) (Or.inr hvdec)
  have hqb : b ≤ q := ge_of_tendsto' hq fun k => (hv k).le
  have hq0 := hb.trans_le hqb
  rcases hbs.lt_or_eq with hlt | heq
  · -- `q > b`, and the lower class is determined by the upper one
    have hqs : 0 ≤ (α - b * A) + (γ - b * C) * q :=
      ge_of_tendsto' ((hq.const_mul _).const_add _) fun k => (h1 k).le
    have hqb' : b < q := by
      have : (γ - b * C) * b < (γ - b * C) * q := by linarith
      exact lt_of_mul_lt_mul_left this hc'.le
    have hq' : Tendsto (fun k => x (N + 2 * k + 3)) atTop (𝓝 q) := hq.comp (tendsto_add_atTop_nat 1)
    have hl := ((((hq.const_mul γ).const_add α).sub (hq'.const_mul A)).sub
      ((hq.const_mul C).mul hq')).div (hq.mul (hq'.sub_const b))
      (mul_pos hq0 (sub_pos.2 hqb')).ne'
    have hu : Tendsto (fun k => x (N + 2 * k + 2)) atTop (𝓝 _) := hl.congr fun k => by
      have k1 := hpos (N + 2 * k + 1)
      have k2 : b < x (N + 2 * k + 3) := hv (k + 1)
      have e : x (N + 2 * k + 3) * (A + 1 * x (N + 2 * k + 2) * x (N + 2 * k + 1)
          + C * x (N + 2 * k + 1)) = _ := hmul (N + 2 * k + 1)
      change x (N + 2 * k + 3) * (A + 1 * x (N + 2 * k + 2) * x (N + 2 * k + 1)
          + C * x (N + 2 * k + 1)) = α + b * x (N + 2 * k + 2) * x (N + 2 * k + 1)
          + γ * x (N + 2 * k + 1) at e
      simp only [Pi.div_apply]
      rw [div_eq_iff (mul_pos k1 (sub_pos.2 k2)).ne']
      linear_combination -e
    exact converges_of_parity hb hα hA.le hC hpos hsol
      ((tendsto_add_atTop_iff_nat (f := fun k => x (N + 2 * k)) 1).1 hu) hq (Or.inl hA)
  · -- `a' = - b c'`: the lower class increases
    have hcA : γ - b * C ≤ A := by
      have : b * (γ - b * C) ≤ b * A := by linarith
      exact le_of_mul_le_mul_left this hb
    obtain ⟨p, hp⟩ := converges_of_sign (u := fun k => x (N + 2 * k)) (l := 0) (U := b)
      (fun k => (hpos _).le) h0 (Or.inl fun k => by
        change x (N + 2 * k) ≤ x (N + 2 * k + 2)
        refine le_of_mul_le_mul_right ?_ (hD (N + 2 * k))
        rw [hmul]
        have k1 := sub_nonneg.2 (h0 k)
        have k2 := hpos (N + 2 * k)
        have k3 := hpos (N + 2 * k + 1)
        have k4 : 0 ≤ (b - x (N + 2 * k)) * (A - (γ - b * C)) := mul_nonneg k1 (sub_nonneg.2 hcA)
        have k5 : 0 ≤ (b - x (N + 2 * k)) * ((x (N + 2 * k + 1) + C) * x (N + 2 * k)) := by
          positivity
        linarith)
    exact converges_of_parity hb hα hA.le hC hpos hsol hp hq (Or.inl hA)

/-- Case II, mixed classes, second kind: `a' + c' b > 0`; the terms at even distance from `N`
satisfy `a' + c' x ≤ 0`, those at odd distance `a' + c' x > 0`. -/
theorem mixed_II_2 (hb : 0 < b) (hα : 0 ≤ α) (hA : 0 < A) (hC : 0 ≤ C)
    (hc' : 0 < γ - b * C) {x : ℕ → ℝ} (hpos : ∀ n, 0 < x n)
    (hsol : IsSolution α b γ A 1 C x) (hbs : 0 < (α - b * A) + (γ - b * C) * b) {N : ℕ}
    (h0 : ∀ k, (α - b * A) + (γ - b * C) * x (N + 2 * k) ≤ 0) :
    ∃ L, Tendsto x atTop (𝓝 L) := by
  have hD : ∀ n, 0 < A + 1 * x (n + 1) * x n + C * x n := fun n =>
    den_pos hA.le one_pos hC (hpos _) (hpos _)
  have hmul : ∀ n, x (n + 2) * (A + 1 * x (n + 1) * x n + C * x n)
      = α + b * x (n + 1) * x n + γ * x n := fun n => by
    rw [hsol n, div_mul_cancel₀ _ (hD n).ne']
  have hu : ∀ k, x (N + 2 * k) < b := fun k => by
    have : (γ - b * C) * x (N + 2 * k) < (γ - b * C) * b := by linarith [h0 k]
    exact lt_of_mul_lt_mul_left this hc'.le
  have hinc : ∀ k, x (N + 2 * k) ≤ x (N + 2 * (k + 1)) := by
    intro k
    change x (N + 2 * k) ≤ x (N + 2 * k + 2)
    refine le_of_mul_le_mul_right ?_ (hD (N + 2 * k))
    rw [hmul]
    have hub := hu k
    have hy0 := hpos (N + 2 * k)
    have hx0 := hpos (N + 2 * k + 1)
    set y := x (N + 2 * k) with hy
    have p1 : 0 < x (N + 2 * k + 1) * y * (b - y) := mul_pos (mul_pos hx0 hy0) (sub_pos.2 hub)
    have p2 : C * y ^ 2 + (A - γ) * y - α ≤ 0 := by
      have : b * (C * y ^ 2 + (A - γ) * y - α) ≤ 0 := by
        have q1 : 0 ≤ (b * C * y + α) * (b - y) := by
          have := sub_pos.2 hub
          positivity
        have q2 : 0 < ((α - b * A) + (γ - b * C) * b) * y := by positivity
        linarith
      by_contra h
      exact absurd (mul_pos hb (not_le.1 h)) (not_lt.2 this)
    linarith
  obtain ⟨p, hp⟩ := converges_of_sign (u := fun k => x (N + 2 * k)) (l := 0) (U := b)
    (fun k => (hpos _).le) (fun k => (hu k).le) (Or.inl hinc)
  have hp0 : 0 < p := by
    have : x N ≤ p := ge_of_tendsto' hp fun k => by
      induction k with
      | zero => exact le_rfl
      | succ k ih => exact ih.trans (hinc k)
    exact (hpos N).trans_le this
  have hpb : p < b := by
    have hs : (α - b * A) + (γ - b * C) * p ≤ 0 :=
      le_of_tendsto' ((hp.const_mul _).const_add _) h0
    have : (γ - b * C) * p < (γ - b * C) * b := by linarith
    exact lt_of_mul_lt_mul_left this hc'.le
  have hp' : Tendsto (fun k => x (N + 2 * k + 2)) atTop (𝓝 p) := hp.comp (tendsto_add_atTop_nat 1)
  have hl := ((((hp.const_mul γ).const_add α).sub (hp'.const_mul A)).sub
    ((hp.const_mul C).mul hp')).div (hp.mul (hp'.sub_const b))
    (mul_neg_of_pos_of_neg hp0 (sub_neg.2 hpb)).ne
  have hq : Tendsto (fun k => x (N + 2 * k + 1)) atTop (𝓝 _) := hl.congr fun k => by
    have k1 := hpos (N + 2 * k)
    have k2 : x (N + 2 * k + 2) < b := hu (k + 1)
    have e := hmul (N + 2 * k)
    simp only [Pi.div_apply]
    rw [div_eq_iff (mul_neg_of_pos_of_neg k1 (sub_neg.2 k2)).ne]
    linear_combination -e
  exact converges_of_parity hb hα hA.le hC hpos hsol hp hq (Or.inl hA)

/-- **Case II.** -/
theorem case_II (hb : 0 < b) (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (ha' : α - b * A < 0) (hc' : 0 < γ - b * C) {x : ℕ → ℝ} (hx0 : 0 < x 0) (hx1 : 0 < x 1)
    (hsol : IsSolution α b γ A 1 C x) : ∃ L, Tendsto x atTop (𝓝 L) := by
  have hpos := hsol.pos hα hb.le hγ hA one_pos hC (Or.inr hb) hx0 hx1
  have hA' : 0 < A := by
    rcases hA.lt_or_eq with h | h
    · exact h
    · rw [← h] at ha'; linarith
  have hrec : ∀ n, step α b γ A 1 C (x (n + 1)) (x n) = x (n + 2) := fun n => (hsol n).symm
  have hD : ∀ n, 0 < A + 1 * x (n + 1) * x n + C * x n := fun n =>
    den_pos hA one_pos hC (hpos _) (hpos _)
  have hsub : ∀ n, x (n + 2) - b = ((α - b * A) + (γ - b * C) * x n) /
      (A + 1 * x (n + 1) * x n + C * x n) := fun n => by
    rw [← hrec]; exact step_sub_b hA hC (hpos _) (hpos _)
  have hE : ∀ s, 0 < s → (α - b * A) * s + (α * C - γ * A) ≤ 0 := by
    intro s hs
    have h1 := mul_neg_of_neg_of_pos ha' hs
    have h2 := mul_nonpos_of_nonpos_of_nonneg ha'.le hC
    have h3 := mul_pos hc' hA'
    linarith
  -- `s ≤ 0`, `s > 0` for `s = a' + c' x n`
  let s : ℕ → ℝ := fun n => (α - b * A) + (γ - b * C) * x n
  have hle : ∀ n, s n ≤ 0 → x (n + 2) ≤ b := fun n hn => by
    have h1 := hsub n
    have h2 := div_nonpos_of_nonpos_of_nonneg hn (hD n).le
    change _ = s n / _ at h1
    linarith
  have hgt : ∀ n, 0 < s n → b < x (n + 2) := fun n hn => by
    have h1 := hsub n
    have h2 := div_pos hn (hD n)
    change _ = s n / _ at h1
    linarith
  -- both classes on the same side
  have all_le : ∀ N, (∀ n, N ≤ n → s n ≤ 0) → ∃ L, Tendsto x atTop (𝓝 L) := by
    intro N hN
    refine lemma_M hb hα hA hC hpos hsol
      (J := {t | 0 < t ∧ (α - b * A) + (γ - b * C) * t ≤ 0}) (N := N + 2) (U := b)
      (fun n hn => ⟨hpos n, hN n (by omega)⟩) (fun n hn => ?_)
      (fun u hu v hv v' _ h => step_mono_y hA hC hu.1 hv.1 h (hE u hu.1))
      (Or.inl fun u hu u' _ v hv h => step_mono_x hA hC hu.1 h hv.1 hv.2) (Or.inl hA')
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ n by omega)
    exact hle m (hN m (by omega))
  have all_gt : ∀ N, (∀ n, N ≤ n → 0 < s n) → ∃ L, Tendsto x atTop (𝓝 L) := by
    intro N hN
    refine lemma_M hb hα hA hC hpos hsol
      (J := {t | 0 < t ∧ 0 < (α - b * A) + (γ - b * C) * t}) (N := N + 4)
      (U := b + (γ - b * C) / b)
      (fun n hn => ⟨hpos n, hN n (by omega)⟩) (fun n hn => ?_)
      (fun u hu v hv v' _ h => step_mono_y hA hC hu.1 hv.1 h (hE u hu.1))
      (Or.inr fun u hu u' _ v hv h => step_anti_x hA hC hu.1 h hv.1 hv.2.le) (Or.inl hA')
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 4 ≤ n by omega)
    have h3 : x (m + 4) - b = _ := hsub (m + 2)
    have k1 := hpos (m + 2)
    have k2 : b < x (m + 2 + 1) := hgt (m + 1) (hN _ (by omega))
    have : x (m + 4) - b ≤ (γ - b * C) / b := by
      rw [h3, div_le_div_iff₀ (hD (m + 2)) hb]
      have e1 : (γ - b * C) * (x (m + 2) * b) ≤ (γ - b * C) * (x (m + 2) * x (m + 2 + 1)) := by
        gcongr
      have e2 : 0 ≤ (γ - b * C) * (A + C * x (m + 2)) := by positivity
      have e3 := mul_neg_of_neg_of_pos ha' hb
      linarith
    linarith
  have key : ∃ N, ((∀ k, s (N + 2 * k) ≤ 0) ∨ (∀ k, 0 < s (N + 2 * k))) ∧
      ((∀ k, s (N + 2 * k + 1) ≤ 0) ∨ (∀ k, 0 < s (N + 2 * k + 1))) := by
    rcases le_or_gt ((α - b * A) + (γ - b * C) * b) 0 with hbs | hbs
    · obtain ⟨N, h0, h1⟩ := parity_dichotomy (Q := fun n => s n ≤ 0) (fun n hn => by
        have := mul_le_mul_of_nonneg_left (hle n hn) hc'.le
        change (α - b * A) + (γ - b * C) * x (n + 2) ≤ 0
        linarith)
      exact ⟨N, h0.imp_right fun h k => not_le.1 (h k), h1.imp_right fun h k => not_le.1 (h k)⟩
    · obtain ⟨N, h0, h1⟩ := parity_dichotomy (Q := fun n => 0 < s n) (fun n hn => by
        have := mul_le_mul_of_nonneg_left (hgt n hn).le hc'.le
        change 0 < (α - b * A) + (γ - b * C) * x (n + 2)
        linarith)
      exact ⟨N, h0.symm.imp_left fun h k => not_lt.1 (h k),
        h1.symm.imp_left fun h k => not_lt.1 (h k)⟩
  -- the mixed classes
  have mixed : ∀ N, (∀ k, s (N + 2 * k) ≤ 0) → (∀ k, 0 < s (N + 2 * k + 1)) →
      ∃ L, Tendsto x atTop (𝓝 L) := by
    intro N h0 h1
    rcases le_or_gt ((α - b * A) + (γ - b * C) * b) 0 with hbs | hbs
    · refine mixed_II_1 hb hα hA' hC hc' hpos hsol hbs (N := N + 2) (fun k => ?_) (fun k => ?_)
      · have := hle _ (h0 k)
        rwa [show N + 2 * k + 2 = N + 2 + 2 * k by ring] at this
      · have := h1 (k + 1)
        rwa [show N + 2 * (k + 1) + 1 = N + 2 + 2 * k + 1 by ring] at this
    · exact mixed_II_2 hb hα hA' hC hc' hpos hsol hbs h0
  obtain ⟨N, h0, h1⟩ := key
  have split : ∀ {P : ℕ → Prop}, (∀ k, P (N + 2 * k)) → (∀ k, P (N + 2 * k + 1)) →
      ∀ n, N ≤ n → P n := by
    intro P e o n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · exact e k
    · exact o k
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
  · exact all_le N (split (P := fun n => s n ≤ 0) h0 h1)
  · exact mixed N h0 h1
  · refine mixed (N + 1) (fun k => ?_) (fun k => ?_)
    · have := h1 k
      rwa [show N + 2 * k + 1 = N + 1 + 2 * k by ring] at this
    · have := h0 (k + 1)
      rwa [show N + 2 * (k + 1) = N + 1 + 2 * k + 1 by ring] at this
  · exact all_gt N (split (P := fun n => 0 < s n) h0 h1)

end

/-! ## The theorem for `β, B > 0` -/

/-- All four cases together, for `B = 1`. -/
theorem converges_normalised {α b γ A C : ℝ} (hα : 0 ≤ α) (hb : 0 < b) (hγ : 0 ≤ γ) (hA : 0 ≤ A)
    (hC : 0 ≤ C) {x : ℕ → ℝ} (hx0 : 0 < x 0) (hx1 : 0 < x 1) (hsol : IsSolution α b γ A 1 C x) :
    ∃ L, Tendsto x atTop (𝓝 L) := by
  rcases le_or_gt 0 (α - b * A) with ha | ha
  · rcases le_or_gt 0 (γ - b * C) with hc | hc
    · exact case_I hb hα hγ hA hC ha hc hx0 hx1 hsol
    · rcases ha.lt_or_eq with ha' | ha'
      · exact case_IV hb hγ hA hC ha' hc hx0 hx1 hsol
      · exact case_III hb hα hγ hA hC ha'.symm.le hc.le hx0 hx1 hsol
  · rcases le_or_gt (γ - b * C) 0 with hc | hc
    · exact case_III hb hα hγ hA hC ha.le hc hx0 hx1 hsol
    · exact case_II hb hα hγ hA hC ha hc hx0 hx1 hsol

/-- **Theorem (`β > 0`).** Let `β, B > 0` and `α, γ, A, C ≥ 0`. Every solution of
`x (n+2) = (α + β x (n+1) x n + γ x n) / (A + B x (n+1) x n + C x n)` with positive initial values
converges to a number `L ≥ 0`, which satisfies the equilibrium equation
`L (A + B L² + C L) = α + β L² + γ L`. If `α > 0`, then `L > 0`. -/
theorem converges_beta_pos {α β γ A B C : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hγ : 0 ≤ γ) (hA : 0 ≤ A)
    (hB : 0 < B) (hC : 0 ≤ C) {x : ℕ → ℝ} (hx0 : 0 < x 0) (hx1 : 0 < x 1)
    (h : ∀ n, x (n + 2) =
      (α + β * x (n + 1) * x n + γ * x n) / (A + B * x (n + 1) * x n + C * x n)) :
    ∃ L, 0 ≤ L ∧ (0 < α → 0 < L) ∧ L * (A + B * L ^ 2 + C * L) = α + β * L ^ 2 + γ * L ∧
      Tendsto x atTop (𝓝 L) := by
  have hsol : IsSolution α β γ A B C x := h
  have hpos := hsol.pos hα hβ.le hγ hA hB hC (Or.inr hβ) hx0 hx1
  have hsol' : IsSolution (α / B) (β / B) (γ / B) (A / B) 1 (C / B) x := by
    intro n
    have p0 := hpos n
    have p1 := hpos (n + 1)
    have hd := den_pos hA hB hC p1 p0
    have hd' := den_pos (div_nonneg hA hB.le) one_pos (div_nonneg hC hB.le) p1 p0
    rw [h n, div_eq_div_iff hd.ne' hd'.ne']
    field_simp
  obtain ⟨L, hL⟩ := converges_normalised (div_nonneg hα hB.le) (div_pos hβ hB)
    (div_nonneg hγ hB.le) (div_nonneg hA hB.le) (div_nonneg hC hB.le) hx0 hx1 hsol'
  have hL0 : 0 ≤ L := ge_of_tendsto' hL fun n => (hpos n).le
  have hL1 : Tendsto (fun n => x (n + 1)) atTop (𝓝 L) := hL.comp (tendsto_add_atTop_nat 1)
  have hL2 : Tendsto (fun n => x (n + 2)) atTop (𝓝 L) := hL.comp (tendsto_add_atTop_nat 2)
  have heq : L * (A + B * L ^ 2 + C * L) = α + β * L ^ 2 + γ * L := by
    have l1 := hL2.mul ((((hL1.const_mul B).mul hL).const_add A).add (hL.const_mul C))
    have l2 := (((hL1.const_mul β).mul hL).const_add α).add (hL.const_mul γ)
    have := tendsto_nhds_unique (l1.congr fun n => by
      rw [h n, div_mul_cancel₀ _ (den_pos hA hB hC (hpos (n + 1)) (hpos n)).ne']) l2
    linear_combination this
  refine ⟨L, hL0, fun hα' => hL0.lt_of_ne fun h0 => ?_, heq, hL⟩
  rw [← h0] at heq
  linarith

/-! ### The six conjectures with `β > 0`

A. M. Amleh, E. Camouzis, G. Ladas, *On the dynamics of a rational difference equation, Part 2*,
Int. J. Difference Equ. 3 (2008), 195-225. The conventions are those stated above for `β = 0`. -/

/-- **Conjecture 2.3** (Equation #13). Every solution of
`xₙ₊₁ = (α + xₙ xₙ₋₁) / ((A + xₙ) xₙ₋₁)` has a finite limit. -/
theorem conjecture_2_3 (α A : ℝ) (hα : 0 < α) (hA : 0 < A) (x : ℕ → ℝ)
    (hx0 : 0 ≤ x 0) (hx1 : 0 ≤ x 1) (hden : ∀ n, 0 < (A + x (n + 1)) * x n)
    (h : ∀ n, x (n + 2) = (α + x (n + 1) * x n) / ((A + x (n + 1)) * x n)) :
    ∃ L, Tendsto x atTop (𝓝 L) := by
  have p0 : 0 < x 0 := hx0.lt_of_ne fun h0 => by simpa [← h0] using hden 0
  have p1 : 0 < x 1 := hx1.lt_of_ne fun h0 => by simpa [← h0] using hden 1
  obtain ⟨L, -, -, -, hL⟩ := converges_beta_pos (α := α) (β := 1) (γ := 0) (A := 0) (B := 1)
    (C := A) hα.le one_pos le_rfl le_rfl one_pos hA.le p0 p1 fun n => by
      rw [h n]; congr 1 <;> ring
  exact ⟨L, hL⟩

/-- **Conjecture 13.1** (Equation #24). Every positive solution of
`xₙ₊₁ = (α + β xₙ xₙ₋₁) / (1 + B xₙ xₙ₋₁ + xₙ₋₁)` has a finite limit. -/
theorem conjecture_13_1 (α β B : ℝ) (hα : 0 < α) (hβ : 0 < β) (hB : 0 < B) (x : ℕ → ℝ)
    (hpos : ∀ n, 0 < x n)
    (h : ∀ n, x (n + 2) = (α + β * x (n + 1) * x n) / (1 + B * x (n + 1) * x n + x n)) :
    ∃ L, Tendsto x atTop (𝓝 L) := by
  obtain ⟨L, -, -, -, hL⟩ := converges_beta_pos (α := α) (β := β) (γ := 0) (A := 1) (B := B)
    (C := 1) hα.le hβ le_rfl zero_le_one hB zero_le_one (hpos 0) (hpos 1) fun n => by
      rw [h n]; congr 1 <;> ring
  exact ⟨L, hL⟩

/-- **Conjecture 15.1** (Equation #26). Every positive solution of
`xₙ₊₁ = (β xₙ xₙ₋₁ + γ xₙ₋₁) / (1 + B xₙ xₙ₋₁ + xₙ₋₁)` has a finite limit. -/
theorem conjecture_15_1 (β γ B : ℝ) (hβ : 0 < β) (hγ : 0 < γ) (hB : 0 < B) (x : ℕ → ℝ)
    (hpos : ∀ n, 0 < x n)
    (h : ∀ n, x (n + 2) = (β * x (n + 1) * x n + γ * x n) / (1 + B * x (n + 1) * x n + x n)) :
    ∃ L, Tendsto x atTop (𝓝 L) := by
  obtain ⟨L, -, -, -, hL⟩ := converges_beta_pos (α := 0) (β := β) (γ := γ) (A := 1) (B := B)
    (C := 1) le_rfl hβ hγ.le zero_le_one hB zero_le_one (hpos 0) (hpos 1) fun n => by
      rw [h n]; congr 1 <;> ring
  exact ⟨L, hL⟩

/-- **Conjecture 16.1** (Equation #27). Every positive solution of
`xₙ₊₁ = (α + β xₙ xₙ₋₁ + xₙ₋₁) / (A + xₙ xₙ₋₁)` has a finite limit. -/
theorem conjecture_16_1 (α β A : ℝ) (hα : 0 < α) (hβ : 0 < β) (hA : 0 < A) (x : ℕ → ℝ)
    (hpos : ∀ n, 0 < x n)
    (h : ∀ n, x (n + 2) = (α + β * x (n + 1) * x n + x n) / (A + x (n + 1) * x n)) :
    ∃ L, Tendsto x atTop (𝓝 L) := by
  obtain ⟨L, -, -, -, hL⟩ := converges_beta_pos (α := α) (β := β) (γ := 1) (A := A) (B := 1)
    (C := 0) hα.le hβ zero_le_one hA.le one_pos le_rfl (hpos 0) (hpos 1) fun n => by
      rw [h n]; congr 1 <;> ring
  exact ⟨L, hL⟩

/-- **Conjecture 18.1** (Equation #29). Every positive solution of
`xₙ₊₁ = (α + β xₙ xₙ₋₁ + xₙ₋₁) / (B xₙ xₙ₋₁ + xₙ₋₁)` has a finite limit. -/
theorem conjecture_18_1 (α β B : ℝ) (hα : 0 < α) (hβ : 0 < β) (hB : 0 < B) (x : ℕ → ℝ)
    (hpos : ∀ n, 0 < x n)
    (h : ∀ n, x (n + 2) = (α + β * x (n + 1) * x n + x n) / (B * x (n + 1) * x n + x n)) :
    ∃ L, Tendsto x atTop (𝓝 L) := by
  obtain ⟨L, -, -, -, hL⟩ := converges_beta_pos (α := α) (β := β) (γ := 1) (A := 0) (B := B)
    (C := 1) hα.le hβ zero_le_one le_rfl hB zero_le_one (hpos 0) (hpos 1) fun n => by
      rw [h n]; congr 1 <;> ring
  exact ⟨L, hL⟩

/-- **Conjecture 19.1** (Equation #30). Every positive solution of
`xₙ₊₁ = (α + β xₙ xₙ₋₁ + xₙ₋₁) / (A + B xₙ xₙ₋₁ + xₙ₋₁)` has a finite limit. -/
theorem conjecture_19_1 (α β A B : ℝ) (hα : 0 < α) (hβ : 0 < β) (hA : 0 < A) (hB : 0 < B)
    (x : ℕ → ℝ) (hpos : ∀ n, 0 < x n)
    (h : ∀ n, x (n + 2) = (α + β * x (n + 1) * x n + x n) / (A + B * x (n + 1) * x n + x n)) :
    ∃ L, Tendsto x atTop (𝓝 L) := by
  obtain ⟨L, -, -, -, hL⟩ := converges_beta_pos (α := α) (β := β) (γ := 1) (A := A) (B := B)
    (C := 1) hα.le hβ zero_le_one hA.le hB zero_le_one (hpos 0) (hpos 1) fun n => by
      rw [h n]; congr 1 <;> ring
  exact ⟨L, hL⟩

end RationalRecurrence

#print axioms RationalRecurrence.tendsto_of_lyapunov
#print axioms RationalRecurrence.period_two
#print axioms RationalRecurrence.converges_beta_zero
#print axioms RationalRecurrence.conjecture_4_3
#print axioms RationalRecurrence.conjecture_7_1
#print axioms RationalRecurrence.conjecture_14_1
#print axioms RationalRecurrence.case_I
#print axioms RationalRecurrence.case_II
#print axioms RationalRecurrence.case_III
#print axioms RationalRecurrence.case_IV
#print axioms RationalRecurrence.converges_beta_pos
#print axioms RationalRecurrence.conjecture_2_3
#print axioms RationalRecurrence.conjecture_13_1
#print axioms RationalRecurrence.conjecture_15_1
#print axioms RationalRecurrence.conjecture_16_1
#print axioms RationalRecurrence.conjecture_18_1
#print axioms RationalRecurrence.conjecture_19_1
