import Mathlib

/-!
# The difference equation `xₙ₊₁ = 1 + α xₙ² / xₙ₋₁`

Source of the conjectures: J. Bektešević, M. Mehuljić, V. Hadžiabdić, S. Kalabušić,
*Global asymptotic behavior of some quadratic rational second-order difference equations*,
Int. J. Difference Equ. 12(2) (2017), 169-183, Section 5. Equation (5.1) there is
`xₙ₊₁ = (α xₙ² + xₙ₋₁) / xₙ₋₁`, `α > 0`, with positive initial values `x₋₁`, `x₀`.

**Indices.** The paper starts at `x₋₁, x₀`. Here a sequence is a function `x : ℕ → ℝ`, and
`x 0`, `x 1` are the paper's `x₋₁`, `x₀`. So the paper's `x_k` is `x (k + 1)`.

**What is proved** (`0 < α < 1`, positive initial values, `e = 1 / (1 - α)`):

* `tendsto_equilibrium`: every solution of `x (n+2) = 1 + α * x (n+1) ^ 2 / x n` converges to `e`.
* `stable_equilibrium`: `e` is stable. With the first theorem: globally asymptotically stable
  (`globally_asymptotically_stable`).
* `conjecture_5_6`: "Let 1/4 ≤ α < 1. Then every positive solution of (5.1) has a finite limit."
* `conjecture_5_7`: "The basin of attraction B(1/(1-α)) of a unique equilibrium point 1/(1-α) is
  equal to ⋃_{k ≥ 2} S_k." Here `0 < α < 1/4`, as in Theorems 5.4 and 5.5 of the paper, and the sets
  `S_k` are the ones defined on pages 180 and 181; see `S` and `S_two` below.
* `basin_eq_quadrant`: for `0 < α < 1` this basin is the whole open quadrant.

**The proof.** The function `V (x, y) = 1/x + (1-α) log x + α (x/y - log (x/y))` does not increase
along a solution. With `x' = 1 + α x²/y`, `t = x'/x`, `w = (x/y)/t` the change in one step is
`(1-α) (1 - t + log t) + α (1 - w + log w) ≤ 0`, and it is zero only if `x' = x = y`.
-/

open Filter Topology Set

namespace SquareOverPrevious

/-! ## Definitions used in the statements -/

/-- The solution of equation (5.1), `xₙ₊₁ = (α xₙ² + xₙ₋₁) / xₙ₋₁`, with initial values
`u` (the paper's `x₋₁`) and `v` (the paper's `x₀`). The paper's `x_k` is `sol α u v (k + 1)`. -/
noncomputable def sol (α u v : ℝ) : ℕ → ℝ
  | 0 => u
  | 1 => v
  | (n + 2) => (α * sol α u v (n + 1) ^ 2 + sol α u v n) / sol α u v n

/-- The bound `(1 + √(1 - 4α)) / (2α)` in the definition of the sets `S_k`. -/
noncomputable def bound (α : ℝ) : ℝ := (1 + √(1 - 4 * α)) / (2 * α)

/-- The set `S_k` of the paper (`k ≥ 2`): the positive initial pairs `(x₋₁, x₀)` with
`x₂, …, x_{k-1} ≥ bound α` and `x_k ≤ bound α`. -/
def S (α : ℝ) (k : ℕ) : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ 0 < p.2 ∧ (∀ j, 2 ≤ j → j < k → bound α ≤ sol α p.1 p.2 (j + 1)) ∧
    sol α p.1 p.2 (k + 1) ≤ bound α}

/-- The basin of attraction of `e`: the positive initial pairs whose solution tends to `e`. -/
def basin (α e : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ 0 < p.2 ∧ Tendsto (sol α p.1 p.2) atTop (𝓝 e)}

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

theorem one_sub_add_log_le {t : ℝ} (ht : 0 < t) : 1 - t + Real.log t ≤ 0 := by
  linarith [Real.log_le_sub_one_of_pos ht]

theorem one_sub_add_log_lt {t : ℝ} (ht : 0 < t) (h1 : t ≠ 1) : 1 - t + Real.log t < 0 := by
  linarith [Real.log_lt_sub_one_of_pos ht h1]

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

/-! ## The Lyapunov function -/

/-- The Lyapunov function; `x` is the current term, `y` the one before it. -/
noncomputable def V (α x y : ℝ) : ℝ :=
  1 / x + (1 - α) * Real.log x + α * (x / y - Real.log (x / y))

/-- The change of `V` in one step, in closed form. -/
theorem V_step {α x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (h : z = 1 + α * x ^ 2 / y) :
    V α z x - V α x y = (1 - α) * (1 - z / x + Real.log (z / x)) +
      α * (1 - (x / y) / (z / x) + Real.log ((x / y) / (z / x))) := by
  have h1 : 1 / x = z / x - α * (x / y) := by
    rw [h]; field_simp; ring
  have h2 : 1 / z = 1 - α * ((x / y) / (z / x)) := by
    have : z * y = y + α * x ^ 2 := by rw [h]; field_simp
    field_simp
    linear_combination -this
  rw [V, V, h1, h2, Real.log_div (div_pos hx hy).ne' (div_pos hz hx).ne', Real.log_div hz.ne' hx.ne']
  ring

theorem next_pos {α x y : ℝ} (hα : 0 < α) (hx : 0 < x) (hy : 0 < y) :
    0 < 1 + α * x ^ 2 / y := by positivity

theorem V_step_le {α x y : ℝ} (hα : 0 < α) (hα1 : α < 1) (hx : 0 < x) (hy : 0 < y) :
    V α (1 + α * x ^ 2 / y) x ≤ V α x y := by
  have hz := next_pos hα hx hy
  have h := V_step hx hy hz rfl
  have h1 := one_sub_add_log_le (div_pos hz hx)
  have h2 := one_sub_add_log_le (div_pos (div_pos hx hy) (div_pos hz hx))
  have h3 := mul_nonpos_of_nonneg_of_nonpos (sub_pos.2 hα1).le h1
  have h4 := mul_nonpos_of_nonneg_of_nonpos hα.le h2
  linarith

theorem V_step_lt {α x y : ℝ} (hα : 0 < α) (hα1 : α < 1) (hx : 0 < x) (hy : 0 < y)
    (hne : 1 + α * x ^ 2 / y ≠ y) : V α (1 + α * x ^ 2 / y) x < V α x y := by
  have hz := next_pos hα hx hy
  have h := V_step hx hy hz rfl
  generalize 1 + α * x ^ 2 / y = z at *
  have ht := div_pos hz hx
  have hw := div_pos (div_pos hx hy) ht
  have h1 := one_sub_add_log_le ht
  have h2 := one_sub_add_log_le hw
  have h3 := mul_nonpos_of_nonneg_of_nonpos (sub_pos.2 hα1).le h1
  have h4 := mul_nonpos_of_nonneg_of_nonpos hα.le h2
  by_cases ht1 : z / x = 1
  · have hw1 : x / y / (z / x) ≠ 1 := by
      intro hw1
      rw [ht1, div_one, div_eq_one_iff_eq hy.ne'] at hw1
      rw [div_eq_one_iff_eq hx.ne'] at ht1
      exact hne (ht1.trans hw1)
    have := mul_neg_of_pos_of_neg hα (one_sub_add_log_lt hw hw1)
    linarith
  · have := mul_neg_of_pos_of_neg (sub_pos.2 hα1) (one_sub_add_log_lt ht ht1)
    linarith

/-- `V` is proper: a bound on `V` confines the arguments to a compact interval in `(0, ∞)`. -/
theorem V_proper {α : ℝ} (hα : 0 < α) (hα1 : α < 1) (c : ℝ) :
    ∃ a b, 0 < a ∧ ∀ x y, 0 < x → 0 < y → V α x y ≤ c → x ∈ Icc a b ∧ y ∈ Icc a b := by
  have hα' : 0 < 1 - α := sub_pos.2 hα1
  obtain ⟨c₁, h₁⟩ := log_absorb hα'.le (half_pos one_pos)
  obtain ⟨c₂, h₂⟩ := log_absorb zero_le_one (half_pos one_pos)
  -- bounds for `x` and for `x / y`
  let C := |c| + |c₁| + 1
  have hC : 0 < C := by positivity
  let R := 2 * (C / α + |c₂| + 1)
  have hR : 0 < R := by positivity
  let a₁ := 1 / (2 * C)
  let b₁ := Real.exp (C / (1 - α))
  let q := Real.exp (-(C / α))
  have ha₁ : 0 < a₁ := by positivity
  have hq : 0 < q := Real.exp_pos _
  have key : ∀ x y, 0 < x → 0 < y → V α x y ≤ c →
      a₁ ≤ x ∧ x ≤ b₁ ∧ q ≤ x / y ∧ x / y ≤ R := by
    intro x y hx hy h
    have hr : 0 < x / y := div_pos hx hy
    rw [V] at h
    generalize x / y = r at *
    have e1 := h₁ (1 / x) (by positivity)
    rw [one_div, Real.log_inv, ← one_div] at e1
    have e2 : 0 ≤ α * (r - 1 - Real.log r) :=
      mul_nonneg hα.le (by linarith [one_sub_add_log_le hr])
    have e3 := h₂ r hr
    have a0 := le_abs_self c
    have a1 := le_abs_self c₁
    have a2 := le_abs_self c₂
    have a3 := abs_nonneg c₁
    have hx1 : 0 < 1 / x := by positivity
    have hCd : C = |c| + |c₁| + 1 := rfl
    have hr2 : r - Real.log r ≤ C / α := by
      rw [le_div_iff₀ hα]; nlinarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · have : 1 / x ≤ 2 * C := by nlinarith
      rw [div_le_iff₀ hx] at this
      rw [div_le_iff₀ (by positivity)]
      linarith
    · rw [← Real.log_le_iff_le_exp hx, le_div_iff₀ hα']
      nlinarith
    · rw [← Real.le_log_iff_exp_le hr]
      linarith
    · change r ≤ 2 * (C / α + |c₂| + 1)
      linarith
  refine ⟨min a₁ (a₁ / R), max b₁ (b₁ / q), lt_min ha₁ (div_pos ha₁ hR), fun x y hx hy h => ?_⟩
  obtain ⟨k1, k2, k3, k4⟩ := key x y hx hy h
  refine ⟨⟨(min_le_left _ _).trans k1, k2.trans (le_max_left _ _)⟩,
    ⟨(min_le_right _ _).trans ?_, le_trans ?_ (le_max_right _ _)⟩⟩
  · rw [div_le_iff₀ hy] at k4
    rw [div_le_iff₀ hR]
    linarith
  · rw [le_div_iff₀ hy] at k3
    rw [le_div_iff₀ hq]
    linarith

theorem continuousOn_V {α : ℝ} {K : Set (ℝ × ℝ)} (hK : ∀ p ∈ K, 0 < p.1 ∧ 0 < p.2) :
    ContinuousOn (fun p : ℝ × ℝ => V α p.1 p.2) K := by
  have h1 : ∀ p ∈ K, p.1 ≠ 0 := fun p hp => (hK p hp).1.ne'
  have h2 : ∀ p ∈ K, p.2 ≠ 0 := fun p hp => (hK p hp).2.ne'
  have h3 : ∀ p ∈ K, p.1 / p.2 ≠ 0 := fun p hp => div_ne_zero (h1 p hp) (h2 p hp)
  unfold V
  have hd : ContinuousOn (fun p : ℝ × ℝ => p.1 / p.2) K :=
    continuousOn_fst.div continuousOn_snd h2
  exact ((continuousOn_const.div continuousOn_fst h1).add
    (continuousOn_const.mul (continuousOn_fst.log h1))).add
    (continuousOn_const.mul (hd.sub (hd.log h3)))

/-! ## Facts about solutions -/

section Solutions
variable {α : ℝ} {x : ℕ → ℝ}

theorem pos (hα : 0 < α) (h0 : 0 < x 0) (h1 : 0 < x 1)
    (h : ∀ n, x (n + 2) = 1 + α * x (n + 1) ^ 2 / x n) (n : ℕ) : 0 < x n := by
  have : 0 < x n ∧ 0 < x (n + 1) := by
    induction n with
    | zero => exact ⟨h0, h1⟩
    | succ n ih => exact ⟨ih.2, by rw [h n]; exact next_pos hα ih.2 ih.1⟩
  exact this.1

theorem V_antitone (hα : 0 < α) (hα1 : α < 1) (h0 : 0 < x 0) (h1 : 0 < x 1)
    (h : ∀ n, x (n + 2) = 1 + α * x (n + 1) ^ 2 / x n) :
    Antitone fun n => V α (x (n + 1)) (x n) := by
  refine antitone_nat_of_succ_le fun n => ?_
  have := V_step_le hα hα1 (pos hα h0 h1 h (n + 1)) (pos hα h0 h1 h n)
  rwa [← h n] at this

end Solutions

/-! ## Convergence -/

/-- **Theorem.** Let `0 < α < 1`. Every sequence with `x 0, x 1 > 0` and
`x (n+2) = 1 + α x (n+1)² / x n` converges to `1 / (1 - α)`. -/
theorem tendsto_equilibrium (α : ℝ) (hα : 0 < α) (hα1 : α < 1) (x : ℕ → ℝ)
    (h0 : 0 < x 0) (h1 : 0 < x 1) (h : ∀ n, x (n + 2) = 1 + α * x (n + 1) ^ 2 / x n) :
    Tendsto x atTop (𝓝 (1 / (1 - α))) := by
  have hpos := pos hα h0 h1 h
  obtain ⟨a, b, ha, hab⟩ := V_proper hα hα1 (V α (x 1) (x 0))
  have hmem : ∀ n, x n ∈ Icc a b := fun n =>
    (hab _ _ (hpos (n + 1)) (hpos n) (V_antitone hα hα1 h0 h1 h (Nat.zero_le n))).2
  have hK : ∀ u ∈ Icc a b, 0 < u := fun u hu => ha.trans_le hu.1
  have hfix : ∀ e : ℝ, 0 < e → 1 + α * e ^ 2 / e = e → e = 1 / (1 - α) := by
    intro e he hee
    rw [eq_div_iff (sub_pos.2 hα1).ne']
    have : α * e ^ 2 / e = α * e := by field_simp
    linarith
  obtain ⟨L, hL, hLf, hlim⟩ := tendsto_of_lyapunov (K := Icc a b) isCompact_Icc
    (f := fun u v => 1 + α * u ^ 2 / v) (V := V α) (x := x)
    (Eventually.of_forall hmem) (Eventually.of_forall h)
    (continuousOn_const.add (ContinuousOn.div (by fun_prop) (by fun_prop)
      fun p hp => (hK _ hp.2).ne'))
    (continuousOn_V fun p hp => ⟨hK _ hp.1, hK _ hp.2⟩)
    (fun u hu v hv _ => V_step_le hα hα1 (hK u hu) (hK v hv))
    (fun u hu v hv _ hne => V_step_lt hα hα1 (hK u hu) (hK v hv) hne)
    (by
      intro p hp q hq e1 e2
      have hp0 := hK p hp
      have hq0 := hK q hq
      have hp1 : 1 < p := by
        have : 0 < α * q ^ 2 / p := by positivity
        linarith
      have e1' : p + α * q ^ 2 = p ^ 2 := by
        field_simp at e1; linarith
      have e2' : q + α * p ^ 2 = q ^ 2 := by
        field_simp at e2; linarith
      have : (p - q) * ((1 + α) * (p + q) - 1) = 0 := by linear_combination e2' - e1'
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · nlinarith [mul_pos hα (add_pos hp0 hq0)])
    ((finite_singleton (1 / (1 - α))).subset fun e he => hfix e (hK e he.1) he.2)
  rwa [hfix L (hK L hL) hLf] at hlim

/-! ## Stability -/

/-- `V` has a strict global minimum on the open quadrant at `(e, e)`, `e = 1 / (1 - α)`. -/
theorem V_min {α x y : ℝ} (hα : 0 < α) (hα1 : α < 1) (hx : 0 < x) (hy : 0 < y)
    (hne : (x, y) ≠ (1 / (1 - α), 1 / (1 - α))) :
    V α (1 / (1 - α)) (1 / (1 - α)) < V α x y := by
  have hα' : 0 < 1 - α := sub_pos.2 hα1
  have he : 0 < 1 / (1 - α) := by positivity
  have hs : 0 < 1 / (1 - α) / x := div_pos he hx
  have hr : 0 < x / y := div_pos hx hy
  have key : V α x y - V α (1 / (1 - α)) (1 / (1 - α)) =
      -((1 - α) * (1 - 1 / (1 - α) / x + Real.log (1 / (1 - α) / x))) +
      -(α * (1 - x / y + Real.log (x / y))) := by
    have e1 : 1 / x = (1 - α) * (1 / (1 - α) / x) := by field_simp
    have e2 : 1 / (1 / (1 - α)) = 1 - α := by field_simp
    rw [V, V, e2, div_self he.ne', Real.log_one, e1, Real.log_div he.ne' hx.ne']
    ring
  have h3 := mul_nonpos_of_nonneg_of_nonpos hα'.le (one_sub_add_log_le hs)
  have h4 := mul_nonpos_of_nonneg_of_nonpos hα.le (one_sub_add_log_le hr)
  by_cases h1 : 1 / (1 - α) / x = 1
  · have h2 : x / y ≠ 1 := by
      intro h2
      rw [div_eq_one_iff_eq hx.ne'] at h1
      rw [div_eq_one_iff_eq hy.ne'] at h2
      exact hne (by rw [← h2, h1])
    have := mul_neg_of_pos_of_neg hα (one_sub_add_log_lt hr h2)
    linarith
  · have := mul_neg_of_pos_of_neg hα' (one_sub_add_log_lt hs h1)
    linarith

/-- **Theorem.** Let `0 < α < 1`. The equilibrium `e = 1 / (1 - α)` is stable: for every `ε > 0`
there is `δ > 0` such that a positive solution with both initial values within `δ` of `e` stays
within `ε` of `e` for ever. -/
theorem stable_equilibrium (α : ℝ) (hα : 0 < α) (hα1 : α < 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ x : ℕ → ℝ, 0 < x 0 → 0 < x 1 →
      (∀ n, x (n + 2) = 1 + α * x (n + 1) ^ 2 / x n) →
      |x 0 - 1 / (1 - α)| < δ → |x 1 - 1 / (1 - α)| < δ → ∀ n, |x n - 1 / (1 - α)| < ε := by
  have he : 0 < 1 / (1 - α) := div_pos one_pos (sub_pos.2 hα1)
  have hmin := fun x y hx hy => V_min (x := x) (y := y) hα hα1 hx hy
  generalize 1 / (1 - α) = e at *
  obtain ⟨a, b, ha, hab⟩ := V_proper hα hα1 (V α e e + 1)
  -- outside the `ε`-ball `V` is at least some `m > V (e, e)`
  let K : Set (ℝ × ℝ) := (Icc a b ×ˢ Icc a b) ∩ {p | ε ≤ dist p (e, e)}
  have hKc : IsCompact K := (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_le continuous_const (by fun_prop))
  have hKp : ∀ p ∈ K, 0 < p.1 ∧ 0 < p.2 := fun p hp =>
    ⟨ha.trans_le hp.1.1.1, ha.trans_le hp.1.2.1⟩
  obtain ⟨m, hm, hm1, hmK⟩ : ∃ m, V α e e < m ∧ m ≤ V α e e + 1 ∧ ∀ p ∈ K, m ≤ V α p.1 p.2 := by
    rcases K.eq_empty_or_nonempty with hK | hK
    · exact ⟨V α e e + 1, by linarith, le_rfl, by simp [hK]⟩
    · obtain ⟨p, hp, hpm⟩ := hKc.exists_isMinOn hK (continuousOn_V (α := α) hKp)
      refine ⟨min (V α p.1 p.2) (V α e e + 1), lt_min ?_ (by linarith), min_le_right _ _,
        fun q hq => (min_le_left _ _).trans (hpm hq)⟩
      refine hmin _ _ (hKp p hp).1 (hKp p hp).2 fun h => ?_
      have h2 : ε ≤ dist p (e, e) := hp.2
      rw [show p = (e, e) from h, dist_self] at h2
      linarith
  -- near `(e, e)` the value of `V` is below `m`
  have hc : ContinuousAt (fun p : ℝ × ℝ => V α p.1 p.2) (e, e) := by
    refine (continuousOn_V (α := α) (K := Ioi 0 ×ˢ Ioi 0) fun p hp => hp).continuousAt ?_
    exact (isOpen_Ioi.prod isOpen_Ioi).mem_nhds ⟨he, he⟩
  obtain ⟨δ, hδ, hδV⟩ := Metric.eventually_nhds_iff.1 (hc.eventually_lt_const hm)
  refine ⟨δ, hδ, fun x h0 h1 h hx0 hx1 n => ?_⟩
  have hstart : V α (x 1) (x 0) < m := by
    refine hδV (y := (x 1, x 0)) ?_
    rw [Prod.dist_eq]
    exact max_lt hx1 hx0
  have hn : V α (x (n + 1)) (x n) < m :=
    (V_antitone hα hα1 h0 h1 h (Nat.zero_le n)).trans_lt hstart
  have hbox := hab _ _ (pos hα h0 h1 h (n + 1)) (pos hα h0 h1 h n) (hn.le.trans hm1)
  by_contra hcon
  rw [not_lt] at hcon
  refine absurd (hmK (x (n + 1), x n) ⟨hbox, ?_⟩) (not_le.2 hn)
  change ε ≤ dist (x (n + 1), x n) (e, e)
  rw [Prod.dist_eq]
  exact le_max_of_le_right hcon

/-- **Theorem.** For `0 < α < 1` the equilibrium `1 / (1 - α)` is globally asymptotically stable on
the open quadrant: it is stable, and it attracts every positive solution. -/
theorem globally_asymptotically_stable (α : ℝ) (hα : 0 < α) (hα1 : α < 1) :
    (∀ ε > 0, ∃ δ > 0, ∀ x : ℕ → ℝ, 0 < x 0 → 0 < x 1 →
      (∀ n, x (n + 2) = 1 + α * x (n + 1) ^ 2 / x n) →
      |x 0 - 1 / (1 - α)| < δ → |x 1 - 1 / (1 - α)| < δ → ∀ n, |x n - 1 / (1 - α)| < ε) ∧
    (∀ x : ℕ → ℝ, 0 < x 0 → 0 < x 1 → (∀ n, x (n + 2) = 1 + α * x (n + 1) ^ 2 / x n) →
      Tendsto x atTop (𝓝 (1 / (1 - α)))) :=
  ⟨stable_equilibrium α hα hα1, tendsto_equilibrium α hα hα1⟩

/-! ## The two conjectures -/

/-- For positive terms the form of the equation in the paper is the form used above. -/
theorem form_eq {α : ℝ} (hα : 0 < α) {x : ℕ → ℝ} (h0 : 0 < x 0) (h1 : 0 < x 1)
    (h : ∀ n, x (n + 2) = (α * x (n + 1) ^ 2 + x n) / x n) (n : ℕ) :
    x (n + 2) = 1 + α * x (n + 1) ^ 2 / x n := by
  have : 0 < x n ∧ 0 < x (n + 1) := by
    induction n with
    | zero => exact ⟨h0, h1⟩
    | succ n ih =>
      obtain ⟨i1, i2⟩ := ih
      exact ⟨i2, by rw [h n]; positivity⟩
  rw [h n, add_div, div_self this.1.ne', add_comm]

/-- **Conjecture 5.6.** "Let 1/4 ≤ α < 1. Then every positive solution of (5.1) has a finite
limit." Equation (5.1) is `xₙ₊₁ = (α xₙ² + xₙ₋₁) / xₙ₋₁`. -/
theorem conjecture_5_6 (α : ℝ) (hα : 1 / 4 ≤ α) (hα1 : α < 1) (x : ℕ → ℝ)
    (h0 : 0 < x 0) (h1 : 0 < x 1) (h : ∀ n, x (n + 2) = (α * x (n + 1) ^ 2 + x n) / x n) :
    ∃ L, Tendsto x atTop (𝓝 L) := by
  have hα0 : 0 < α := by linarith
  exact ⟨_, tendsto_equilibrium α hα0 hα1 x h0 h1 (form_eq hα0 h0 h1 h)⟩

/-- The solution `sol α u v` tends to `1 / (1 - α)`. -/
theorem sol_tendsto {α u v : ℝ} (hα : 0 < α) (hα1 : α < 1) (hu : 0 < u) (hv : 0 < v) :
    Tendsto (sol α u v) atTop (𝓝 (1 / (1 - α))) := by
  have h0 : 0 < sol α u v 0 := by simpa [sol] using hu
  have h1 : 0 < sol α u v 1 := by simpa [sol] using hv
  exact tendsto_equilibrium α hα hα1 _ h0 h1 (form_eq hα h0 h1 fun n => by rw [sol])

/-- For `0 < α < 1` the basin of attraction of `1 / (1 - α)` is the whole open quadrant. -/
theorem basin_eq_quadrant (α : ℝ) (hα : 0 < α) (hα1 : α < 1) :
    basin α (1 / (1 - α)) = {p | 0 < p.1 ∧ 0 < p.2} := by
  ext p
  exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, sol_tendsto hα hα1 h.1 h.2⟩⟩

/-- The set `S₂` is the set displayed in Theorem 5.4 of the paper:
`(α / y) (α y² / x + 1)² + 1 ≤ (1 + √(1 - 4α)) / (2α)`, where `x = x₋₁` and `y = x₀`. -/
theorem S_two (α : ℝ) :
    S α 2 = {p | 0 < p.1 ∧ 0 < p.2 ∧
      α / p.2 * (α * p.2 ^ 2 / p.1 + 1) ^ 2 + 1 ≤ (1 + √(1 - 4 * α)) / (2 * α)} := by
  ext ⟨u, v⟩
  simp only [S, mem_ofPred_eq, bound]
  refine and_congr_right fun hu => and_congr_right fun hv => ?_
  have h3 : sol α u v (2 + 1) = α / v * (α * v ^ 2 / u + 1) ^ 2 + 1 := by
    simp only [sol]
    field_simp
  rw [h3]
  exact ⟨fun h => h.2, fun h => ⟨fun j h1 h2 => by omega, h⟩⟩

/-- For `0 < α ≤ 1/4` the equilibrium lies strictly below `bound α`. -/
theorem equilibrium_lt_bound {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1 / 4) :
    1 / (1 - α) < bound α := by
  have h := Real.sqrt_nonneg (1 - 4 * α)
  rw [bound, div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_nonneg h (by linarith : (0 : ℝ) ≤ 1 - α)]

/-- Conjecture 5.7 with the end point `α = 1/4` included. -/
theorem basin_eq_iUnion (α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1 / 4) :
    basin α (1 / (1 - α)) = ⋃ k ≥ 2, S α k := by
  classical
  have hα2 : α < 1 := by linarith
  rw [basin_eq_quadrant α hα hα2]
  ext p
  simp only [mem_iUnion, exists_prop, mem_ofPred_eq]
  refine ⟨fun ⟨hu, hv⟩ => ?_, fun ⟨k, _, hk⟩ => ⟨hk.1, hk.2.1⟩⟩
  have hlim := sol_tendsto hα hα2 hu hv
  have hex : ∃ k, 2 ≤ k ∧ sol α p.1 p.2 (k + 1) ≤ bound α := by
    have h1 := ((tendsto_add_atTop_nat 1).eventually
      (hlim.eventually_lt_const (equilibrium_lt_bound hα hα1))).and (eventually_ge_atTop 2)
    obtain ⟨k, hk, hk2⟩ := h1.exists
    exact ⟨k, hk2, hk.le⟩
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, hu, hv, fun j hj2 hj => ?_, (Nat.find_spec hex).2⟩
  have := Nat.find_min hex hj
  push Not at this
  exact (this hj2).le

/-- **Conjecture 5.7.** "The basin of attraction B(1/(1-α)) of a unique equilibrium point 1/(1-α) is
equal to ⋃_{k ≥ 2} S_k", for `0 < α < 1/4`. -/
theorem conjecture_5_7 (α : ℝ) (hα : 0 < α) (hα1 : α < 1 / 4) :
    basin α (1 / (1 - α)) = ⋃ k ≥ 2, S α k :=
  basin_eq_iUnion α hα hα1.le

/-- The paper also says `S₂ ⊂ S₃ ⊂ …`. With the sets as printed this fails (`S₂` asks `x₂ ≤ bound α`
and `S₃` asks `x₂ ≥ bound α`); it holds for the sets of initial pairs with `x_k ≤ bound α` alone.
Conjecture 5.7 is true with these sets too. -/
theorem conjecture_5_7_nested_reading (α : ℝ) (hα : 0 < α) (hα1 : α < 1 / 4) :
    basin α (1 / (1 - α)) =
      ⋃ k ≥ 2, {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ sol α p.1 p.2 (k + 1) ≤ bound α} := by
  refine Subset.antisymm ?_ ?_
  · rw [conjecture_5_7 α hα hα1]
    exact iUnion₂_mono fun k _ p hp => ⟨hp.1, hp.2.1, hp.2.2.2⟩
  · rw [basin_eq_quadrant α hα (by linarith)]
    exact iUnion₂_subset fun k _ p hp => ⟨hp.1, hp.2.1⟩

end SquareOverPrevious

#print axioms SquareOverPrevious.tendsto_equilibrium
#print axioms SquareOverPrevious.stable_equilibrium
#print axioms SquareOverPrevious.globally_asymptotically_stable
#print axioms SquareOverPrevious.conjecture_5_6
#print axioms SquareOverPrevious.S_two
#print axioms SquareOverPrevious.basin_eq_quadrant
#print axioms SquareOverPrevious.basin_eq_iUnion
#print axioms SquareOverPrevious.conjecture_5_7
#print axioms SquareOverPrevious.conjecture_5_7_nested_reading
