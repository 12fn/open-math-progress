import Mathlib

/-!
# Conjecture 1 of Obradović and Tuneski: second Hankel determinants in the class `𝒰`

Source: M. Obradović, N. Tuneski, *Two types of the second Hankel determinant for the class U and
the general class S*, Acta Comment. Univ. Tartu. Math. 27 (2023), no. 1; arXiv:2212.06771.

> **Conjecture 1.** Let `f ∈ 𝒰` and `a₂ = 0`. Then
> `|H₂(n)(f)| = |aₙ aₙ₊₂ - aₙ₊₁²| ≤ 1` for any integer `n ≥ 3`.
> The estimate is sharp due to the function `f(z) = z/(1 - z²)`.

Here `f(z) = z + a₂ z² + ...` is analytic in the open unit disk `𝔻`, and `𝒰` is the class of such
functions with `|(z/f(z))² f'(z) - 1| < 1` in `𝔻`.

## Definitions (below, before any proof)
* `taylorCoeff f n`      : `aₙ`, the `n`-th Taylor coefficient at `0`.
* `hankelDet f q n`      : `det (a_{n+i+j})`, `0 ≤ i, j < q`; `secondHankelDet f n = hankelDet f 2 n`.
* `IsClassU f`           : `f ∈ 𝒰`.
* `ObradovicTuneskiHankelConjecture` : the inequality of the conjecture, as a proposition.
* `extremal c`           : `z ↦ z / (1 - c z²)`.

## Main statements (proofs at the end of the file)
* `isClassU_iff_weak`    : the non-vanishing clause of `IsClassU` is automatic.
* `IsClassU.tendsto_quotient` : the quantity in the definition has limit `1` at `0`.
* `obradovicTuneskiHankelConjecture` : the conjecture holds.
* `norm_hankel_le_one`   : the same with explicit coefficients, for every `n ≥ 1`.
* `extremal_one_sharp`   : `z / (1 - z²)` is in `𝒰`, has `a₂ = 0`, and gives modulus `1`, all `n ≥ 1`.
* `norm_hankel_le_of_re` : `|aₙ aₙ₊₂ - aₙ₊₁²| ≤ 1 - |a₂|²` whenever `Re (f(z)/z) > 1/2`.
* `norm_hankel_eq_one_iff` : for `f ∈ 𝒰`, `a₂ = 0` and any single `n ≥ 1`, equality holds iff
  `f(z) = z / (1 - c z²)` on `𝔻` for some `|c| = 1`.

## Route of the proof
`f ∈ 𝒰`, `a₂ = 0` gives `f(z)/z = 1/(1 - z k(z))` with `k(0) = 0`, `|k'| ≤ 1` (Schwarz lemma), hence
`Re (f(z)/z) > 1/2`. Then `aₖ₊₁ = ∫ xᵏ dμ` for a probability measure `μ` on the unit circle
(`exists_measure`; proved here from Cauchy's formula and compactness of the space of probability
measures), and
`aₙ₊₁ aₙ₊₃ - aₙ₊₂² = ½ ∬ (xy)ⁿ (x - y)² dμ dμ`, of modulus at most `½ ∬ |x - y|² = 1 - |a₂|²`.
-/

open Metric Set MeasureTheory Complex Filter Topology
open scoped Real ComplexConjugate

namespace HankelClassU

/-! ## Definitions -/

/-- The `n`-th Taylor coefficient of `f` at `0`: `aₙ = f⁽ⁿ⁾(0) / n!`. -/
noncomputable def taylorCoeff (f : ℂ → ℂ) (n : ℕ) : ℂ := iteratedDeriv n f 0 / (n.factorial : ℂ)

/-- The Hankel determinant `H_q(n)(f) = det (a_{n+i+j})_{0 ≤ i, j < q}`. -/
noncomputable def hankelDet (f : ℂ → ℂ) (q n : ℕ) : ℂ :=
  (Matrix.of fun i j : Fin q => taylorCoeff f (n + i + j)).det

/-- The second Hankel determinant `H₂(n)(f) = aₙ aₙ₊₂ - aₙ₊₁²` (see `secondHankelDet_eq`). -/
noncomputable def secondHankelDet (f : ℂ → ℂ) (n : ℕ) : ℂ := hankelDet f 2 n

/-- The class `𝒰`: `f` is analytic in the open unit disk, `f(0) = 0`, `f'(0) = 1`, and
`|(z/f(z))² f'(z) - 1| < 1` in the disk.

Reading of the quotient `z/f(z)`:
* At `z = 0` it is `0/0`. The function `(z/f(z))² f'(z)` has the limit `1` there
  (`IsClassU.tendsto_quotient`), so with this value the inequality at `0` reads `0 < 1`. Lean's
  convention `0/0 = 0` would give the wrong value, so the inequality is asked for `z ≠ 0` only.
* At a zero `z ≠ 0` of `f` the quotient has a pole and the condition cannot hold; the clause
  `ne_zero` says that there are no such zeros. It is not an extra assumption: `isClassU_iff_weak`
  shows that it follows if the inequality is asked only at the points where `f(z) ≠ 0`.

The values of `f` outside the disk play no role. -/
structure IsClassU (f : ℂ → ℂ) : Prop where
  differentiableOn : DifferentiableOn ℂ f (ball 0 1)
  map_zero : f 0 = 0
  deriv_zero : deriv f 0 = 1
  ne_zero : ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → f z ≠ 0
  norm_lt_one : ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → ‖(z / f z) ^ 2 * deriv f z - 1‖ < 1

/-- Conjecture 1 of Obradović and Tuneski (the inequality; for sharpness see
`extremal_one_sharp`). Proved below in `obradovicTuneskiHankelConjecture`. -/
def ObradovicTuneskiHankelConjecture : Prop :=
  ∀ f : ℂ → ℂ, IsClassU f → taylorCoeff f 2 = 0 → ∀ n : ℕ, 3 ≤ n → ‖secondHankelDet f n‖ ≤ 1

/-- The functions `z ↦ z / (1 - c z²)`; `extremal 1` is the function named in the conjecture. -/
noncomputable def extremal (c : ℂ) (z : ℂ) : ℂ := z / (1 - c * z ^ 2)

/-! ## Moments of a probability measure on the unit circle -/

/-- The unit circle, as a subtype of `ℂ`. -/
abbrev UCirc : Type := sphere (0 : ℂ) 1

@[simp] lemma norm_ucirc (x : UCirc) : ‖(x : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.1 x.2
section Moments

/-- The moment `∫ xᵏ dμ(x)`. -/
noncomputable def moment (μ : Measure UCirc) (k : ℕ) : ℂ := ∫ x : UCirc, (x : ℂ) ^ k ∂μ

lemma integrable_of_cont {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [SecondCountableTopology X]
    (ν : Measure X) [IsFiniteMeasure ν] {E : Type*} [NormedAddCommGroup E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {F : X → E} (hF : Continuous F) : Integrable F ν := by
  obtain ⟨C, hC⟩ := (isCompact_range hF).isBounded.exists_norm_le
  exact Integrable.of_bound hF.aestronglyMeasurable C (ae_of_all _ fun x => hC _ ⟨x, rfl⟩)

/-- The kernel `½ (xy)ⁿ (x - y)²`. -/
noncomputable def kern (n : ℕ) (p : UCirc × UCirc) : ℂ :=
  (1 / 2 : ℂ) * (((p.1 : ℂ) * p.2) ^ n * ((p.1 : ℂ) - p.2) ^ 2)

lemma kern_cont (n : ℕ) : Continuous (kern n) := by unfold kern; fun_prop

variable (μ : Measure UCirc) [IsProbabilityMeasure μ]

lemma moment_hankel (n : ℕ) :
    moment μ n * moment μ (n + 2) - moment μ (n + 1) ^ 2 = ∫ p, kern n p ∂(μ.prod μ) := by
  have key : ∀ i j : ℕ, moment μ i * moment μ j
      = ∫ p : UCirc × UCirc, (p.1 : ℂ) ^ i * (p.2 : ℂ) ^ j ∂(μ.prod μ) := by
    intro i j
    exact (integral_prod_mul (μ := μ) (ν := μ) (fun x : UCirc => (x : ℂ) ^ i)
      (fun x : UCirc => (x : ℂ) ^ j)).symm
  have hi : ∀ i j : ℕ, Integrable (fun p : UCirc × UCirc => (p.1 : ℂ) ^ i * (p.2 : ℂ) ^ j)
      (μ.prod μ) := fun i j => integrable_of_cont _ (by fun_prop)
  have e : ∀ p : UCirc × UCirc, kern n p =
      (1 / 2 : ℂ) * ((p.1 : ℂ) ^ n * (p.2 : ℂ) ^ (n + 2))
      + (1 / 2 : ℂ) * ((p.1 : ℂ) ^ (n + 2) * (p.2 : ℂ) ^ n)
      - (p.1 : ℂ) ^ (n + 1) * (p.2 : ℂ) ^ (n + 1) := by
    intro p; unfold kern; ring
  simp_rw [e]
  have h12 : Integrable (fun p : UCirc × UCirc =>
      (1 / 2 : ℂ) * ((p.1 : ℂ) ^ n * (p.2 : ℂ) ^ (n + 2))
      + (1 / 2 : ℂ) * ((p.1 : ℂ) ^ (n + 2) * (p.2 : ℂ) ^ n)) (μ.prod μ) :=
    ((hi _ _).const_mul _).add ((hi _ _).const_mul _)
  rw [integral_sub h12 (hi _ _),
    integral_add ((hi _ _).const_mul _) ((hi _ _).const_mul _), integral_const_mul,
    integral_const_mul, ← key, ← key, ← key]
  ring

lemma norm_kern (n : ℕ) (p : UCirc × UCirc) :
    ‖kern n p‖ = 1 - ((p.1 : ℂ) * conj (p.2 : ℂ)).re := by
  have h1 : ‖kern n p‖ = 1 / 2 * ‖(p.1 : ℂ) - p.2‖ ^ 2 := by simp [kern]
  rw [h1, ← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq, norm_ucirc, norm_ucirc]
  ring

lemma integral_norm_kern (n : ℕ) :
    ∫ p, ‖kern n p‖ ∂(μ.prod μ) = 1 - ‖moment μ 1‖ ^ 2 := by
  simp_rw [norm_kern]
  have hi : Integrable (fun p : UCirc × UCirc => (p.1 : ℂ) * conj (p.2 : ℂ)) (μ.prod μ) :=
    integrable_of_cont _ (by fun_prop)
  have hire : Integrable (fun p : UCirc × UCirc => ((p.1 : ℂ) * conj (p.2 : ℂ)).re) (μ.prod μ) :=
    hi.re
  rw [integral_sub (integrable_const _) hire]
  have h1 : ∫ p : UCirc × UCirc, ((p.1 : ℂ) * conj (p.2 : ℂ)).re ∂(μ.prod μ)
      = (∫ p : UCirc × UCirc, ((p.1 : ℂ) * conj (p.2 : ℂ)) ∂(μ.prod μ)).re := integral_re hi
  have h2 : ∫ p : UCirc × UCirc, ((p.1 : ℂ) * conj (p.2 : ℂ)) ∂(μ.prod μ)
      = moment μ 1 * conj (moment μ 1) := by
    rw [integral_prod_mul (μ := μ) (ν := μ) (fun x : UCirc => (x : ℂ))
      (fun x : UCirc => conj (x : ℂ)), integral_conj]
    simp [moment]
  rw [h1, h2, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  simp

/-- The bound for moments. -/
lemma norm_moment_hankel_le (n : ℕ) :
    ‖moment μ n * moment μ (n + 2) - moment μ (n + 1) ^ 2‖ ≤ 1 - ‖moment μ 1‖ ^ 2 := by
  rw [moment_hankel, ← integral_norm_kern μ n]
  exact norm_integral_le_integral_norm _

/-- If `∫ x dμ = 0` and the moment determinant has modulus `1`, then `μ` has an atom:
equality forces `(xy)ⁿ⁺¹` to be constant for almost all `x ≠ y`. -/
lemma exists_atom_of_eq (h1 : moment μ 1 = 0) (n : ℕ)
    (h : ‖moment μ n * moment μ (n + 2) - moment μ (n + 1) ^ 2‖ = 1) :
    ∃ x : UCirc, μ {x} ≠ 0 := by
  by_contra hna
  push Not at hna
  have : NullSingletonClass μ := ⟨hna⟩
  set l := ∫ p, kern n p ∂(μ.prod μ) with hl
  rw [moment_hankel, ← hl] at h
  have hN := integral_norm_kern μ n
  rw [h1] at hN
  have hki : Integrable (kern n) (μ.prod μ) := integrable_of_cont _ (kern_cont n)
  have hkr : Integrable (fun p => (conj l * kern n p).re) (μ.prod μ) := (hki.const_mul _).re
  have hI : ∫ p, (‖kern n p‖ - (conj l * kern n p).re) ∂(μ.prod μ) = 0 := by
    rw [integral_sub hki.norm hkr, hN]
    have : ∫ p, (conj l * kern n p).re ∂(μ.prod μ) = (∫ p, conj l * kern n p ∂(μ.prod μ)).re :=
      integral_re (hki.const_mul _)
    rw [this, integral_const_mul, ← hl, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, h]
    simp
  have hnn : ∀ p, 0 ≤ ‖kern n p‖ - (conj l * kern n p).re := by
    intro p
    have := Complex.re_le_norm (conj l * kern n p)
    rw [norm_mul, Complex.norm_conj, h, one_mul] at this
    linarith
  have hae := (integral_eq_zero_iff_of_nonneg hnn
    (hki.norm.sub hkr)).1 hI
  -- pointwise consequence
  have hpt : ∀ x y : UCirc, x ≠ y → ‖kern n (x, y)‖ - (conj l * kern n (x, y)).re = 0 →
      ((x : ℂ) * y) ^ (n + 1) = - l := by
    intro x y hxy h0
    have hne : (x : ℂ) - y ≠ 0 := sub_ne_zero.2 fun h => hxy (Subtype.ext h)
    have hsq : ((x : ℂ) - y) ^ 2 = - ((‖(x : ℂ) - y‖ ^ 2 : ℝ) : ℂ) * (x * y) := by
      have hx : (x : ℂ) * conj (x : ℂ) = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; simp
      have hy : (y : ℂ) * conj (y : ℂ) = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; simp
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sub]
      linear_combination ((x : ℂ) * y - y ^ 2) * hx + ((x : ℂ) * y - x ^ 2) * hy
    set w := ((x : ℂ) * y) ^ (n + 1) with hw
    have hk : kern n (x, y) = ((- (1 / 2 * ‖(x : ℂ) - y‖ ^ 2) : ℝ) : ℂ) * w := by
      simp only [kern, hsq, hw]; push_cast; ring
    have hwn : ‖w‖ = 1 := by simp [hw]
    have hpos : 0 < 1 / 2 * ‖(x : ℂ) - y‖ ^ 2 := by positivity
    have h3 : (conj l * w).re = -1 := by
      rw [hk, mul_left_comm, Complex.re_ofReal_mul, norm_mul, hwn, Complex.norm_real,
        Real.norm_eq_abs, abs_neg, abs_of_pos hpos] at h0
      have : (1 / 2 * ‖(x : ℂ) - y‖ ^ 2) * (1 + (conj l * w).re) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hpos.ne'
      · linarith
    have h4 : ‖w + l‖ ^ 2 = 0 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_eq_norm_sq,
        Complex.normSq_eq_norm_sq, hwn, h]
      have : (w * conj l).re = -1 := by rw [mul_comm]; exact h3
      rw [this]; norm_num
    have h5 : w + l = 0 := by simpa using h4
    exact eq_neg_of_add_eq_zero_left h5
  have h6 := Measure.ae_ae_of_ae_prod hae
  obtain ⟨x, hx⟩ := h6.exists
  have hfin : Set.Finite {y : UCirc | (y : ℂ) ^ (n + 1) = - l * ((x : ℂ)⁻¹) ^ (n + 1)} := by
    have : Set.Finite {z : ℂ | z ^ (n + 1) = - l * ((x : ℂ)⁻¹) ^ (n + 1)} := by
      refine (Polynomial.nthRoots (n + 1) (- l * ((x : ℂ)⁻¹) ^ (n + 1))).toFinset.finite_toSet.subset ?_
      intro z hz
      simpa [Polynomial.mem_nthRoots] using hz
    exact this.preimage (fun a _ b _ h => Subtype.ext h)
  have h7 : ∀ᵐ y ∂μ, y ∉ insert x {y : UCirc | (y : ℂ) ^ (n + 1) = - l * ((x : ℂ)⁻¹) ^ (n + 1)} :=
    measure_eq_zero_iff_ae_notMem.1 ((hfin.insert x).measure_zero μ)
  obtain ⟨y, hy1, hy2⟩ := (hx.and h7).exists
  apply hy2
  by_cases hxy : x = y
  · exact Or.inl hxy.symm
  · right
    have := hpt x y hxy hy1
    have hx0 : (x : ℂ) ≠ 0 := by intro h; simpa [h] using norm_ucirc x
    show (y : ℂ) ^ (n + 1) = _
    rw [← this, mul_pow, inv_pow]
    field_simp
/-! ## The moment form of the Herglotz theorem -/

/-- The measure for one radius `r < 1`: density `(2 Re g(r e^{iθ}) - 1) / 2π`, `x = e^{-iθ}`. -/
lemma exists_measure_radius {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 1)) (h0 : g 0 = 1)
    (hre : ∀ z ∈ ball (0 : ℂ) 1, 1 / 2 ≤ (g z).re) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ μ : Measure UCirc, IsProbabilityMeasure μ ∧
      ∀ k, moment μ k = taylorCoeff g k * (r : ℂ) ^ k := by
  have hsub : closedBall (0 : ℂ) r ⊆ ball 0 1 := closedBall_subset_ball hr1
  have hmem : ∀ θ : ℝ, circleMap 0 r θ ∈ ball (0 : ℂ) 1 := fun θ =>
    hsub (sphere_subset_closedBall (circleMap_mem_sphere 0 hr0.le θ))
  have hgc : Continuous fun θ : ℝ => g (circleMap 0 r θ) :=
    hg.continuousOn.comp_continuous (continuous_circleMap 0 r) hmem
  set p : ℝ → ℝ := fun θ => (2 * π)⁻¹ * (2 * (g (circleMap 0 r θ)).re - 1) with hp
  have hpc : Continuous p := by
    have := Complex.continuous_re.comp hgc
    simp only [Function.comp_def] at this
    fun_prop
  have hp0 : ∀ θ, 0 ≤ p θ := by
    intro θ
    have := hre _ (hmem θ)
    have h2 : 0 ≤ 2 * (g (circleMap 0 r θ)).re - 1 := by linarith
    exact mul_nonneg (by positivity) h2
  let e : ℝ → UCirc := fun θ => ⟨circleMap 0 1 (-θ), circleMap_mem_sphere 0 zero_le_one _⟩
  have he : Continuous e := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_circleMap 0 1).comp continuous_neg
  set ν : Measure ℝ := (volume.restrict (Ioc 0 (2 * π))).withDensity
    (fun θ => ENNReal.ofReal (p θ)) with hν
  have hpi : Integrable p (volume.restrict (Ioc 0 (2 * π))) :=
    (hpc.integrableOn_Icc (a := 0) (b := 2 * π)).mono_set Ioc_subset_Icc_self
  have hfin : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal hpi.2
  have hmom : ∀ k, moment (ν.map e) k = taylorCoeff g k * (r : ℂ) ^ k := by
    intro k
    have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
    have hdg : DiffContOnCl ℂ g (ball 0 r) :=
      (hg.mono (by rw [closure_ball _ hr0.ne']; exact hsub)).diffContOnCl
    -- first average
    have A1 : Real.circleAverage (fun z => (r : ℂ) ^ k * ((z ^ k)⁻¹ * g z)) 0 r
        = taylorCoeff g k * (r : ℂ) ^ k := by
      rw [Real.circleAverage_eq_circleIntegral hr0.ne']
      have hC := hdg.circleIntegral_one_div_sub_center_pow_smul hr0 k
      have : ∮ z in C(0, r), (z - 0)⁻¹ • ((r : ℂ) ^ k * ((z ^ k)⁻¹ * g z))
          = (r : ℂ) ^ k * ∮ z in C(0, r), (1 / (z - 0) ^ (k + 1)) • g z := by
        rw [← circleIntegral.integral_const_mul]
        congr 1
        ext z
        simp [pow_succ]
        ring
      rw [this, hC]
      have hpi0 : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      have hfac : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
      simp only [smul_eq_mul, taylorCoeff]
      field_simp
    -- second average
    have A2 : Real.circleAverage (fun z => (g z - 1) * (z / r) ^ k) 0 r = 0 := by
      have hd : DifferentiableOn ℂ (fun z => (g z - 1) * (z / r) ^ k) (ball 0 1) := by
        have : Differentiable ℂ fun z : ℂ => (z / r) ^ k := by fun_prop
        exact (hg.sub_const 1).mul this.differentiableOn
      have hd2 : DiffContOnCl ℂ (fun z => (g z - 1) * (z / r) ^ k) (ball 0 |r|) := by
        rw [abs_of_pos hr0]
        exact (hd.mono (by rw [closure_ball _ hr0.ne']; exact hsub)).diffContOnCl
      rw [hd2.circleAverage]
      simp [h0]
    have hx : ∀ θ, (e θ : ℂ) = (r : ℂ) * (circleMap 0 r θ)⁻¹ := by
      intro θ
      simp only [e, circleMap, zero_add]
      push_cast
      rw [neg_mul, Complex.exp_neg]
      field_simp
    have hxc : ∀ θ, (e θ : ℂ) = conj (circleMap 0 r θ / r) := by
      intro θ
      simp only [e, circleMap, zero_add]
      rw [mul_div_cancel_left₀ _ hrc, ← Complex.exp_conj]
      simp
    have hptw : ∀ θ, ((p θ : ℝ) : ℂ) * (e θ : ℂ) ^ k = ((2 * π)⁻¹ : ℝ) *
        ((r : ℂ) ^ k * (((circleMap 0 r θ) ^ k)⁻¹ * g (circleMap 0 r θ))
         + conj ((g (circleMap 0 r θ) - 1) * (circleMap 0 r θ / r) ^ k)) := by
      intro θ
      have e1 : (e θ : ℂ) ^ k = (r : ℂ) ^ k * ((circleMap 0 r θ) ^ k)⁻¹ := by
        rw [hx, mul_pow, inv_pow]
      have e2 : (e θ : ℂ) ^ k = conj ((circleMap 0 r θ / r) ^ k) := by
        rw [hxc, map_pow]
      have e3 : ((2 * (g (circleMap 0 r θ)).re - 1 : ℝ) : ℂ)
          = g (circleMap 0 r θ) + conj (g (circleMap 0 r θ) - 1) := by
        rw [map_sub, map_one, ← add_sub_assoc, Complex.add_conj]; push_cast; ring
      rw [map_mul, ← e2, ← mul_assoc, ← e1, hp]
      simp only
      rw [Complex.ofReal_mul, e3]
      ring
    have hcm : Continuous fun θ : ℝ => circleMap 0 r θ := continuous_circleMap 0 r
    have hne : ∀ θ : ℝ, (circleMap 0 r θ) ^ k ≠ 0 := fun θ =>
      pow_ne_zero _ (circleMap_ne_center hr0.ne')
    have c1 : Continuous fun θ : ℝ =>
        (r : ℂ) ^ k * (((circleMap 0 r θ) ^ k)⁻¹ * g (circleMap 0 r θ)) :=
      continuous_const.mul (((hcm.pow k).inv₀ hne).mul hgc)
    have c2 : Continuous fun θ : ℝ =>
        (g (circleMap 0 r θ) - 1) * (circleMap 0 r θ / r) ^ k :=
      (hgc.sub continuous_const).mul ((hcm.div_const _).pow k)
    have c3 : Continuous fun θ : ℝ =>
        conj ((g (circleMap 0 r θ) - 1) * (circleMap 0 r θ / r) ^ k) :=
      Complex.continuous_conj.comp c2
    unfold moment
    rw [integral_map he.aemeasurable (by fun_prop), hν,
      integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp)]
    have : ∀ θ, (ENNReal.ofReal (p θ)).toReal • (e θ : ℂ) ^ k = ((p θ : ℝ) : ℂ) * (e θ : ℂ) ^ k := by
      intro θ
      rw [ENNReal.toReal_ofReal (hp0 θ), Complex.real_smul]
    simp_rw [this, hptw]
    rw [← intervalIntegral.integral_of_le (by positivity), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (c1.intervalIntegrable _ _) (c3.intervalIntegrable _ _),
      mul_add]
    have B1 : (((2 * π)⁻¹ : ℝ) : ℂ) * ∫ θ in (0 : ℝ)..2 * π,
        (r : ℂ) ^ k * (((circleMap 0 r θ) ^ k)⁻¹ * g (circleMap 0 r θ))
        = taylorCoeff g k * (r : ℂ) ^ k := by
      rw [← A1, Real.circleAverage, Complex.real_smul]
    have B2 : ∫ θ in (0 : ℝ)..2 * π,
        conj ((g (circleMap 0 r θ) - 1) * (circleMap 0 r θ / r) ^ k) = 0 := by
      rw [Real.circleAverage, Complex.real_smul] at A2
      have h3 := (mul_eq_zero.1 A2).resolve_left (by
        exact_mod_cast (inv_ne_zero (by positivity : (2 * π) ≠ 0)))
      rw [intervalIntegral.integral_of_le (by positivity)] at h3 ⊢
      rw [integral_conj, h3, map_zero]
    rw [B1, B2]; simp
  refine ⟨ν.map e, ?_, hmom⟩
  have h1 := hmom 0
  have hfm : IsFiniteMeasure (ν.map e) := Measure.isFiniteMeasure_map _ _
  simp only [moment, pow_zero, integral_const, mul_one, taylorCoeff,
    iteratedDeriv_zero, h0] at h1
  constructor
  have h2 : (ν.map e).real univ = 1 := by
    simpa using h1
  rwa [measureReal_def, ENNReal.toReal_eq_one_iff] at h2

/-- **Herglotz theorem, moment form**: if `g` is analytic in the disk, `g(0) = 1` and `Re g ≥ 1/2`,
then the Taylor coefficients of `g` are the moments of a probability measure on the circle. -/
lemma exists_measure {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 1)) (h0 : g 0 = 1)
    (hre : ∀ z ∈ ball (0 : ℂ) 1, 1 / 2 ≤ (g z).re) :
    ∃ μ : Measure UCirc, IsProbabilityMeasure μ ∧ ∀ k, moment μ k = taylorCoeff g k := by
  have hr0 : ∀ n : ℕ, (0 : ℝ) < 1 - 1 / ((n : ℝ) + 2) := by
    intro n
    rw [sub_pos, div_lt_one (by positivity)]
    have : (0 : ℝ) ≤ n := by positivity
    linarith
  have hr1 : ∀ n : ℕ, 1 - 1 / ((n : ℝ) + 2) < 1 := by
    intro n; have : 0 < 1 / ((n : ℝ) + 2) := by positivity
    linarith
  choose μ hμ hm using fun n : ℕ => exists_measure_radius hg h0 hre (hr0 n) (hr1 n)
  let P : ℕ → ProbabilityMeasure UCirc := fun n => ⟨μ n, hμ n⟩
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  obtain ⟨m, -, hU⟩ := (isCompact_univ (X := ProbabilityMeasure UCirc)).ultrafilter_le_nhds
    (U.map P) (by simp)
  have hT : Tendsto P U (𝓝 m) := hU
  refine ⟨m, inferInstance, fun k => ?_⟩
  have h1 := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).1 hT
    (BoundedContinuousFunction.mkOfCompact ⟨fun x : UCirc => (x : ℂ) ^ k, by fun_prop⟩)
  have h2 : Tendsto (fun n => moment (μ n) k) U (𝓝 (moment m k)) := h1
  have h3 : Tendsto (fun n => moment (μ n) k) atTop (𝓝 (taylorCoeff g k)) := by
    simp_rw [hm]
    have h4 : Tendsto (fun n : ℕ => 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
      have : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
        have := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (2 : ℝ)))
        exact this.inv_tendsto_atTop.congr fun n => by simp
      simpa using tendsto_const_nhds.sub this
    have h5 : Tendsto (fun n : ℕ => ((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ)) atTop (𝓝 1) := by
      exact_mod_cast (Complex.continuous_ofReal.tendsto 1).comp h4
    simpa using (h5.pow k).const_mul (taylorCoeff g k)
  exact tendsto_nhds_unique h2 (h3.mono_left (Ultrafilter.of_le atTop))
end Moments

/-! ## From the class `𝒰` to `Re (f(z)/z) > 1/2` -/

lemma ball_nhds {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : ball (0 : ℂ) 1 ∈ 𝓝 z := isOpen_ball.mem_nhds hz
lemma zero_mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos

lemma taylorCoeff_eq_coeff {f : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ}
    (hp : HasFPowerSeriesAt f p 0) (n : ℕ) : taylorCoeff f n = p.coeff n := by
  have := hp.eq_formalMultilinearSeries hp.analyticAt.hasFPowerSeriesAt
  rw [this, FormalMultilinearSeries.coeff_ofScalars, taylorCoeff]

lemma taylorCoeff_dslope {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (n : ℕ) :
    taylorCoeff (dslope f 0) n = taylorCoeff f (n + 1) := by
  obtain ⟨p, hp⟩ := hf
  rw [taylorCoeff_eq_coeff hp, taylorCoeff_eq_coeff hp.has_fpower_series_dslope_fslope,
    FormalMultilinearSeries.coeff_fslope]

lemma analyticAt_zero {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) : AnalyticAt ℂ f 0 :=
  hf.analyticAt (ball_nhds zero_mem)

lemma dslope_diff {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) :
    DifferentiableOn ℂ (dslope f 0) (ball 0 1) :=
  (Complex.differentiableOn_dslope (ball_nhds zero_mem)).2 hf

lemma mul_dslope {f : ℂ → ℂ} (h0 : f 0 = 0) (z : ℂ) : f z = z * dslope f 0 z := by
  have := sub_smul_dslope f 0 z
  simpa [h0] using this.symm

/-- Schwarz: if `z * s z` is bounded by one, so is `s`. -/
lemma schwarz_div {s : ℂ → ℂ} (hs : DifferentiableOn ℂ s (ball 0 1))
    (h : ∀ z ∈ ball (0 : ℂ) 1, ‖z * s z‖ ≤ 1) : ∀ z ∈ ball (0 : ℂ) 1, ‖s z‖ ≤ 1 := by
  intro z hz
  have hd : DifferentiableOn ℂ (fun z => z * s z) (ball 0 1) := differentiableOn_id.mul hs
  have hm : MapsTo (fun z => z * s z) (ball 0 1) (closedBall ((fun z => z * s z) 0) 1) := by
    intro w hw; simpa using h w hw
  have h1 := Complex.norm_dslope_le_div_of_mapsTo_ball hd hm hz
  have h2 : dslope (fun z => z * s z) 0 z = s z := by
    by_cases hz0 : z = 0
    · subst hz0
      have h3 : HasDerivAt (fun z => z * s z) (1 * s 0 + 0 * deriv s 0) 0 :=
        (hasDerivAt_id 0).mul (hs.differentiableAt (ball_nhds hz)).hasDerivAt
      rw [dslope_same, h3.deriv]; simp
    · rw [dslope_of_ne _ hz0, slope_def_field]
      field_simp
      simp
      ring
  rwa [h2, div_one] at h1

/-- Step 1: `f(z) = z / (1 - z k(z))` with `k(0) = 0`, `|k'| ≤ 1`. -/
lemma IsClassU.representation {f : ℂ → ℂ} (hf : IsClassU f) (h2 : taylorCoeff f 2 = 0) :
    ∃ k : ℂ → ℂ, DifferentiableOn ℂ k (ball 0 1) ∧ k 0 = 0 ∧
      (∀ z ∈ ball (0 : ℂ) 1, ‖deriv k z‖ ≤ 1) ∧
      ∀ z ∈ ball (0 : ℂ) 1, dslope f 0 z * (1 - z * k z) = 1 := by
  set g := dslope f 0 with hg
  have hgd : DifferentiableOn ℂ g (ball 0 1) := dslope_diff hf.differentiableOn
  have hfg : ∀ z, f z = z * g z := mul_dslope hf.map_zero
  have hg0 : g 0 = 1 := by rw [hg, dslope_same, hf.deriv_zero]
  have hgne : ∀ z ∈ ball (0 : ℂ) 1, g z ≠ 0 := by
    intro z hz h
    by_cases hz0 : z = 0
    · subst hz0; simp [hg0] at h
    · exact hf.ne_zero z hz hz0 (by rw [hfg, h, mul_zero])
  have hg1 : deriv g 0 = 0 := by
    have := taylorCoeff_dslope (analyticAt_zero hf.differentiableOn) 1
    rw [h2] at this
    simpa [taylorCoeff, iteratedDeriv_one] using this
  set h : ℂ → ℂ := fun z => 1 - (g z)⁻¹ with hh
  have hhd : DifferentiableOn ℂ h (ball 0 1) := (hgd.inv hgne).const_sub 1
  have hh0 : h 0 = 0 := by simp [hh, hg0]
  set k := dslope h 0 with hk
  have hkd : DifferentiableOn ℂ k (ball 0 1) := dslope_diff hhd
  have hhk : ∀ z, h z = z * k z := mul_dslope hh0
  have hgder : ∀ z ∈ ball (0 : ℂ) 1, HasDerivAt g (deriv g z) z := fun z hz =>
    (hgd.differentiableAt (ball_nhds hz)).hasDerivAt
  have hhder : ∀ z ∈ ball (0 : ℂ) 1, HasDerivAt h (deriv g z / g z ^ 2) z := by
    intro z hz
    have := ((hgder z hz).inv (hgne z hz)).const_sub 1
    convert! this using 1
    ring
  have hk0 : k 0 = 0 := by
    rw [hk, dslope_same, (hhder 0 zero_mem).deriv, hg1, zero_div]
  have hkder : ∀ z ∈ ball (0 : ℂ) 1, HasDerivAt k (deriv k z) z := fun z hz =>
    (hkd.differentiableAt (ball_nhds hz)).hasDerivAt
  have hW : ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 →
      (z / f z) ^ 2 * deriv f z - 1 = z * (z * deriv k z) := by
    intro z hz hz0
    have d1 : HasDerivAt f (1 * g z + z * deriv g z) z := by
      have := (hasDerivAt_id z).mul (hgder z hz)
      have e : f = fun z => id z * g z := funext hfg
      rw [e]; exact this
    have d2 : deriv g z / g z ^ 2 = 1 * k z + z * deriv k z := by
      have := (hasDerivAt_id z).mul (hkder z hz)
      have e : h = fun z => id z * k z := funext hhk
      have h3 := hhder z hz
      rw [e] at h3
      exact h3.unique this
    have d3 := hhk z
    have hgz := hgne z hz
    rw [d1.deriv, hfg]
    have e1 : (z / (z * g z)) ^ 2 * (1 * g z + z * deriv g z)
        = (g z)⁻¹ + z * (deriv g z / g z ^ 2) := by
      field_simp
    rw [e1, d2]
    simp only [hh] at d3
    linear_combination -d3
  have hs : DifferentiableOn ℂ (deriv k) (ball 0 1) := hkd.deriv isOpen_ball
  refine ⟨k, hkd, hk0, ?_, ?_⟩
  · apply schwarz_div hs
    apply schwarz_div (differentiableOn_id.mul hs)
    intro z hz
    by_cases hz0 : z = 0
    · simp [hz0]
    · have := hf.norm_lt_one z hz hz0
      rw [hW z hz hz0] at this
      exact this.le
  · intro z hz
    have hgz := hgne z hz
    rw [← hhk z]
    simp only [hh]
    field_simp
    ring

lemma norm_le_of_deriv {k : ℂ → ℂ} (hk : DifferentiableOn ℂ k (ball 0 1)) (h0 : k 0 = 0)
    (h1 : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv k z‖ ≤ 1) : ∀ z ∈ ball (0 : ℂ) 1, ‖k z‖ ≤ ‖z‖ := by
  intro z hz
  have := (convex_ball (0 : ℂ) 1).norm_image_sub_le_of_norm_deriv_le
    (fun w hw => hk.differentiableAt (ball_nhds hw)) h1 zero_mem hz
  simpa [h0] using this

lemma half_le_re {w v : ℂ} (h : w * (1 - v) = 1) (hv : ‖v‖ < 1) : 1 / 2 < w.re := by
  have h1 : (1 : ℂ) - v ≠ 0 := fun h0 => by simp [h0] at h
  have hw : w = (1 - v)⁻¹ := eq_inv_of_mul_eq_one_left h
  have hpos : 0 < Complex.normSq (1 - v) := Complex.normSq_pos.2 h1
  rw [hw, Complex.inv_re, lt_div_iff₀ hpos]
  have h2 : Complex.normSq v < 1 := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg v]
  rw [Complex.normSq_sub]
  simp at *
  linarith

lemma IsClassU.half_lt_re {f : ℂ → ℂ} (hf : IsClassU f) (h2 : taylorCoeff f 2 = 0) :
    ∀ z ∈ ball (0 : ℂ) 1, 1 / 2 < (dslope f 0 z).re := by
  obtain ⟨k, hkd, hk0, hk1, hk⟩ := hf.representation h2
  intro z hz
  apply half_le_re (hk z hz)
  have h3 := norm_le_of_deriv hkd hk0 hk1 z hz
  have hz1 : ‖z‖ < 1 := by simpa using hz
  rw [norm_mul]
  nlinarith [norm_nonneg z, norm_nonneg (k z)]

/-! ### Zeros of `f` -/

/-- If the inequality of the class holds wherever `f(z) ≠ 0`, then `f` has no zero except `0`:
near a zero `w ≠ 0` the derivative of `1/f` would be bounded, so `1/f` would be bounded. -/
lemma ne_zero_of_weak {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f (ball 0 1))
    (h1 : deriv f 0 = 1)
    (hU : ∀ z ∈ ball (0 : ℂ) 1, f z ≠ 0 → ‖(z / f z) ^ 2 * deriv f z - 1‖ < 1) :
    ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → f z ≠ 0 := by
  intro w hw hw0 hfw
  have han : AnalyticOnNhd ℂ f (ball 0 1) := hd.analyticOnNhd isOpen_ball
  -- `f` is not identically zero near `w`
  have hiso : ∀ᶠ z in 𝓝[≠] w, f z ≠ 0 := by
    rcases (han w hw).eventually_eq_zero_or_eventually_ne_zero with h | h
    · exfalso
      have h3 : EqOn f 0 (ball 0 1) :=
        han.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball _ _).isPreconnected hw h
      have h4 : f =ᶠ[𝓝 0] 0 := h3.eventuallyEq_of_mem (ball_nhds zero_mem)
      rw [h4.deriv_eq] at h1
      simp at h1
    · exact h
  -- a radius
  have hev : ∀ᶠ z in 𝓝 w, z ∈ ball (0 : ℂ) 1 ∧ ‖w‖ / 2 < ‖z‖ := by
    refine Filter.Eventually.and (ball_nhds hw) ?_
    have : ‖w‖ / 2 < ‖w‖ := by have := norm_pos_iff.2 hw0; linarith
    exact continuous_norm.continuousAt.eventually (lt_mem_nhds this)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
    (hev.and (eventually_nhdsWithin_iff.1 hiso))
  set C : ℝ := 2 / (‖w‖ / 2) ^ 2 with hC
  have hwpos : 0 < ‖w‖ / 2 := by have := norm_pos_iff.2 hw0; linarith
  let c : ℝ → ℂ := fun t => w + t
  have hcin : ∀ t ∈ Ioc (0 : ℝ) (δ / 2), dist (c t) w < δ ∧ c t ≠ w := by
    intro t ht
    constructor
    · simp only [c, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos ht.1]
      linarith [ht.2]
    · simp [c, ht.1.ne']
  have hder : ∀ t ∈ Ioc (0 : ℝ) (δ / 2), HasDerivWithinAt (fun t => (f (c t))⁻¹)
      (-deriv f (c t) / f (c t) ^ 2) (Ioc 0 (δ / 2)) t := by
    intro t ht
    obtain ⟨h3, h4⟩ := hcin t ht
    obtain ⟨⟨h5, -⟩, h6⟩ := hball h3
    have hc : HasDerivAt c 1 t := by
      simpa [c] using (Complex.ofRealCLM.hasDerivAt (x := t)).const_add w
    have hfc : HasDerivAt (fun t => f (c t)) (deriv f (c t) * 1) t :=
      ((hd.differentiableAt (ball_nhds h5)).hasDerivAt).comp t hc
    rw [mul_one] at hfc
    exact (hfc.inv (h6 h4)).hasDerivWithinAt
  have hbd : ∀ t ∈ Ioc (0 : ℝ) (δ / 2), ‖-deriv f (c t) / f (c t) ^ 2‖ ≤ C := by
    intro t ht
    obtain ⟨h3, h4⟩ := hcin t ht
    obtain ⟨⟨h5, h7⟩, h6⟩ := hball h3
    have h8 := hU _ h5 (h6 h4)
    have h9 : ‖(c t / f (c t)) ^ 2 * deriv f (c t)‖ ≤ 2 := by
      have := norm_add_le ((c t / f (c t)) ^ 2 * deriv f (c t) - 1) 1
      rw [sub_add_cancel, norm_one] at this
      linarith
    have h10 : ‖-deriv f (c t) / f (c t) ^ 2‖ * ‖c t‖ ^ 2 ≤ 2 := by
      rw [← norm_pow, ← norm_mul]
      convert! h9 using 1
      rw [← norm_neg]
      congr 1
      ring
    rw [hC, le_div_iff₀ (by positivity)]
    refine le_trans ?_ h10
    gcongr
  have hbdd : ∀ t ∈ Ioc (0 : ℝ) (δ / 2), ‖(f (c t))⁻¹‖ ≤ ‖(f (c (δ / 2)))⁻¹‖ + C * (δ / 2) := by
    intro t ht
    have hmem : δ / 2 ∈ Ioc (0 : ℝ) (δ / 2) := ⟨by linarith, le_rfl⟩
    have h3 := (convex_Ioc (0 : ℝ) (δ / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le
      hder hbd hmem ht
    have h4 : ‖t - δ / 2‖ ≤ δ / 2 := by
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [ht.1, ht.2]
    have h5 := norm_add_le ((f (c t))⁻¹ - (f (c (δ / 2)))⁻¹) (f (c (δ / 2)))⁻¹
    rw [sub_add_cancel] at h5
    have hC0 : 0 ≤ C := by positivity
    have := mul_le_mul_of_nonneg_left h4 hC0
    linarith
  set B := ‖(f (c (δ / 2)))⁻¹‖ + C * (δ / 2) with hB
  have hT : Tendsto (fun t : ℝ => ‖f (c t)‖) (𝓝[>] 0) (𝓝 0) := by
    have hcc : ContinuousAt (fun t : ℝ => ‖f (c t)‖) 0 := by
      have h3 : ContinuousAt f (c 0) := by
        simp only [c, Complex.ofReal_zero, add_zero]
        exact (hd.differentiableAt (ball_nhds hw)).continuousAt
      have h4 : ContinuousAt c 0 := by
        simp only [c]; fun_prop
      exact (ContinuousAt.comp (f := c) (g := f) h3 h4).norm
    have h5 : ‖f (c 0)‖ = 0 := by simp [c, hfw]
    have := hcc.tendsto
    rw [h5] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hge : ∀ᶠ t : ℝ in 𝓝[>] 0, 1 / (|B| + 1) ≤ ‖f (c t)‖ := by
    filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < δ / 2 by linarith)] with t ht
    have h3 := hbdd t ht
    obtain ⟨h4, h5⟩ := hcin t ht
    have h6 : 0 < ‖f (c t)‖ := norm_pos_iff.2 ((hball h4).2 h5)
    rw [norm_inv] at h3
    have h7 : ‖f (c t)‖⁻¹ ≤ |B| + 1 := by linarith [le_abs_self B]
    rw [one_div]
    exact inv_le_of_inv_le₀ h6 h7
  have := ge_of_tendsto hT hge
  have h8 : 0 < 1 / (|B| + 1) := by positivity
  linarith


/-! ## The bound -/

/-- `H₂(n)(f) = aₙ aₙ₊₂ - aₙ₊₁²`. -/
theorem secondHankelDet_eq (f : ℂ → ℂ) (n : ℕ) :
    secondHankelDet f n
      = taylorCoeff f n * taylorCoeff f (n + 2) - taylorCoeff f (n + 1) ^ 2 := by
  simp [secondHankelDet, hankelDet, Matrix.det_fin_two, sq]

/-- The coefficients of `f` as moments, if `Re (f(z)/z) ≥ 1/2`. -/
lemma exists_measure_of_re {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f (ball 0 1))
    (h1 : deriv f 0 = 1) (hre : ∀ z ∈ ball (0 : ℂ) 1, 1 / 2 ≤ (dslope f 0 z).re) :
    ∃ μ : Measure UCirc, IsProbabilityMeasure μ ∧ ∀ k, moment μ k = taylorCoeff f (k + 1) := by
  obtain ⟨μ, hμ, hm⟩ := exists_measure (dslope_diff hd) (by rw [dslope_same, h1]) hre
  exact ⟨μ, hμ, fun k => by rw [hm, taylorCoeff_dslope (analyticAt_zero hd)]⟩

/-- **General bound.** If `f(z) = z + a₂ z² + ...` is analytic in the unit disk and
`Re (f(z)/z) > 1/2` there, then `|aₙ aₙ₊₂ - aₙ₊₁²| ≤ 1 - |a₂|²` for every `n ≥ 1`. -/
theorem norm_hankel_le_of_re {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f (ball 0 1))
    (h0 : f 0 = 0) (h1 : deriv f 0 = 1)
    (hre : ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → 1 / 2 < (f z / z).re) {n : ℕ} (hn : 1 ≤ n) :
    ‖taylorCoeff f n * taylorCoeff f (n + 2) - taylorCoeff f (n + 1) ^ 2‖
      ≤ 1 - ‖taylorCoeff f 2‖ ^ 2 := by
  obtain ⟨μ, hμ, hm⟩ := exists_measure_of_re hd h1 (by
    intro z hz
    by_cases hz0 : z = 0
    · subst hz0; rw [dslope_same, h1]; norm_num
    · have := hre z hz hz0
      rw [dslope_of_ne _ hz0, slope_def_field, h0, sub_zero, sub_zero]
      exact this.le)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have := norm_moment_hankel_le μ m
  simpa only [hm] using this

/-- **The conjecture with explicit coefficients, for every `n ≥ 1`** (the source asks `n ≥ 3`). -/
theorem norm_hankel_le_one {f : ℂ → ℂ} (hf : IsClassU f) (h2 : taylorCoeff f 2 = 0)
    {n : ℕ} (hn : 1 ≤ n) :
    ‖taylorCoeff f n * taylorCoeff f (n + 2) - taylorCoeff f (n + 1) ^ 2‖ ≤ 1 := by
  have := norm_hankel_le_of_re hf.differentiableOn hf.map_zero hf.deriv_zero (by
    intro z hz hz0
    have := hf.half_lt_re h2 z hz
    rwa [dslope_of_ne _ hz0, slope_def_field, hf.map_zero, sub_zero, sub_zero] at this) hn
  simpa [h2] using this

/-- **Conjecture 1 of Obradović and Tuneski is true.** -/
theorem obradovicTuneskiHankelConjecture : ObradovicTuneskiHankelConjecture := by
  intro f hf h2 n hn
  rw [secondHankelDet_eq]
  exact norm_hankel_le_one hf h2 (by omega)

/-! ## Remarks on the definition of the class -/

/-- The clause `ne_zero` of `IsClassU` is automatic: it is enough to ask the inequality at the
points of the disk where `f(z) ≠ 0`. -/
theorem isClassU_iff_weak (f : ℂ → ℂ) :
    IsClassU f ↔ DifferentiableOn ℂ f (ball 0 1) ∧ f 0 = 0 ∧ deriv f 0 = 1 ∧
      ∀ z ∈ ball (0 : ℂ) 1, f z ≠ 0 → ‖(z / f z) ^ 2 * deriv f z - 1‖ < 1 := by
  constructor
  · intro h
    refine ⟨h.differentiableOn, h.map_zero, h.deriv_zero, fun z hz hfz => ?_⟩
    exact h.norm_lt_one z hz (fun h0 => hfz (by rw [h0, h.map_zero]))
  · rintro ⟨hd, h0, h1, hU⟩
    have hne := ne_zero_of_weak hd h1 hU
    exact ⟨hd, h0, h1, hne, fun z hz hz0 => hU z hz (hne z hz hz0)⟩

/-- The quantity `(z/f(z))² f'(z)` tends to `1` at `0`, so the inequality that defines `𝒰` reads
`|1 - 1| < 1` at the origin. -/
theorem IsClassU.tendsto_quotient {f : ℂ → ℂ} (hf : IsClassU f) :
    Tendsto (fun z => (z / f z) ^ 2 * deriv f z) (𝓝[≠] 0) (𝓝 1) := by
  have hg : ContinuousAt (dslope f 0) 0 :=
    ((dslope_diff hf.differentiableOn).differentiableAt (ball_nhds zero_mem)).continuousAt
  have hg0 : dslope f 0 0 = 1 := by rw [dslope_same, hf.deriv_zero]
  have hd : ContinuousAt (deriv f) 0 :=
    ((hf.differentiableOn.deriv isOpen_ball).differentiableAt (ball_nhds zero_mem)).continuousAt
  have h3 : ContinuousAt (fun z => ((dslope f 0 z)⁻¹) ^ 2 * deriv f z) 0 :=
    ((hg.inv₀ (by rw [hg0]; exact one_ne_zero)).pow 2).mul hd
  have h4 := h3.tendsto
  simp only [hg0, hf.deriv_zero, inv_one, one_pow, one_mul] at h4
  refine (h4.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz0 : z ≠ 0 := hz
  rw [mul_dslope hf.map_zero z]
  congr 2
  field_simp

/-! ## Sharpness -/

lemma one_sub_ne {c z : ℂ} (hc : ‖c‖ ≤ 1) (hz : z ∈ ball (0 : ℂ) 1) :
    ‖c * z ^ 2‖ < 1 ∧ 1 - c * z ^ 2 ≠ 0 := by
  have hz1 : ‖z‖ < 1 := by simpa using hz
  have h1 : ‖c * z ^ 2‖ < 1 := by
    rw [norm_mul, norm_pow]
    have : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
    nlinarith [norm_nonneg c, sq_nonneg ‖z‖]
  refine ⟨h1, fun h => ?_⟩
  rw [← sub_eq_zero.1 h] at h1
  simp at h1

lemma extremal_hasDerivAt {c z : ℂ} (hc : ‖c‖ ≤ 1) (hz : z ∈ ball (0 : ℂ) 1) :
    HasDerivAt (extremal c) ((1 + c * z ^ 2) / (1 - c * z ^ 2) ^ 2) z := by
  have h1 : HasDerivAt (fun z : ℂ => 1 - c * z ^ 2) (-(c * (2 * z))) z := by
    simpa using ((hasDerivAt_pow 2 z).const_mul c).const_sub 1
  have h2 := (hasDerivAt_id z).div h1 (one_sub_ne hc hz).2
  convert! h2 using 1
  simp only [id]
  ring

/-- `z / (1 - c z²)` belongs to `𝒰` for `|c| ≤ 1`. -/
theorem extremal_isClassU {c : ℂ} (hc : ‖c‖ ≤ 1) : IsClassU (extremal c) where
  differentiableOn z hz := (extremal_hasDerivAt hc hz).differentiableAt.differentiableWithinAt
  map_zero := by simp [extremal]
  deriv_zero := by rw [(extremal_hasDerivAt hc zero_mem).deriv]; simp
  ne_zero z hz hz0 := div_ne_zero hz0 (one_sub_ne hc hz).2
  norm_lt_one z hz hz0 := by
    have h1 := (one_sub_ne hc hz).2
    have : (z / extremal c z) ^ 2 * deriv (extremal c) z - 1 = c * z ^ 2 := by
      rw [(extremal_hasDerivAt hc hz).deriv, extremal, div_div_cancel₀ hz0]
      field_simp
      ring
    rw [this]
    exact (one_sub_ne hc hz).1

/-- The Taylor coefficients of `z / (1 - c z²)`. -/
lemma taylorCoeff_extremal {c : ℂ} (hc : ‖c‖ ≤ 1) (n : ℕ) :
    taylorCoeff (extremal c) n = if Even n then 0 else c ^ (n / 2) := by
  set b : ℕ → ℂ := fun n => if Even n then 0 else c ^ (n / 2) with hb
  have hp : HasFPowerSeriesAt (extremal c) (FormalMultilinearSeries.ofScalars ℂ b) 0 := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [ball_nhds zero_mem] with z hz
    simp only [FormalMultilinearSeries.coeff_ofScalars, zero_add, smul_eq_mul]
    have h1 : HasSum (fun k : ℕ => z ^ (2 * k) * b (2 * k)) 0 := by
      convert! hasSum_zero (α := ℂ) (β := ℕ) using 2 with k
      simp [hb]
    have h2 : HasSum (fun k : ℕ => z ^ (2 * k + 1) * b (2 * k + 1)) (extremal c z) := by
      have := (hasSum_geometric_of_norm_lt_one (one_sub_ne hc hz).1).mul_left z
      rw [← div_eq_mul_inv] at this
      refine HasSum.congr_fun this fun k => ?_
      have h3 : ¬ Even (2 * k + 1) := by simp
      have h4 : (2 * k + 1) / 2 = k := by omega
      simp only [hb, h3, if_false, h4]
      ring
    have h5 := HasSum.even_add_odd (f := fun n => z ^ n * b n) h1 h2
    rwa [zero_add] at h5
  rw [taylorCoeff_eq_coeff hp, FormalMultilinearSeries.coeff_ofScalars]

/-- For `z / (1 - c z²)` the second Hankel determinants are `(-1)ⁿ⁺¹ cⁿ`. -/
lemma hankel_extremal {c : ℂ} (hc : ‖c‖ ≤ 1) (n : ℕ) (hn : 1 ≤ n) :
    taylorCoeff (extremal c) n * taylorCoeff (extremal c) (n + 2)
      - taylorCoeff (extremal c) (n + 1) ^ 2 = (-1) ^ (n + 1) * c ^ n := by
  simp only [taylorCoeff_extremal hc]
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have h1 : Even (2 * k) := by simp
    have h2 : ¬ Even (2 * k + 1) := by simp
    have h3 : (2 * k + 1) / 2 = k := by omega
    simp only [h1, h2, h3, if_true, if_false, zero_mul, zero_sub]
    rw [Odd.neg_one_pow (by simp), ← pow_mul, mul_comm k 2]; ring
  · have h1 : ¬ Even (2 * k + 1) := by simp
    have h2 : Even (2 * k + 1 + 1) := ⟨k + 1, by ring⟩
    have h3 : ¬ Even (2 * k + 1 + 2) := by
      rw [show 2 * k + 1 + 2 = 2 * (k + 1) + 1 by ring]; simp
    have h4 : (2 * k + 1) / 2 = k := by omega
    have h5 : (2 * k + 1 + 2) / 2 = k + 1 := by omega
    simp only [h1, h2, h3, h4, h5, if_true, if_false]
    rw [Even.neg_one_pow h2]; ring

/-- **Sharpness.** The function `z / (1 - z²)` is in `𝒰`, has `a₂ = 0`, and
`|aₙ aₙ₊₂ - aₙ₊₁²| = 1` for every `n ≥ 1`. -/
theorem extremal_one_sharp :
    IsClassU (fun z => z / (1 - z ^ 2)) ∧ taylorCoeff (fun z => z / (1 - z ^ 2)) 2 = 0 ∧
      ∀ n : ℕ, 1 ≤ n → ‖secondHankelDet (fun z => z / (1 - z ^ 2)) n‖ = 1 := by
  have he : (fun z : ℂ => z / (1 - z ^ 2)) = extremal 1 := by
    funext z; simp [extremal]
  have h1 : ‖(1 : ℂ)‖ ≤ 1 := by simp
  rw [he]
  refine ⟨extremal_isClassU h1, by simp [taylorCoeff_extremal h1], fun n hn => ?_⟩
  rw [secondHankelDet_eq, hankel_extremal h1 n hn]
  simp

/-! ## The case of equality -/

/-- `g(z) = ∫ 1/(1 - x z) dμ(x)`, if `μ` has the Taylor coefficients of `g` as moments. -/
lemma eq_integral {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 1)) (μ : Measure UCirc)
    [IsProbabilityMeasure μ] (hm : ∀ k, moment μ k = taylorCoeff g k) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : g z = ∫ x : UCirc, (1 - (x : ℂ) * z)⁻¹ ∂μ := by
  have hz1 : ‖z‖ < 1 := by simpa using hz
  have h1 := Complex.hasSum_taylorSeries_on_ball hg hz
  have hn : ∀ (k : ℕ) (x : UCirc), ‖((x : ℂ) * z) ^ k‖ = ‖z‖ ^ k := by
    intro k x; rw [norm_pow, norm_mul, norm_ucirc, one_mul]
  have h2 := hasSum_integral_of_summable_integral_norm (μ := μ)
    (F := fun (k : ℕ) (x : UCirc) => ((x : ℂ) * z) ^ k)
    (fun k => integrable_of_cont μ (by fun_prop)) (by
      simp_rw [hn]
      simpa using summable_geometric_of_lt_one (norm_nonneg z) hz1)
  have h3 : ∀ x : UCirc, ∑' k : ℕ, ((x : ℂ) * z) ^ k = (1 - (x : ℂ) * z)⁻¹ := fun x =>
    tsum_geometric_of_norm_lt_one (by rw [norm_mul, norm_ucirc, one_mul]; exact hz1)
  simp_rw [h3] at h2
  refine h1.unique ?_
  convert! h2 using 2 with k
  simp_rw [mul_pow]
  rw [integral_mul_const]
  have := hm k
  rw [moment] at this
  rw [this, taylorCoeff, sub_zero, smul_eq_mul, smul_eq_mul]
  ring

/-- An atom of `μ` forces `g` to be unbounded. -/
lemma atom_unbounded {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 1)) (μ : Measure UCirc)
    [IsProbabilityMeasure μ] (hm : ∀ k, moment μ k = taylorCoeff g k) {x : UCirc}
    (hx : μ {x} ≠ 0) {K : ℝ} (hK : ∀ z ∈ ball (0 : ℂ) 1, ‖g z‖ ≤ K) : False := by
  have hpos : 0 < μ.real {x} := ENNReal.toReal_pos hx (measure_ne_top _ _)
  have hle1 : μ.real {x} ≤ 1 := measureReal_le_one
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 zero_mem)
  have key : ∀ t : ℝ, 0 < t → t < 1 → μ.real {x} ≤ K * t := by
    intro t ht0 ht1
    set z : ℂ := ((1 - t : ℝ) : ℂ) * conj (x : ℂ) with hz
    have hzn : ‖z‖ = 1 - t := by
      rw [hz, norm_mul, Complex.norm_conj, norm_ucirc, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by linarith)]
    have hzb : z ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hzn]; linarith
    have hvn : ∀ y : UCirc, ‖(y : ℂ) * z‖ < 1 := by
      intro y; rw [norm_mul, norm_ucirc, one_mul, hzn]; linarith
    have hne : ∀ y : UCirc, 1 - (y : ℂ) * z ≠ 0 := by
      intro y h
      have := hvn y
      rw [← sub_eq_zero.1 h] at this
      simp at this
    have hcont : Continuous fun y : UCirc => (1 - (y : ℂ) * z)⁻¹ :=
      Continuous.inv₀ (by fun_prop) hne
    have hint : Integrable (fun y : UCirc => (1 - (y : ℂ) * z)⁻¹) μ := integrable_of_cont μ hcont
    have hintre : Integrable (fun y : UCirc => ((1 - (y : ℂ) * z)⁻¹).re) μ := hint.re
    have h1 : (g z).re = ∫ y : UCirc, ((1 - (y : ℂ) * z)⁻¹).re ∂μ := by
      rw [eq_integral hg μ hm hzb]
      exact (integral_re hint).symm
    have h2 : ∫ y : UCirc, ({x} : Set UCirc).indicator (fun _ => t⁻¹) y ∂μ
        ≤ ∫ y : UCirc, ((1 - (y : ℂ) * z)⁻¹).re ∂μ := by
      refine integral_mono ((integrable_const _).indicator (measurableSet_singleton x)) hintre ?_
      intro y
      by_cases hy : y = x
      · subst hy
        have h3 : (1 : ℂ) - (y : ℂ) * z = (t : ℂ) := by
          have : (y : ℂ) * conj (y : ℂ) = 1 := by
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; simp
          rw [hz]; push_cast
          linear_combination (t - 1 : ℂ) * this
        simp only [mem_singleton_iff, indicator_of_mem, h3]
        rw [← Complex.ofReal_inv, Complex.ofReal_re]
      · simp only [mem_singleton_iff, hy, not_false_eq_true, indicator_of_notMem]
        have := half_le_re (inv_mul_cancel₀ (hne y)) (hvn y)
        linarith
    rw [integral_indicator_const _ (measurableSet_singleton x), ← h1, smul_eq_mul] at h2
    have h4 := (h2.trans (Complex.re_le_norm _)).trans (hK z hzb)
    rwa [← div_eq_mul_inv, div_le_iff₀ ht0] at h4
  have h5 := key (μ.real {x} / (2 * (K + 1))) (by positivity) (by
    rw [div_lt_one (by positivity)]; linarith)
  have h6 : K * (μ.real {x} / (2 * (K + 1))) < μ.real {x} := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

/-- If `|k'| < 1` at every point, then `z k(z)` stays away from the unit circle. -/
lemma norm_mul_le_of_lt {k : ℂ → ℂ} (hk : DifferentiableOn ℂ k (ball 0 1)) (h0 : k 0 = 0)
    (h1 : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv k z‖ < 1) :
    ∃ q : ℝ, q < 1 ∧ ∀ z ∈ ball (0 : ℂ) 1, ‖z * k z‖ ≤ q := by
  have hsub : closedBall (0 : ℂ) (1 / 2) ⊆ ball 0 1 := closedBall_subset_ball (by norm_num)
  have hc : ContinuousOn (fun z => ‖deriv k z‖) (closedBall 0 (1 / 2)) :=
    ((hk.deriv isOpen_ball).continuousOn.mono hsub).norm
  obtain ⟨w, hw, hmax⟩ := (isCompact_closedBall (0 : ℂ) (1 / 2)).exists_isMaxOn
    ⟨0, mem_closedBall_self (by norm_num)⟩ hc
  set M := ‖deriv k w‖ with hM
  have hM1 : M < 1 := h1 w (hsub hw)
  have hM0 : 0 ≤ M := norm_nonneg _
  refine ⟨(1 + M) / 2, by linarith, fun z hz => ?_⟩
  have hz1 : ‖z‖ < 1 := by simpa using hz
  have hz2n : ‖z / 2‖ = ‖z‖ / 2 := by simp
  have hz2 : z / 2 ∈ closedBall (0 : ℂ) (1 / 2) := by
    rw [mem_closedBall_zero_iff, hz2n]; linarith
  have e1 : ‖k (z / 2) - k 0‖ ≤ M * ‖z / 2 - 0‖ :=
    (convex_closedBall (0 : ℂ) (1 / 2)).norm_image_sub_le_of_norm_deriv_le
      (fun v hv => hk.differentiableAt (ball_nhds (hsub hv))) (fun v hv => hmax hv)
      (mem_closedBall_self (by norm_num)) hz2
  have e2 : ‖k z - k (z / 2)‖ ≤ 1 * ‖z - z / 2‖ :=
    (convex_ball (0 : ℂ) 1).norm_image_sub_le_of_norm_deriv_le
      (fun v hv => hk.differentiableAt (ball_nhds hv)) (fun v hv => (h1 v hv).le) (hsub hz2) hz
  have e3 : z - z / 2 = z / 2 := by ring
  rw [h0, sub_zero, sub_zero, hz2n] at e1
  rw [e3, hz2n, one_mul] at e2
  have e4 := norm_add_le (k z - k (z / 2)) (k (z / 2))
  rw [sub_add_cancel] at e4
  have e5 : ‖k z‖ ≤ (1 + M) / 2 := by nlinarith [norm_nonneg z]
  rw [norm_mul]
  nlinarith [norm_nonneg z, norm_nonneg (k z)]

/-- **Equality.** For `f ∈ 𝒰` with `a₂ = 0` and any single `n ≥ 1`, the determinant has modulus `1`
if and only if `f(z) = z / (1 - c z²)` in the disk, for some `c` with `|c| = 1`. -/
theorem norm_hankel_eq_one_iff {f : ℂ → ℂ} (hf : IsClassU f) (h2 : taylorCoeff f 2 = 0)
    {n : ℕ} (hn : 1 ≤ n) :
    ‖taylorCoeff f n * taylorCoeff f (n + 2) - taylorCoeff f (n + 1) ^ 2‖ = 1 ↔
      ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ z ∈ ball (0 : ℂ) 1, f z = z / (1 - c * z ^ 2) := by
  constructor
  · intro heq
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    obtain ⟨k, hkd, hk0, hk1, hk⟩ := hf.representation h2
    have hgd := dslope_diff hf.differentiableOn
    obtain ⟨μ, hμ, hm⟩ := exists_measure hgd (by rw [dslope_same, hf.deriv_zero])
      (fun z hz => (hf.half_lt_re h2 z hz).le)
    have hm' : ∀ k, moment μ k = taylorCoeff f (k + 1) := fun k => by
      rw [hm, taylorCoeff_dslope (analyticAt_zero hf.differentiableOn)]
    obtain ⟨x, hx⟩ := exists_atom_of_eq μ (by rw [hm', h2]) m (by simpa only [hm'] using heq)
    by_cases hlt : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv k z‖ < 1
    · exfalso
      obtain ⟨q, hq, hkq⟩ := norm_mul_le_of_lt hkd hk0 hlt
      refine atom_unbounded hgd μ hm hx (K := (1 - q)⁻¹) fun z hz => ?_
      have h3 : 1 - q ≤ ‖1 - z * k z‖ := by
        have := norm_sub_norm_le (1 : ℂ) (z * k z)
        rw [norm_one] at this
        linarith [hkq z hz]
      have h4 := congrArg norm (hk z hz)
      rw [norm_mul, norm_one] at h4
      rw [eq_inv_of_mul_eq_one_left h4]
      exact inv_anti₀ (by linarith) h3
    · push Not at hlt
      obtain ⟨w, hw, hw1⟩ := hlt
      have hw2 : ‖deriv k w‖ = 1 := le_antisymm (hk1 w hw) hw1
      have hconst : EqOn (deriv k) (Function.const ℂ (deriv k w)) (ball 0 1) :=
        Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball (0 : ℂ) 1).isPreconnected
          isOpen_ball (hkd.deriv isOpen_ball) hw (fun z hz => by
            simp only [mem_ofPred_eq, Function.comp_apply, hw2]; exact hk1 z hz)
      refine ⟨deriv k w, hw2, fun z hz => ?_⟩
      have h5 : ∀ v ∈ ball (0 : ℂ) 1,
          HasDerivWithinAt (fun v => k v - deriv k w * v) 0 (ball 0 1) v := by
        intro v hv
        have h6 := (hkd.differentiableAt (ball_nhds hv)).hasDerivAt.sub
          ((hasDerivAt_id v).const_mul (deriv k w))
        have h7 : deriv k v - deriv k w * 1 = 0 := by
          rw [hconst hv]; simp
        rw [h7] at h6
        exact h6.hasDerivWithinAt
      have h8 := (convex_ball (0 : ℂ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
        (C := 0) h5 (fun v _ => by simp) zero_mem hz
      have h9 : k z = deriv k w * z := by
        rw [zero_mul] at h8
        have := norm_le_zero_iff.1 h8
        simp only [hk0, mul_zero, sub_zero] at this
        exact sub_eq_zero.1 this
      have h10 := hk z hz
      rw [h9] at h10
      have h11 : (1 : ℂ) - deriv k w * z ^ 2 ≠ 0 := (one_sub_ne hw2.le hz).2
      rw [mul_dslope hf.map_zero z, eq_div_iff h11]
      linear_combination z * h10
  · rintro ⟨c, hc, hfc⟩
    have h3 : f =ᶠ[𝓝 0] extremal c := by
      filter_upwards [ball_nhds zero_mem] with z hz
      exact hfc z hz
    have h4 : ∀ j, taylorCoeff f j = taylorCoeff (extremal c) j := fun j => by
      rw [taylorCoeff, taylorCoeff, h3.iteratedDeriv_eq]
    simp only [h4]
    rw [hankel_extremal hc.le n hn]
    simp [hc]

end HankelClassU

#print axioms HankelClassU.obradovicTuneskiHankelConjecture
#print axioms HankelClassU.norm_hankel_le_one
#print axioms HankelClassU.extremal_one_sharp
#print axioms HankelClassU.norm_hankel_le_of_re
#print axioms HankelClassU.norm_hankel_eq_one_iff
#print axioms HankelClassU.isClassU_iff_weak
#print axioms HankelClassU.IsClassU.tendsto_quotient
