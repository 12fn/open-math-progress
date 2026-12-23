import Mathlib

/-!
# Two dice with different numbers of sides

Roll a die with `q` sides (faces `0, …, q - 1`, any probabilities) again and again and read the
results as the base-`q` digits of a real number in `[0, 1]`. The law of this number is the measure
`D.dist` of the die `D`. This file compares the measures of two dice with `q` and `q'` sides.
The question is from D. T. Pfeffer, J. D. Smith, W. Severa, arXiv 2309.07366 (Question 5.1).

* `Statements.SingularOfIrrational`: if `log q / log q'` is irrational and no die is degenerate,
  the measures are mutually singular, unless both dice are fair.
* `Statements.Dichotomy`: for all dice, the measures are equal or mutually singular.
* `Statements.Criterion`: dice with `r ^ a` and `r ^ b` sides, `a` and `b` coprime, have the same
  measure if and only if both are made of rolls of one `r`-sided die.
* `Statements.EqualCases`: the full list of the equal cases.
* `Statements.Example`: a 16-sided die with the possible faces `0, 1, 4, 5` and a 4-sided die with
  the same measure.

The definitions and the statements come first; the proofs follow. The theorems are at the end.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace TwoDice

/-! ## Definitions -/

/-- A die with `q` sides: a probability vector `p 0, …, p (q-1)`. Zeros are allowed. -/
structure Die (q : ℕ) where
  /-- the probability of each face -/
  p : Fin q → ℝ
  nonneg : ∀ j, 0 ≤ p j
  sum_eq_one : ∑ j, p j = 1

/-- The number with the base-`q` digits `x 0, x 1, …` after the point:
`∑ x i / q ^ (i + 1)`. -/
noncomputable def value {q : ℕ} (x : ℕ → Fin q) : ℝ :=
  ∑' i : ℕ, (x i : ℝ) * ((q : ℝ) ^ (i + 1))⁻¹

namespace Die

variable {q : ℕ}

/-- All faces have the same probability. -/
def IsFair (D : Die q) : Prop := ∀ j, D.p j = 1 / q

/-- One face has probability `1`. -/
def IsDegenerate (D : Die q) : Prop := ∃ j, D.p j = 1

/-- The law of one roll, a measure on the set of faces. -/
noncomputable def roll (D : Die q) : Measure (Fin q) :=
  ∑ j, ENNReal.ofReal (D.p j) • Measure.dirac j

instance (D : Die q) : IsProbabilityMeasure D.roll := by
  constructor
  simp only [roll, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, measure_univ,
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => D.nonneg j), D.sum_eq_one, ENNReal.ofReal_one]

/-- The law of an infinite sequence of independent rolls: the product measure. -/
noncomputable def rolls (D : Die q) : Measure (ℕ → Fin q) :=
  Measure.infinitePi fun _ => D.roll

instance (D : Die q) : IsProbabilityMeasure D.rolls := by unfold rolls; infer_instance

/-- The measure `μ` of the die: the law of `∑ x i / q ^ (i + 1)` for independent rolls `x i`. -/
noncomputable def dist (D : Die q) : Measure ℝ := D.rolls.map value

end Die

/-- A die has at least one side. -/
lemma Die.pos {q : ℕ} (D : Die q) : 0 < q := by
  rcases Nat.eq_zero_or_pos q with h | h
  · subst h; have := D.sum_eq_one; simp at this
  · exact h

/-- `D` is the die made of `a` independent rolls of the `r`-sided die `s`: it has `q = r ^ a` sides
and the probability of the face `j` is the product of the probabilities `s.p d` over the `a`
base-`r` digits `d = j / r ^ i % r`, `i < a`, of `j`. -/
def IsPower {r q : ℕ} (s : Die r) (a : ℕ) (D : Die q) : Prop :=
  q = r ^ a ∧ ∀ j : Fin q, D.p j = ∏ i : Fin a, s.p ⟨j / r ^ (i : ℕ) % r, Nat.mod_lt _ s.pos⟩

/-- The four-sided die `(1/3, 2/3, 0, 0)`. -/
noncomputable def four : Die 4 where
  p := ![1/3, 2/3, 0, 0]
  nonneg j := by fin_cases j <;> norm_num
  sum_eq_one := by norm_num [Fin.sum_univ_succ]

/-- The sixteen-sided die with the faces `0, 1, 4, 5` of probability `1/9, 2/9, 2/9, 4/9`. -/
noncomputable def sixteen : Die 16 where
  p := ![1/9, 2/9, 0, 0, 2/9, 4/9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  nonneg j := by fin_cases j <;> norm_num
  sum_eq_one := by norm_num [Fin.sum_univ_succ]

/-! ## Statements -/

namespace Statements

/-- **Target 1.** `log q / log q'` irrational, both dice non-degenerate: the measures are mutually
singular unless both dice are fair. -/
def SingularOfIrrational : Prop :=
  ∀ (q q' : ℕ) (D : Die q) (D' : Die q'), 2 ≤ q → 2 ≤ q' →
    Irrational (Real.log q / Real.log q') → ¬ D.IsDegenerate → ¬ D'.IsDegenerate →
    ¬ (D.IsFair ∧ D'.IsFair) → D.dist ⟂ₘ D'.dist

/-- **Target 2.** The measures of any two dice are equal or mutually singular. -/
def Dichotomy : Prop :=
  ∀ (q q' : ℕ) (D : Die q) (D' : Die q'), 2 ≤ q → 2 ≤ q' →
    D.dist = D'.dist ∨ D.dist ⟂ₘ D'.dist

/-- **Target 3, the criterion.** For coprime `a`, `b`: dice with `r ^ a` and `r ^ b` sides have the
same measure if and only if some `r`-sided die `s` gives both of them, by `a` rolls and by `b`
rolls. (Without "coprime" this is false: `Statements.CriterionNeedsCoprime`.) -/
def Criterion : Prop :=
  ∀ (r a b : ℕ) (D : Die (r ^ a)) (D' : Die (r ^ b)), 2 ≤ r → 1 ≤ a → 1 ≤ b → Nat.Coprime a b →
    (D.dist = D'.dist ↔ ∃ s : Die r, IsPower s a D ∧ IsPower s b D')

/-- For `r = 2`, `a = b = 2` the criterion fails: a four-sided die has the same measure as itself,
but it need not be two rolls of a coin. -/
def CriterionNeedsCoprime : Prop :=
  ∃ D : Die (2 ^ 2), ¬ ∃ s : Die 2, IsPower s 2 D ∧ IsPower s 2 D

/-- **Target 3, the full list.** The measures are equal exactly if
1. both dice are fair, or
2. both dice are degenerate, on faces `j`, `k` with `j / (q - 1) = k / (q' - 1)`, or
3. `q = r ^ a`, `q' = r ^ b`, and the dice are `a` and `b` rolls of one `r`-sided die. -/
def EqualCases : Prop :=
  ∀ (q q' : ℕ) (D : Die q) (D' : Die q'), 2 ≤ q → 2 ≤ q' →
    (D.dist = D'.dist ↔
      (D.IsFair ∧ D'.IsFair) ∨
      (∃ (j : Fin q) (k : Fin q'), D.p j = 1 ∧ D'.p k = 1 ∧
        (j : ℝ) / (q - 1) = (k : ℝ) / (q' - 1)) ∨
      (∃ (r a b : ℕ) (s : Die r), 2 ≤ r ∧ 1 ≤ a ∧ 1 ≤ b ∧ IsPower s a D ∧ IsPower s b D'))

/-- If `log q / log q'` is irrational, only the cases 1 and 2 of `EqualCases` occur. -/
def EqualCasesIrrational : Prop :=
  ∀ (q q' : ℕ) (D : Die q) (D' : Die q'), 2 ≤ q → 2 ≤ q' →
    Irrational (Real.log q / Real.log q') →
    (D.dist = D'.dist ↔
      (D.IsFair ∧ D'.IsFair) ∨
      (∃ (j : Fin q) (k : Fin q'), D.p j = 1 ∧ D'.p k = 1 ∧
        (j : ℝ) / (q - 1) = (k : ℝ) / (q' - 1)))

/-- **Target 4.** The 16-sided die `sixteen` has exactly the possible faces `0, 1, 4, 5`, and it has
the same measure as the four-sided die `four`. -/
def Example : Prop :=
  (∀ j : Fin 16, sixteen.p j ≠ 0 ↔ j ∈ ({0, 1, 4, 5} : Finset (Fin 16))) ∧
    sixteen.dist = four.dist

end Statements

/-! ## Proofs -/

/-! ### Basic facts on `value` -/

variable {q : ℕ}

lemma value_eq (x : ℕ → Fin q) : value x = Real.ofDigits x := rfl

@[fun_prop]
lemma measurable_value : Measurable (value (q := q)) :=
  (Real.continuous_ofDigits (b := q)).measurable

lemma value_nonneg (x : ℕ → Fin q) : 0 ≤ value x := Real.ofDigits_nonneg x
lemma value_le_one (x : ℕ → Fin q) : value x ≤ 1 := Real.ofDigits_le_one x

/-- Deleting the first digit. -/
def shift (x : ℕ → Fin q) : ℕ → Fin q := fun i => x (i + 1)

@[fun_prop]
lemma measurable_shift : Measurable (shift (q := q)) := by unfold shift; fun_prop

lemma value_shift (x : ℕ → Fin q) : value x = ((x 0 : ℝ) + value (shift x)) / q := by
  have h := Real.ofDigits_eq_sum_add_ofDigits x 1
  simp only [Finset.range_one, Finset.sum_singleton, Real.ofDigitsTerm, zero_add, pow_one] at h
  rw [value_eq, h, value_eq]
  unfold shift
  ring

namespace Die

variable (D : Die q)

instance : IsProbabilityMeasure D.dist :=
  Measure.isProbabilityMeasure_map measurable_value.aemeasurable

lemma le_one (j : Fin q) : D.p j ≤ 1 := by
  rw [← D.sum_eq_one]
  exact Finset.single_le_sum (fun i _ => D.nonneg i) (Finset.mem_univ j)

lemma roll_singleton (j : Fin q) : D.roll {j} = ENNReal.ofReal (D.p j) := by
  classical
  simp only [roll, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb; simp [hb]
  · simp

/-- The sigma-algebra of the first `m` digits. -/
abbrev firstDigits (q m : ℕ) : MeasurableSpace (ℕ → Fin q) :=
  ⨆ i ∈ Set.Iio m, MeasurableSpace.comap (fun x : ℕ → Fin q => x i) ⊤

lemma shift_iterate (m : ℕ) (x : ℕ → Fin q) : shift^[m] x = fun i => x (i + m) := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply, ih]; funext i; simp [shift, add_assoc]

lemma map_shift_iterate (m : ℕ) : D.rolls.map (shift^[m]) = D.rolls := by
  have := Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => D.roll)
    (f := fun i : ℕ => i + m) (fun a b h => by simpa using h)
  have h2 : (shift^[m] : (ℕ → Fin q) → ℕ → Fin q) = fun x i => x (i + m) := by
    funext x; rw [shift_iterate]
  rw [h2]; exact this

lemma indep_first_shift (m : ℕ) :
    Indep (firstDigits q m) (MeasurableSpace.comap (shift^[m]) inferInstance) D.rolls := by
  have hi : iIndepFun (fun (i : ℕ) (x : ℕ → Fin q) => x i) D.rolls :=
    iIndepFun_infinitePi (P := fun _ : ℕ => D.roll) (X := fun _ x => x) (fun _ => measurable_id)
  have h := indep_iSup_of_disjoint (m := fun i : ℕ => MeasurableSpace.comap
    (fun x : ℕ → Fin q => x i) ⊤) (μ := D.rolls)
    (fun i => (measurable_pi_apply i).comap_le) hi (S := Set.Iio m) (T := Set.Ici m)
    (Set.disjoint_left.2 fun a h1 h2 => absurd (Set.mem_Iio.1 h1) (not_lt.2 h2))
  refine indep_of_indep_of_le_right h ?_
  rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
  refine iSup_le fun i => ?_
  rw [MeasurableSpace.comap_comp]
  have h2 : ((fun x : ℕ → Fin q => x i) ∘ shift^[m]) = fun x => x (i + m) := by
    funext x; simp [shift_iterate]
  rw [h2]
  exact le_iSup₂_of_le (f := fun i (_ : i ∈ Set.Ici m) => MeasurableSpace.comap
    (fun x : ℕ → Fin q => x i) ⊤) (i + m) (Set.mem_Ici.2 (by omega)) le_rfl

lemma firstDigits_le (m : ℕ) : firstDigits q m ≤ MeasurableSpace.pi :=
  iSup₂_le fun i _ => (measurable_pi_apply i).comap_le

/-- The filtration of the digits. -/
def digitFiltration (q : ℕ) :
    Filtration ℕ (MeasurableSpace.pi : MeasurableSpace (ℕ → Fin q)) where
  seq := firstDigits q
  mono' _ _ h := biSup_mono fun _ hi => lt_of_lt_of_le hi h
  le' := firstDigits_le

lemma iSup_digitFiltration : ⨆ n, digitFiltration q n = MeasurableSpace.pi := by
  refine le_antisymm (iSup_le firstDigits_le) ?_
  refine iSup_le fun i => ?_
  refine le_trans ?_ (le_iSup _ (i + 1))
  exact le_iSup₂_of_le (f := fun i (_ : i ∈ Set.Iio _) => MeasurableSpace.comap
    (fun x : ℕ → Fin q => x i) ⊤) i (Set.mem_Iio.2 (by omega)) le_rfl

/-- **Lemma 1 (mixing).** Let `Y` be a function of the rolls, and let `T` be a map such that
`T ∘ Y` is `Y` after deleting the first roll. If `ν ≪ law of Y` then `T^m` maps `ν` to nearly the
law of `Y`, uniformly over all sets, for all large `m`. -/
theorem mixing {E : Type*} [MeasurableSpace E] {Y : (ℕ → Fin q) → E} (hY : Measurable Y)
    {T : E → E} (hT : Measurable T) (hTY : ∀ x, T (Y x) = Y (shift x))
    {ν : Measure E} [IsProbabilityMeasure ν] (hν : ν ≪ D.rolls.map Y) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ m ≥ M, ∀ A, MeasurableSet A →
      |ν.real (T^[m] ⁻¹' A) - (D.rolls.map Y).real A| ≤ ε := by
  set P := D.rolls with hP
  set σ := P.map Y with hσ
  have : IsProbabilityMeasure σ := Measure.isProbabilityMeasure_map hY.aemeasurable
  set f : (ℕ → Fin q) → ℝ := fun x => (ν.rnDeriv σ (Y x)).toReal with hf
  have hfm : Measurable f := ((Measure.measurable_rnDeriv ν σ).comp hY).ennreal_toReal
  have hfi : Integrable f P :=
    (Measure.integrable_toReal_rnDeriv (μ := ν) (ν := σ)).comp_measurable hY
  have hνf : ∀ B, MeasurableSet B → ν.real B = ∫ x in Y ⁻¹' B, f x ∂P := by
    intro B hB
    rw [← Measure.setIntegral_toReal_rnDeriv hν B, hσ, setIntegral_map hB]
    · exact (Measure.measurable_rnDeriv ν _).ennreal_toReal.aestronglyMeasurable
    · exact hY.aemeasurable
  have hlim := hfi.tendsto_eLpNorm_condExp (ℱ := digitFiltration q)
    (by rw [iSup_digitFiltration]; exact hfm.stronglyMeasurable)
  have hev := hlim.eventually (ge_mem_nhds (ENNReal.ofReal_pos.2 hε))
  obtain ⟨M, hM⟩ := eventually_atTop.1 hev
  refine ⟨M, fun m hm A hA => ?_⟩
  set g : (ℕ → Fin q) → ℝ := P[f | digitFiltration q m] with hg
  have hgi : Integrable g P := integrable_condExp
  have hTm : ∀ (k : ℕ) (x : ℕ → Fin q), T^[k] (Y x) = Y (shift^[k] x) := by
    intro k
    induction k with
    | zero => intro x; rfl
    | succ k ih => intro x; rw [Function.iterate_succ_apply, hTY, ih, Function.iterate_succ_apply]
  set C : Set (ℕ → Fin q) := shift^[m] ⁻¹' (Y ⁻¹' A) with hC
  have hsm : Measurable (shift^[m] : (ℕ → Fin q) → ℕ → Fin q) := measurable_shift.iterate m
  have hCm : MeasurableSet C := hsm (hY hA)
  have hYC : Y ⁻¹' (T^[m] ⁻¹' A) = C := by
    ext x; simp only [Set.mem_preimage, hC, hTm]
  have hPC : P.real C = σ.real A := by
    rw [hC, ← map_measureReal_apply hsm (hY hA), hP, D.map_shift_iterate m, hσ,
      map_measureReal_apply hY hA]
  have hgint : ∫ x, g x ∂P = 1 := by
    rw [hg, integral_condExp]
    have := hνf Set.univ MeasurableSet.univ
    simpa using this.symm
  have hind : IndepFun g (C.indicator fun _ => (1 : ℝ)) P := by
    rw [IndepFun_iff_Indep]
    refine indep_of_indep_of_le_left (indep_of_indep_of_le_right (D.indep_first_shift m) ?_) ?_
    · have : Measurable[MeasurableSpace.comap (shift^[m] : (ℕ → Fin q) → ℕ → Fin q) inferInstance]
          (C.indicator fun _ => (1 : ℝ)) :=
        (measurable_const).indicator ⟨_, hY hA, rfl⟩
      exact this.comap_le
    · have : StronglyMeasurable[digitFiltration q m] g := stronglyMeasurable_condExp
      exact this.measurable.comap_le
  have hgC : ∫ x in C, g x ∂P = σ.real A := by
    have h1 := hind.integral_fun_mul_eq_mul_integral hgi.aestronglyMeasurable
      ((measurable_const.indicator hCm).aestronglyMeasurable)
    rw [hgint, one_mul, integral_indicator_const _ hCm, smul_eq_mul, mul_one, hPC] at h1
    rw [← h1, ← integral_indicator hCm]
    congr 1
    funext x
    by_cases hx : x ∈ C <;> simp [hx]
  rw [hνf _ (hT.iterate m hA), hYC, ← hgC, ← integral_sub hfi.integrableOn hgi.integrableOn]
  have hd : Integrable (fun x => f x - g x) P := hfi.sub hgi
  calc |∫ x in C, (f x - g x) ∂P| ≤ ∫ x in C, |f x - g x| ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ x, |f x - g x| ∂P :=
      setIntegral_le_integral hd.abs (Eventually.of_forall fun x => abs_nonneg _)
    _ ≤ ε := by
      have h1 := hM m hm
      rw [eLpNorm_one_eq_lintegral_enorm] at h1
      have h2 : ∫ x, |f x - g x| ∂P = (∫⁻ x, ‖(g - f) x‖ₑ ∂P).toReal := by
        rw [← integral_norm_eq_lintegral_enorm (hgi.sub hfi).aestronglyMeasurable]
        congr 1; funext x
        rw [Pi.sub_apply, Real.norm_eq_abs, abs_sub_comm]
      rw [h2]
      exact ENNReal.toReal_le_of_le_ofReal hε.le h1

/-! ### Self-similarity -/

/-- The joint law of the first roll and the rest. -/
lemma rolls_first_and (j : Fin q) {B : Set (ℕ → Fin q)} (hB : MeasurableSet B) :
    D.rolls {x | x 0 = j ∧ shift x ∈ B} = ENNReal.ofReal (D.p j) * D.rolls B := by
  have h := (Indep_iff _ _ _).1 (D.indep_first_shift 1) {x | x 0 = j} (shift^[1] ⁻¹' B)
    (le_iSup₂_of_le (f := fun i (_ : i ∈ Set.Iio 1) => MeasurableSpace.comap
      (fun x : ℕ → Fin q => x i) ⊤) 0 (Set.mem_Iio.2 one_pos) le_rfl _
        ⟨{j}, trivial, rfl⟩) ⟨B, hB, rfl⟩
  rw [← Measure.map_apply (measurable_shift.iterate 1) hB, D.map_shift_iterate 1] at h
  have h0 : D.rolls {x | x 0 = j} = ENNReal.ofReal (D.p j) := by
    rw [← D.roll_singleton j, ← Measure.infinitePi_map_eval (fun _ : ℕ => D.roll) 0,
      Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton j)]
    rfl
  rw [h0] at h
  exact h

/-- **Self-similarity:** `μ` is the mixture of its copies scaled into the `q` intervals
`[j/q, (j+1)/q]`. -/
theorem dist_apply {A : Set ℝ} (hA : MeasurableSet A) :
    D.dist A = ∑ j : Fin q, ENNReal.ofReal (D.p j) * D.dist {y | ((j : ℝ) + y) / q ∈ A} := by
  have hm : ∀ j : Fin q, MeasurableSet {y : ℝ | ((j : ℝ) + y) / q ∈ A} := fun j =>
    (by fun_prop : Measurable fun y : ℝ => ((j : ℝ) + y) / q) hA
  rw [dist, Measure.map_apply measurable_value hA]
  have hu : value ⁻¹' A = ⋃ j ∈ (Finset.univ : Finset (Fin q)),
      {x : ℕ → Fin q | x 0 = j ∧ shift x ∈ value ⁻¹' {y | ((j : ℝ) + y) / q ∈ A}} := by
    ext x
    simp [value_shift x]
  rw [hu, measure_biUnion_finset]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [D.rolls_first_and j (measurable_value (hm j)), Measure.map_apply measurable_value (hm j)]
  · intro i _ j _ hij
    refine Set.disjoint_left.2 ?_
    rintro x ⟨h1, _⟩ ⟨h2, _⟩
    exact hij (h1.symm.trans h2)
  · intro j _
    exact (measurable_pi_apply 0 (measurableSet_singleton j)).inter
      (measurable_shift (measurable_value (hm j)))

lemma dist_eq : D.dist = ∑ j : Fin q, ENNReal.ofReal (D.p j) •
    D.dist.map (fun y => ((j : ℝ) + y) / q) := by
  ext A hA
  rw [D.dist_apply hA, Measure.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Measure.smul_apply, Measure.map_apply (by fun_prop) hA]
  rfl

lemma dist_compl_Icc : D.dist (Set.Icc 0 1)ᶜ = 0 := by
  rw [dist, Measure.map_apply measurable_value measurableSet_Icc.compl]
  convert measure_empty (μ := D.rolls)
  ext x
  simp [value_nonneg, value_le_one]

lemma ae_mem_Icc : ∀ᵐ y ∂D.dist, y ∈ Set.Icc (0 : ℝ) 1 := D.dist_compl_Icc

/-! ### The Fourier transform -/

/-- The characteristic function of one roll. -/
noncomputable def phi (t : ℝ) : ℂ := ∑ j : Fin q, (D.p j : ℂ) * Complex.exp (t * j * Complex.I)

lemma norm_phi_le_one (t : ℝ) : ‖D.phi t‖ ≤ 1 := by
  refine (norm_sum_le _ _).trans ?_
  rw [← D.sum_eq_one]
  refine Finset.sum_le_sum fun j _ => ?_
  have : ((t : ℂ) * (j : ℕ) * Complex.I) = ((t * (j : ℕ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [norm_mul, this, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (D.nonneg j)]

theorem charFun_step (t : ℝ) :
    charFun D.dist t = D.phi (t / q) * charFun D.dist (t / q) := by
  conv_lhs => rw [D.dist_eq]
  rw [charFun_apply_real, integral_finsetSum_measure]
  · rw [phi, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_smul_measure, integral_map (by fun_prop) (by fun_prop),
      ENNReal.toReal_ofReal (D.nonneg j), charFun_apply_real, mul_assoc,
      ← integral_const_mul, Complex.real_smul]
    congr 2
    funext y
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  · intro j _
    refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
    have : IsProbabilityMeasure (D.dist.map (fun y => ((j : ℝ) + y) / q)) :=
      Measure.isProbabilityMeasure_map (by fun_prop)
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (Eventually.of_forall fun y => ?_)
    rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]

lemma norm_charFun_le_div (t : ℝ) (m : ℕ) :
    ‖charFun D.dist t‖ ≤ ‖charFun D.dist (t / (q : ℝ) ^ m)‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    refine ih.trans ?_
    rw [D.charFun_step, norm_mul, pow_succ, ← div_div]
    exact mul_le_of_le_one_left (norm_nonneg _) (D.norm_phi_le_one _)

end Die

/-! ### Measures on the circle -/

/-- A finite measure on the circle is determined by its Fourier coefficients. -/
lemma ext_fourier {P P' : Measure UnitAddCircle} [IsFiniteMeasure P] [IsFiniteMeasure P']
    (h : ∀ n : ℤ, ∫ y, fourier n y ∂P = ∫ y, fourier n y ∂P') : P = P' := by
  have key : ∀ g ∈ Submodule.span ℂ (Set.range (@fourier 1)),
      ∫ y, g y ∂P = ∫ y, g y ∂P' := by
    intro g hg
    have hint : ∀ (R : Measure UnitAddCircle) [IsFiniteMeasure R] (f : C(UnitAddCircle, ℂ)),
        Integrable f R := fun R _ f =>
      (BoundedContinuousFunction.mkOfCompact f).integrable R
    induction hg using Submodule.span_induction with
    | mem x hx => obtain ⟨n, rfl⟩ := hx; exact h n
    | zero => simp
    | add x y _ _ hx hy =>
      simp only [ContinuousMap.add_apply]
      rw [integral_add (hint P x) (hint P y), integral_add (hint P' x) (hint P' y), hx, hy]
    | smul a x _ hx =>
      simp only [ContinuousMap.smul_apply, integral_smul, hx]
  refine ext_of_forall_mem_subalgebra_integral_eq_of_pseudoEMetric_complete_countable (𝕜 := ℂ)
    (A := (fourierSubalgebra (T := 1)).comap
      (BoundedContinuousFunction.toContinuousMapStarₐ ℂ)) ?_ ?_
  · intro x y hxy
    obtain ⟨f, ⟨g, hg, rfl⟩, hf⟩ := fourierSubalgebra_separatesPoints (T := 1) hxy
    exact ⟨g, ⟨g, ⟨BoundedContinuousFunction.mkOfCompact g, hg, by ext; rfl⟩, rfl⟩, hf⟩
  · intro g hg
    refine key (g.toContinuousMap) ?_
    rw [← fourierSubalgebra_coe]
    exact hg

/-- If two probability measures are not mutually singular, some probability measure is absolutely
continuous with respect to both. -/
lemma exists_common {E : Type*} [MeasurableSpace E] {μ μ' : Measure E} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure μ'] (h : ¬ μ ⟂ₘ μ') :
    ∃ ν : Measure E, IsProbabilityMeasure ν ∧ ν ≪ μ ∧ ν ≪ μ' := by
  set ν₀ := μ'.withDensity (μ.rnDeriv μ') with hν₀
  have h0 : ν₀ ≠ 0 := fun h0 => h ((Measure.withDensity_rnDeriv_eq_zero μ μ').1 h0)
  have hle : ν₀ ≤ μ := Measure.withDensity_rnDeriv_le μ μ'
  have hfin : IsFiniteMeasure ν₀ := ⟨(hle _).trans_lt (measure_lt_top μ _)⟩
  have : NeZero ν₀ := ⟨h0⟩
  refine ⟨(ν₀ Set.univ)⁻¹ • ν₀, inferInstance, ?_, ?_⟩
  · exact (Measure.smul_absolutelyContinuous).trans hle.absolutelyContinuous
  · exact (Measure.smul_absolutelyContinuous).trans (withDensity_absolutelyContinuous _ _)

lemma not_singular_of_close {E : Type*} [MeasurableSpace E] {μ μ' : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] {c : ℝ} (hc : c < 1)
    (h : ∀ A, MeasurableSet A → |μ.real A - μ'.real A| ≤ c) : ¬ μ ⟂ₘ μ' := by
  rintro ⟨A, hA, h1, h2⟩
  have h3 : μ.real A = 0 := by simp [measureReal_def, h1]
  have h4 : μ'.real A = 1 := by
    have := probReal_compl_eq_one_sub (μ := μ') hA
    rw [measureReal_def, h2] at this
    simp at this; linarith
  have := h A hA
  rw [h3, h4] at this
  norm_num at this
  linarith

namespace Die

variable {q q' : ℕ} (D : Die q) (D' : Die q')

/-- The point of the circle `ℝ / ℤ` given by a sequence of digits, multiplied by `k`. -/
noncomputable def circleValue (k : ℕ) (x : ℕ → Fin q) : UnitAddCircle :=
  k • (value x : UnitAddCircle)

@[fun_prop]
lemma measurable_nsmul_circle (k : ℕ) : Measurable (fun y : UnitAddCircle => k • y) :=
  (continuous_nsmul k).measurable

@[fun_prop]
lemma measurable_coe_circle : Measurable (fun y : ℝ => (y : UnitAddCircle)) :=
  AddCircle.measurable_mk'

@[fun_prop]
lemma measurable_circleValue (k : ℕ) : Measurable (circleValue (q := q) k) := by
  unfold circleValue
  exact (measurable_nsmul_circle k).comp (measurable_coe_circle.comp measurable_value)

lemma smul_circleValue (k : ℕ) (x : ℕ → Fin q) :
    q • circleValue k x = circleValue k (shift x) := by
  have hq : (q : ℝ) ≠ 0 := by
    have : 0 < q := Fin.pos (x 0)
    positivity
  have h : q • ((value x : ℝ) : UnitAddCircle) = (value (shift x) : UnitAddCircle) := by
    rw [← AddCircle.coe_nsmul, value_shift x, nsmul_eq_mul, mul_div_cancel₀ _ hq,
      AddCircle.coe_add]
    have : (((x 0 : ℕ) : ℝ) : UnitAddCircle) = 0 := by
      rw [← nsmul_one, AddCircle.coe_nsmul, AddCircle.coe_period, smul_zero]
    rw [this, zero_add]
  unfold circleValue
  rw [smul_comm, h]

/-- The law of `k X` on the circle. -/
noncomputable def circ (k : ℕ) : Measure UnitAddCircle := D.rolls.map (circleValue k)

instance (k : ℕ) : IsProbabilityMeasure (D.circ k) :=
  Measure.isProbabilityMeasure_map (measurable_circleValue k).aemeasurable

lemma circ_eq (k : ℕ) : D.circ k = D.dist.map (fun y : ℝ => k • (y : UnitAddCircle)) := by
  rw [circ, dist, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

lemma map_circ (k l : ℕ) : (D.circ k).map (fun y => l • y) = D.circ (l * k) := by
  rw [circ, circ, Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext x
  simp [circleValue, mul_smul]

lemma nsmul_iterate (q m : ℕ) :
    (fun y : UnitAddCircle => q • y)^[m] = fun y => q ^ m • y := by
  induction m with
  | zero => funext y; simp
  | succ m ih =>
    rw [Function.iterate_succ, ih]; funext y; simp [pow_succ, mul_smul]

theorem mixing_circ (k : ℕ) {ν : Measure UnitAddCircle} [IsProbabilityMeasure ν]
    (hν : ν ≪ D.circ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ m ≥ M, ∀ A, MeasurableSet A →
      |ν.real ((fun y => q ^ m • y) ⁻¹' A) - (D.circ k).real A| ≤ ε := by
  obtain ⟨M, hM⟩ := D.mixing (measurable_circleValue k) (measurable_nsmul_circle q)
    (smul_circleValue k) hν hε
  refine ⟨M, fun m hm A hA => ?_⟩
  have := hM m hm A hA
  rwa [nsmul_iterate] at this

/-- **Corollary.** If `q ^ s = q' ^ t`, the measures on the circle are equal or singular. -/
theorem circ_eq_or_singular {s t : ℕ} (hs : 0 < s) (ht : 0 < t) (h : q ^ s = q' ^ t) (k l : ℕ) :
    D.circ k = D'.circ l ∨ D.circ k ⟂ₘ D'.circ l := by
  by_cases hsing : D.circ k ⟂ₘ D'.circ l
  · exact Or.inr hsing
  left
  obtain ⟨ν, _, h1, h2⟩ := exists_common hsing
  ext A hA
  suffices (D.circ k).real A = (D'.circ l).real A by
    rwa [measureReal_def, measureReal_def,
      ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)] at this
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨M, hM⟩ := D.mixing_circ k h1 (half_pos hε)
  obtain ⟨N, hN⟩ := D'.mixing_circ l h2 (half_pos hε)
  have a := hM (s * (M + N)) (by nlinarith) A hA
  have b := hN (t * (M + N)) (by nlinarith) A hA
  rw [pow_mul, ← h, ← pow_mul] at b
  rw [Real.dist_eq]
  rw [abs_le] at a b ⊢
  constructor <;> linarith [a.1, a.2, b.1, b.2]

/-- **Proposition 2.** If the two measures are not singular, the images of the first one under
multiplication by powers of `q'` become constant. -/
theorem circ_eventually_const (h : ¬ D.circ 1 ⟂ₘ D'.circ 1) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, D.circ (q' ^ n) = D.circ (q' ^ n₀) := by
  obtain ⟨ν, _, h1, h2⟩ := exists_common h
  obtain ⟨m, hm⟩ := D.mixing_circ 1 h1 (show (0 : ℝ) < 1 / 5 by norm_num)
  obtain ⟨n₀, hn₀⟩ := D'.mixing_circ 1 h2 (show (0 : ℝ) < 1 / 5 by norm_num)
  have key : ∀ n ≥ n₀, ∀ A, MeasurableSet A →
      |(D.circ (q' ^ n)).real A - (D'.circ (q ^ m)).real A| ≤ 2 / 5 := by
    intro n hn A hA
    have a := hm m le_rfl _ (measurable_nsmul_circle (q' ^ n) hA)
    have b := hn₀ n hn _ (measurable_nsmul_circle (q ^ m) hA)
    rw [← map_measureReal_apply (by fun_prop) hA, map_circ, mul_one] at a b
    have hc : (fun y : UnitAddCircle => q ^ m • y) ⁻¹' ((fun y => q' ^ n • y) ⁻¹' A)
        = (fun y : UnitAddCircle => q' ^ n • y) ⁻¹' ((fun y => q ^ m • y) ⁻¹' A) := by
      ext y
      change q' ^ n • q ^ m • y ∈ A ↔ q ^ m • q' ^ n • y ∈ A
      rw [smul_comm]
    rw [hc] at a
    rw [abs_le] at a b ⊢
    constructor <;> linarith [a.1, a.2, b.1, b.2]
  refine ⟨n₀, fun n hn => ?_⟩
  refine (circ_eq_or_singular D D one_pos one_pos rfl _ _).resolve_right ?_
  refine not_singular_of_close (c := 4 / 5) (by norm_num) fun A hA => ?_
  have a := key n hn A hA
  have b := key n₀ le_rfl A hA
  rw [abs_le] at a b ⊢
  constructor <;> linarith [a.1, a.2, b.1, b.2]

/-! ### Fourier coefficients -/

lemma integral_fourier_circ (k : ℕ) (n : ℤ) :
    ∫ y, fourier n y ∂(D.circ k) = charFun D.dist (2 * Real.pi * (n * k)) := by
  rw [circ_eq, integral_map (by fun_prop) (by fun_prop), charFun_apply_real]
  congr 1
  funext y
  rw [← AddCircle.coe_nsmul, fourier_coe_apply]
  congr 1
  push_cast
  simp
  ring

/-- `phi` is periodic. -/
lemma phi_add_int (t : ℝ) (n : ℤ) : D.phi (t + 2 * Real.pi * n) = D.phi t := by
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨n * (j : ℕ), ?_⟩
  push_cast
  ring

lemma phi_two_pi_int (n : ℤ) : D.phi (2 * Real.pi * n) = 1 := by
  have := D.phi_add_int 0 n
  rw [zero_add] at this
  rw [this, phi]
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
  exact_mod_cast D.sum_eq_one

lemma exists_two_of_not_degenerate (hD : ¬ D.IsDegenerate) :
    ∃ i j, i ≠ j ∧ 0 < D.p i ∧ 0 < D.p j := by
  have h1 : ∃ i, 0 < D.p i := by
    by_contra h
    push Not at h
    have : ∑ j, D.p j ≤ 0 := Finset.sum_nonpos fun j _ => h j
    linarith [D.sum_eq_one]
  obtain ⟨i, hi⟩ := h1
  by_contra h
  push Not at h
  refine hD ⟨i, ?_⟩
  rw [← D.sum_eq_one, Finset.sum_eq_single i]
  · intro j _ hj
    exact le_antisymm (h i j hj.symm hi) (D.nonneg j)
  · simp

/-- For a non-degenerate die `|phi| < 1` at the angle `2π / (q + 1)`. -/
lemma norm_phi_lt_one (hD : ¬ D.IsDegenerate) : ‖D.phi (2 * Real.pi / (q + 1 : ℕ))‖ < 1 := by
  obtain ⟨i, j, hij, hi, hj⟩ := D.exists_two_of_not_degenerate hD
  set ζ := Complex.exp (2 * Real.pi * Complex.I / (q + 1 : ℕ)) with hζ
  have hprim : IsPrimitiveRoot ζ (q + 1) := Complex.isPrimitiveRoot_exp _ (by omega)
  have hnorm : ∀ k : ℕ, ‖ζ ^ k‖ = 1 := fun k => by
    rw [norm_pow, hprim.norm'_eq_one (by omega), one_pow]
  have hphi : D.phi (2 * Real.pi / (q + 1 : ℕ)) = ∑ k : Fin q, D.p k • ζ ^ (k : ℕ) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.real_smul, hζ, ← Complex.exp_nat_mul]
    congr 2
    push_cast
    ring
  have hne : ζ ^ (i : ℕ) ≠ ζ ^ (j : ℕ) := fun h =>
    hij (Fin.ext (hprim.pow_inj (by omega) (by omega) h))
  have hray : ¬ SameRay ℝ (ζ ^ (i : ℕ)) (ζ ^ (j : ℕ)) :=
    (not_sameRay_iff_of_norm_eq ((hnorm _).trans (hnorm _).symm)).2 hne
  have h2 : ‖D.p i • ζ ^ (i : ℕ) + D.p j • ζ ^ (j : ℕ)‖ < D.p i + D.p j := by
    have h3 : ¬ SameRay ℝ (D.p i • ζ ^ (i : ℕ)) (D.p j • ζ ^ (j : ℕ)) := by
      intro h
      have h' := (h.pos_smul_left (inv_pos.2 hi)).pos_smul_right (inv_pos.2 hj)
      rw [smul_smul, smul_smul, inv_mul_cancel₀ hi.ne', inv_mul_cancel₀ hj.ne', one_smul,
        one_smul] at h'
      exact hray h'
    have := norm_add_lt_of_not_sameRay h3
    rwa [norm_smul, norm_smul, hnorm, hnorm, mul_one, mul_one, Real.norm_of_nonneg hi.le,
      Real.norm_of_nonneg hj.le] at this
  have hsplit : ∀ {M : Type} [AddCommMonoid M] (f : Fin q → M),
      ∑ k, f k = (f i + f j) + ∑ k ∈ (Finset.univ.erase i).erase j, f k := by
    intro M _ f
    rw [add_assoc, Finset.add_sum_erase _ f (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩),
      Finset.add_sum_erase _ f (Finset.mem_univ i)]
  rw [hphi, hsplit, ← D.sum_eq_one, hsplit D.p]
  refine (norm_add_le _ _).trans_lt (add_lt_add_of_lt_of_le h2 ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_smul, hnorm, mul_one, Real.norm_of_nonneg (D.nonneg k)]

/-- **Step 2.** The transform of a non-degenerate die takes arbitrarily small values. -/
lemma exists_charFun_small (hD : ¬ D.IsDegenerate) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ ‖charFun D.dist t‖ < ε := by
  have hq : (0 : ℝ) < q := by exact_mod_cast D.pos
  set c := ‖D.phi (2 * Real.pi / (q + 1 : ℕ))‖ with hc
  have hc1 : c < 1 := D.norm_phi_lt_one hD
  have hstep : ∀ m : ℕ,
      ‖charFun D.dist (2 * Real.pi / (q + 1 : ℕ) * (q ^ 2 : ℝ) ^ m)‖ ≤ c ^ m := by
    intro m
    induction m with
    | zero => simpa using norm_charFun_le_one (μ := D.dist) _
    | succ m ih =>
      have e1 : 2 * Real.pi / (q + 1 : ℕ) * (q ^ 2 : ℝ) ^ (m + 1) / q / q
          = 2 * Real.pi / (q + 1 : ℕ) * (q ^ 2 : ℝ) ^ m := by
        field_simp
        ring
      have hint : ∃ K : ℤ, 2 * Real.pi / (q + 1 : ℕ) * (q ^ 2 : ℝ) ^ m
          = 2 * Real.pi / (q + 1 : ℕ) + 2 * Real.pi * K := by
        have hd : ((q : ℤ) + 1) ∣ (q ^ 2) ^ m - 1 := by
          refine dvd_trans ⟨(q : ℤ) - 1, by ring⟩ (sub_one_dvd_pow_sub_one ((q : ℤ) ^ 2) m)
        obtain ⟨K, hK⟩ := hd
        refine ⟨K, ?_⟩
        have hK' : ((q : ℝ) ^ 2) ^ m = 1 + (q + 1) * K := by
          have : (((q : ℤ) ^ 2) ^ m : ℤ) = 1 + (q + 1) * K := by linarith
          exact_mod_cast this
        rw [hK']
        push_cast
        field_simp
      obtain ⟨K, hK⟩ := hint
      rw [D.charFun_step, norm_mul, D.charFun_step, norm_mul, e1]
      nth_rw 1 [hK]
      rw [D.phi_add_int, ← hc]
      calc _ ≤ 1 * (c * c ^ m) := by
            refine mul_le_mul (D.norm_phi_le_one _) ?_ (by positivity) zero_le_one
            exact mul_le_mul_of_nonneg_left ih (norm_nonneg _)
        _ = c ^ (m + 1) := by rw [one_mul, pow_succ']
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε hc1
  exact ⟨_, by positivity, (hstep m).trans_lt hm⟩

/-- The transform of a fair die vanishes at all `2πn`, `n ≠ 0`. -/
lemma charFun_fair (hq : 2 ≤ q) (hD : D.IsFair) (n : ℤ) (hn : n ≠ 0) :
    charFun D.dist (2 * Real.pi * n) = 0 := by
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  induction hN : n.natAbs using Nat.strong_induction_on generalizing n with
  | _ N ih =>
    rw [D.charFun_step]
    by_cases hdvd : (q : ℤ) ∣ n
    · obtain ⟨l, rfl⟩ := hdvd
      have hl : l ≠ 0 := by rintro rfl; simp at hn
      have e : 2 * Real.pi * ((q * l : ℤ) : ℝ) / q = 2 * Real.pi * l := by
        push_cast; field_simp
      rw [e, ih l.natAbs ?_ l hl rfl, mul_zero]
      rw [← hN, Int.natAbs_mul, Int.natAbs_natCast]
      have : 0 < l.natAbs := Int.natAbs_pos.2 hl
      nlinarith
    · have hz : D.phi (2 * Real.pi * n / q) = 0 := by
        set ζ := Complex.exp (2 * Real.pi * Complex.I / q) with hζ
        have hprim : IsPrimitiveRoot ζ q := Complex.isPrimitiveRoot_exp _ (by omega)
        have h1 : ζ ^ n ≠ 1 := fun h => hdvd ((hprim.zpow_eq_one_iff_dvd n).1 h)
        have h2 : (ζ ^ n) ^ q = 1 := by
          rw [← zpow_natCast, zpow_comm, zpow_natCast, hprim.pow_eq_one, one_zpow]
        have h3 : D.phi (2 * Real.pi * n / q) = (1 / q : ℂ) * ∑ j ∈ Finset.range q, (ζ ^ n) ^ j := by
          rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range (fun j => (1 / q : ℂ) * (ζ ^ n) ^ j)]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hD j, hζ, ← Complex.exp_int_mul, ← Complex.exp_nat_mul]
          push_cast
          congr 2
          ring
        have h4 := mul_neg_geom_sum (ζ ^ n) q
        rw [h2, sub_self] at h4
        rw [h3, (mul_eq_zero.1 h4).resolve_left (sub_ne_zero.2 (Ne.symm h1)), mul_zero]
      rw [hz, zero_mul]

end Die

/-- **Step 3, the density.** If `log q / log q'` is irrational, every open set of positive numbers
contains numbers `c q' ^ n / q ^ m` with `n` as large as we like. -/
lemma exists_pow_div_pow_mem {q q' : ℕ} (hq : 2 ≤ q) (hq' : 2 ≤ q')
    (hirr : Irrational (Real.log q / Real.log q')) {c : ℝ} (hc : 0 < c) {t : ℝ} (ht : 0 < t)
    {U : Set ℝ} (hU : U ∈ 𝓝 t) (n₀ : ℕ) :
    ∃ n ≥ n₀, ∃ m : ℕ, c * (q' : ℝ) ^ n / (q : ℝ) ^ m ∈ U := by
  have hlq : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq)
  have hlq' : 0 < Real.log q' := Real.log_pos (by exact_mod_cast hq')
  have hirr' : Irrational (Real.log q' / Real.log q) := by
    rw [← inv_div]; exact hirr.inv
  have : Fact (0 < Real.log q) := ⟨hlq⟩
  set u₀ := Real.log t - Real.log c with hu₀
  -- the set of good logarithms
  have hV : {u : ℝ | c * Real.exp u ∈ U} ∩ Set.Iio (u₀ + 1) ∈ 𝓝 u₀ := by
    refine inter_mem ?_ (Iio_mem_nhds (by linarith))
    have hcont : Continuous fun u : ℝ => c * Real.exp u := by fun_prop
    refine hcont.continuousAt ?_
    have : c * Real.exp u₀ = t := by
      rw [hu₀, Real.exp_sub, Real.exp_log ht, Real.exp_log hc]; field_simp
    rwa [this]
  have hW := (QuotientAddGroup.isOpenMap_coe (N := AddSubgroup.zmultiples (Real.log q))).image_mem_nhds hV
  have hcl : MapClusterPt ((u₀ : ℝ) : AddCircle (Real.log q)) atTop
      (fun n : ℕ => n • ((Real.log q' : ℝ) : AddCircle (Real.log q))) := by
    rw [mapClusterPt_atTop_nsmul_iff_mem_topologicalClosure_zmultiples]
    have hd := AddCircle.denseRange_zsmul_coe_iff.2 hirr'
    exact hd _
  have hfr := (hcl.frequently hW)
  obtain ⟨N, hN⟩ := exists_nat_gt ((u₀ + 1) / Real.log q')
  obtain ⟨n, hn, v, ⟨hv1, hv2⟩, hv⟩ := (frequently_atTop.1 hfr) (max n₀ N)
  have hv' : ((n • Real.log q' : ℝ) : AddCircle (Real.log q)) = (v : AddCircle (Real.log q)) := by
    rw [AddCircle.coe_nsmul]; exact hv.symm
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at hv'
  obtain ⟨z, hz⟩ := hv'
  rw [zsmul_eq_mul, nsmul_eq_mul] at hz
  have hnN : (N : ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans hn
  have h1 : u₀ + 1 < n * Real.log q' := by
    rw [div_lt_iff₀ hlq'] at hN
    exact hN.trans_le (mul_le_mul_of_nonneg_right hnN hlq'.le)
  have hzpos : (0 : ℝ) < z := by
    have : 0 < (z : ℝ) * Real.log q := by
      rw [hz]; linarith [Set.mem_Iio.1 hv2]
    exact pos_of_mul_pos_left this hlq.le
  have hzpos' : 0 < z := by exact_mod_cast hzpos
  lift z to ℕ using hzpos'.le
  refine ⟨n, (le_max_left _ _).trans hn, z, ?_⟩
  have e : c * (q' : ℝ) ^ n / (q : ℝ) ^ z = c * Real.exp v := by
    have hv3 : v = n * Real.log q' - z * Real.log q := by
      push_cast at hz; linarith
    have hqp : (0 : ℝ) < q := by positivity
    have hqp' : (0 : ℝ) < q' := by positivity
    rw [hv3, Real.exp_sub, mul_comm (n : ℝ), mul_comm (z : ℝ), Real.exp_mul, Real.exp_mul,
      Real.exp_log hqp, Real.exp_log hqp', Real.rpow_natCast, Real.rpow_natCast, mul_div_assoc]
  rw [e]
  exact hv1

namespace Die

variable {q q' : ℕ} (D : Die q) (D' : Die q')

/-- **Step 3.** All large images are uniform in the sense of Fourier coefficients. -/
lemma charFun_eq_zero_of_const (hq : 2 ≤ q) (hq' : 2 ≤ q')
    (hirr : Irrational (Real.log q / Real.log q')) (hD : ¬ D.IsDegenerate) {n₀ : ℕ}
    (hconst : ∀ n ≥ n₀, D.circ (q' ^ n) = D.circ (q' ^ n₀)) (k : ℤ) (hk : k ≠ 0) :
    charFun D.dist (2 * Real.pi * (k * (q' ^ n₀ : ℕ))) = 0 := by
  -- it is enough to treat positive `k`
  wlog hpos : 0 < k generalizing k with H
  · have h := H (-k) (neg_ne_zero.2 hk) (by omega)
    have e : 2 * Real.pi * (((-k : ℤ) : ℝ) * (q' ^ n₀ : ℕ))
        = -(2 * Real.pi * (k * (q' ^ n₀ : ℕ))) := by push_cast; ring
    rw [e, charFun_neg] at h
    simpa using h
  have hcoef : ∀ n ≥ n₀, charFun D.dist (2 * Real.pi * (k * (q' ^ n : ℕ)))
      = charFun D.dist (2 * Real.pi * (k * (q' ^ n₀ : ℕ))) := by
    intro n hn
    rw [← integral_fourier_circ, ← integral_fourier_circ, hconst n hn]
  rw [← norm_le_zero_iff]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨t, ht, hts⟩ := D.exists_charFun_small hD hε
  have hU : {s : ℝ | ‖charFun D.dist s‖ < ε} ∈ 𝓝 t :=
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds hts
  have hc : (0 : ℝ) < 2 * Real.pi * k := by
    have : (0 : ℝ) < k := by exact_mod_cast hpos
    positivity
  obtain ⟨n, hn, m, hm⟩ := exists_pow_div_pow_mem hq hq' hirr hc ht hU n₀
  rw [← hcoef n hn, zero_add]
  refine (D.norm_charFun_le_div _ m).trans ?_
  have e : 2 * Real.pi * (k * (q' ^ n : ℕ)) / (q : ℝ) ^ m
      = 2 * Real.pi * k * (q' : ℝ) ^ n / (q : ℝ) ^ m := by push_cast; ring
  rw [e]
  exact hm.le

/-- The fair die. -/
noncomputable def fair (q : ℕ) (hq : 0 < q) : Die q where
  p _ := 1 / q
  nonneg _ := by positivity
  sum_eq_one := by
    have : (q : ℝ) ≠ 0 := by positivity
    simp [this]

/-- **Step 4.** If all Fourier coefficients of `K μ` except the zeroth vanish, then `μ` (on the
circle) is absolutely continuous with respect to the measure of the fair die: the average of the
`K` translates of `μ` by multiples of `1 / K` is uniform. -/
lemma circ_absolutelyContinuous (hq : 2 ≤ q) {F : Die q} (hF : F.IsFair) {K : ℕ} (hK : 0 < K)
    (h : ∀ k : ℤ, k ≠ 0 → charFun D.dist (2 * Real.pi * (k * K)) = 0) :
    D.circ 1 ≪ F.circ 1 := by
  have hK0 : (K : ℝ) ≠ 0 := by positivity
  set τ : ℕ → UnitAddCircle → UnitAddCircle := fun j y => y + ((j / K : ℝ) : UnitAddCircle) with hτ
  have hτm : ∀ j, Measurable (τ j) := fun j => (continuous_id.add continuous_const).measurable
  have hprob : ∀ j, IsProbabilityMeasure ((D.circ 1).map (τ j)) := fun j =>
    Measure.isProbabilityMeasure_map (hτm j).aemeasurable
  set ρ : Measure UnitAddCircle := ∑ j ∈ Finset.range K, (D.circ 1).map (τ j) with hρ
  have hintc : ∀ (R : Measure UnitAddCircle) [IsFiniteMeasure R] (f : C(UnitAddCircle, ℂ)),
      Integrable f R := fun R _ f => (BoundedContinuousFunction.mkOfCompact f).integrable R
  have hρK : ρ = (K : ℝ≥0∞) • F.circ 1 := by
    have : IsFiniteMeasure ((K : ℝ≥0∞) • F.circ 1) :=
      Measure.smul_finite _ (ENNReal.natCast_ne_top K)
    refine ext_fourier fun n => ?_
    rw [hρ, integral_finsetSum_measure fun j _ => hintc _ _, integral_smul_measure,
      integral_fourier_circ]
    have hterm : ∀ j ∈ Finset.range K, ∫ y, fourier n y ∂((D.circ 1).map (τ j))
        = (Complex.exp (2 * Real.pi * Complex.I / K) ^ n) ^ j
          * charFun D.dist (2 * Real.pi * (n * (1 : ℕ))) := by
      intro j _
      rw [integral_map (hτm j).aemeasurable (by fun_prop), ← integral_fourier_circ,
        ← integral_const_mul]
      congr 1
      funext y
      rw [hτ, fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul, mul_comm,
        ← fourier_apply, ← fourier_apply, fourier_coe_apply, ← Complex.exp_int_mul,
        ← Complex.exp_nat_mul]
      congr 2
      push_cast
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
    by_cases hn : n = 0
    · subst hn
      simp
    have hR : charFun F.dist (2 * Real.pi * (n * (1 : ℕ))) = 0 := by
      have := F.charFun_fair hq hF n hn
      simpa using this
    rw [hR, smul_zero]
    set ζ := Complex.exp (2 * Real.pi * Complex.I / K) with hζ
    have hprim : IsPrimitiveRoot ζ K := Complex.isPrimitiveRoot_exp _ (by omega)
    by_cases hdvd : (K : ℤ) ∣ n
    · obtain ⟨l, rfl⟩ := hdvd
      have hl : l ≠ 0 := by rintro rfl; simp at hn
      have := h l hl
      have e : 2 * Real.pi * (((K * l : ℤ) : ℝ) * (1 : ℕ)) = 2 * Real.pi * (l * K) := by
        push_cast; ring
      rw [e, this, mul_zero]
    · have h1 : ζ ^ n ≠ 1 := fun h => hdvd ((hprim.zpow_eq_one_iff_dvd n).1 h)
      have h2 : (ζ ^ n) ^ K = 1 := by
        rw [← zpow_natCast, zpow_comm, zpow_natCast, hprim.pow_eq_one, one_zpow]
      have h4 := mul_neg_geom_sum (ζ ^ n) K
      rw [h2, sub_self] at h4
      rw [(mul_eq_zero.1 h4).resolve_left (sub_ne_zero.2 (Ne.symm h1)), zero_mul]
  have hle : D.circ 1 ≤ ρ := by
    have h0 : (D.circ 1).map (τ 0) = D.circ 1 := by
      have : τ 0 = id := by funext y; simp [hτ]
      rw [this, Measure.map_id]
    calc D.circ 1 = (D.circ 1).map (τ 0) := h0.symm
      _ ≤ ρ := Finset.single_le_sum (f := fun j => (D.circ 1).map (τ j))
          (fun _ _ => Measure.zero_le _) (Finset.mem_range.2 hK)
  exact hle.absolutelyContinuous.trans (hρK ▸ Measure.smul_absolutelyContinuous)

/-- **Section 3 on the circle.** -/
theorem circ_eq_fair (hq : 2 ≤ q) (hq' : 2 ≤ q')
    (hirr : Irrational (Real.log q / Real.log q')) (hD : ¬ D.IsDegenerate)
    (h : ¬ D.circ 1 ⟂ₘ D'.circ 1) {F : Die q} (hF : F.IsFair) : D.circ 1 = F.circ 1 := by
  obtain ⟨n₀, hn₀⟩ := D.circ_eventually_const D' h
  have hac := D.circ_absolutelyContinuous hq hF (K := q' ^ n₀) (by positivity)
    (D.charFun_eq_zero_of_const hq hq' hirr hD hn₀)
  refine (circ_eq_or_singular D F one_pos one_pos rfl 1 1).resolve_right fun hs => ?_
  have := Measure.eq_zero_of_absolutelyContinuous_of_mutuallySingular hac hs
  exact IsProbabilityMeasure.ne_zero _ this

/-! ### Back to the real line -/

lemma dist_singleton_one (hq : 1 ≤ q) (hD : D.p ⟨q - 1, by omega⟩ ≠ 1) : D.dist {1} = 0 := by
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  have hle : D.dist {1} ≤ ENNReal.ofReal (D.p ⟨q - 1, by omega⟩) * D.dist {1} := by
    conv_lhs => rw [D.dist_apply (measurableSet_singleton 1)]
    rw [Finset.sum_eq_single ⟨q - 1, by omega⟩]
    · refine mul_le_mul_right (measure_mono fun y hy => ?_) _
      simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq, div_eq_one_iff_eq hq0] at hy ⊢
      push_cast [Nat.cast_sub hq] at hy
      linarith
    · intro j _ hj
      have : D.dist {y | ((j : ℝ) + y) / q ∈ ({1} : Set ℝ)} = 0 := by
        refine measure_mono_null (fun y hy => ?_) D.dist_compl_Icc
        simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq, div_eq_one_iff_eq hq0] at hy
        have hj2 : (j : ℕ) + 2 ≤ q := by
          have : (j : ℕ) ≠ q - 1 := fun h => hj (Fin.ext h)
          omega
        have : ((j : ℕ) : ℝ) + 2 ≤ q := by exact_mod_cast hj2
        intro hy2
        linarith [hy2.2]
      rw [this, mul_zero]
    · simp
  by_contra hne
  have hlt : ENNReal.ofReal (D.p ⟨q - 1, by omega⟩) < 1 := by
    rw [ENNReal.ofReal_lt_one]
    exact lt_of_le_of_ne (D.le_one _) hD
  have := ENNReal.mul_lt_mul_left hne (measure_ne_top D.dist {1}) hlt
  rw [one_mul] at this
  exact absurd hle (not_le.2 this)

/-- The part of `μ` in the interval `[j/q, (j+1)/q)` is a scaled copy of `p j • μ`. -/
lemma dist_piece (hq : 1 ≤ q) (h1 : D.dist {1} = 0) (j : Fin q) {A : Set ℝ} (hA : MeasurableSet A)
    (hA1 : A ⊆ Set.Ico 0 1) :
    D.dist {x | q * x - j ∈ A} = ENNReal.ofReal (D.p j) * D.dist A := by
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  have hm : MeasurableSet {x : ℝ | q * x - (j : ℕ) ∈ A} :=
    (by fun_prop : Measurable fun x : ℝ => q * x - (j : ℕ)) hA
  rw [D.dist_apply hm, Finset.sum_eq_single j]
  · congr 2
    ext y
    have : (q : ℝ) * (((j : ℕ) + y) / q) - (j : ℕ) = y := by field_simp; ring
    simp only [Set.mem_ofPred_eq, this]
  · intro i _ hij
    have : D.dist {y | ((i : ℕ) + y) / q ∈ {x : ℝ | q * x - (j : ℕ) ∈ A}} = 0 := by
      refine measure_mono_null (t := {1} ∪ (Set.Icc 0 1)ᶜ) (fun y hy => ?_)
        (measure_union_null h1 D.dist_compl_Icc)
      have e : (q : ℝ) * (((i : ℕ) + y) / q) - (j : ℕ) = i - j + y := by field_simp; ring
      simp only [Set.mem_ofPred_eq, e] at hy
      have h2 := hA1 hy
      by_cases hy2 : y ∈ Set.Icc (0 : ℝ) 1
      · left
        rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h) : (i : ℕ) ≠ j) with h | h
        · have : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast h
          exact le_antisymm hy2.2 (by linarith [h2.1])
        · have : ((j : ℕ) : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast h
          linarith [h2.2, hy2.1]
      · exact Or.inr hy2
    rw [this, mul_zero]
  · simp

lemma dist_Ico (h1 : D.dist {1} = 0) : D.dist (Set.Ico 0 1) = 1 := by
  rw [← measure_univ (μ := D.dist)]
  refine measure_congr ?_
  have h2 : ∀ᵐ y ∂D.dist, y ≠ 1 := by
    rw [ae_iff]; simpa using h1
  filter_upwards [D.ae_mem_Icc, h2] with y hy hy2
  refine propext ⟨fun _ => trivial, fun _ => ⟨hy.1, lt_of_le_of_ne hy.2 hy2⟩⟩

/-- The representative in `[0, 1)` of a point of the circle. -/
noncomputable def rep (y : UnitAddCircle) : ℝ := (AddCircle.measurableEquivIco 1 0 y : ℝ)

lemma measurable_rep : Measurable rep :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIco 1 0).measurable

lemma dist_eq_map_circ (h1 : D.dist {1} = 0) : D.dist = (D.circ 1).map rep := by
  rw [circ_eq, Measure.map_map measurable_rep (by fun_prop)]
  conv_lhs => rw [← Measure.map_id (μ := D.dist)]
  refine Measure.map_congr ?_
  have h2 : ∀ᵐ y ∂D.dist, y ≠ 1 := by
    rw [ae_iff]; simpa using h1
  filter_upwards [D.ae_mem_Icc, h2] with y hy hy2
  have h3 : y ∈ Set.Ico (0 : ℝ) (0 + 1) := ⟨hy.1, by simpa using lt_of_le_of_ne hy.2 hy2⟩
  simp only [id, Function.comp_apply, one_smul, rep]
  exact (congrArg Subtype.val (AddCircle.equivIco_coe_eq h3)).symm

/-- Two dice of the same size with the same measure are equal (no mass at `1`). -/
lemma p_eq_of_dist_eq (hq : 1 ≤ q) {E : Die q} (h : D.dist = E.dist) (h1 : D.dist {1} = 0) :
    D.p = E.p := by
  funext j
  have h1' : E.dist {1} = 0 := h ▸ h1
  have a := D.dist_piece hq h1 j measurableSet_Ico subset_rfl
  have b := E.dist_piece hq h1' j measurableSet_Ico subset_rfl
  rw [D.dist_Ico h1, mul_one] at a
  rw [E.dist_Ico h1', mul_one, ← h, a] at b
  exact (ENNReal.ofReal_eq_ofReal_iff (D.nonneg j) (E.nonneg j)).1 b

/-- Singular on the circle implies singular on the line. -/
lemma dist_singular_of_circ (h : D.circ 1 ⟂ₘ D'.circ 1) : D.dist ⟂ₘ D'.dist := by
  obtain ⟨A, hA, h1, h2⟩ := h
  have hm : Measurable fun y : ℝ => 1 • (y : UnitAddCircle) := by fun_prop
  rw [circ_eq, Measure.map_apply hm hA] at h1
  rw [circ_eq, Measure.map_apply hm hA.compl] at h2
  exact ⟨_, hm hA, h1, h2⟩

lemma fair_last_ne {q : ℕ} (hq : 2 ≤ q) {F : Die q} (hF : F.IsFair) (j : Fin q) : F.p j ≠ 1 := by
  rw [hF j]
  have : (2 : ℝ) ≤ q := by exact_mod_cast hq
  intro h
  rw [div_eq_one_iff_eq (by positivity)] at h
  linarith

/-- One half of Target 1. -/
lemma isFair_of_not_singular (hq : 2 ≤ q) (hq' : 2 ≤ q')
    (hirr : Irrational (Real.log q / Real.log q')) (hD : ¬ D.IsDegenerate)
    (h : ¬ D.dist ⟂ₘ D'.dist) : D.IsFair := by
  have hF : (fair q (by omega)).IsFair := fun _ => rfl
  have hc := D.circ_eq_fair D' hq hq' hirr hD (fun h' => h (D.dist_singular_of_circ D' h')) hF
  have h1 := D.dist_singleton_one (by omega) fun h => hD ⟨_, h⟩
  have h2 := (fair q (by omega)).dist_singleton_one (by omega) (fair_last_ne hq hF _)
  have h3 : D.dist = (fair q (by omega)).dist := by
    rw [D.dist_eq_map_circ h1, dist_eq_map_circ _ h2, hc]
  intro j
  rw [D.p_eq_of_dist_eq (by omega) h3 h1]
  rfl

/-- Two fair dice have the same measure. -/
lemma dist_eq_of_fair (hq : 2 ≤ q) (hq' : 2 ≤ q') (hD : D.IsFair) (hD' : D'.IsFair) :
    D.dist = D'.dist := by
  have h1 := D.dist_singleton_one (by omega) (fair_last_ne hq hD _)
  have h2 := D'.dist_singleton_one (by omega) (fair_last_ne hq' hD' _)
  rw [D.dist_eq_map_circ h1, D'.dist_eq_map_circ h2]
  congr 1
  refine ext_fourier fun n => ?_
  rw [integral_fourier_circ, integral_fourier_circ, Nat.cast_one, mul_one]
  by_cases hn : n = 0
  · subst hn; simp
  · rw [D.charFun_fair hq hD n hn, D'.charFun_fair hq' hD' n hn]

/-- **Target 1.** -/
theorem singular_of_irrational (hq : 2 ≤ q) (hq' : 2 ≤ q')
    (hirr : Irrational (Real.log q / Real.log q')) (hD : ¬ D.IsDegenerate)
    (hD' : ¬ D'.IsDegenerate) (hfair : ¬ (D.IsFair ∧ D'.IsFair)) : D.dist ⟂ₘ D'.dist := by
  by_contra h
  refine hfair ⟨D.isFair_of_not_singular D' hq hq' hirr hD h,
    D'.isFair_of_not_singular D hq' hq ?_ hD' fun h' => h h'.symm⟩
  rw [← inv_div]
  exact hirr.inv

end Die

namespace Die

variable {q q' : ℕ} (D : Die q) (D' : Die q')

/-! ### Degenerate dice and atoms -/

/-- Two dice with probability `1` on the same face are equal. -/
lemma p_eq_of_one {E : Die q} {j : Fin q} (h : D.p j = 1) (h' : E.p j = 1) : D.p = E.p := by
  have key : ∀ F : Die q, F.p j = 1 → ∀ i, i ≠ j → F.p i = 0 := by
    intro F hF i hi
    have h1 := Finset.add_sum_erase Finset.univ F.p (Finset.mem_univ j)
    rw [F.sum_eq_one, hF] at h1
    have h2 : ∑ x ∈ Finset.univ.erase j, F.p x = 0 := by linarith
    exact (Finset.sum_eq_zero_iff_of_nonneg fun x _ => F.nonneg x).1 h2 i
      (Finset.mem_erase.2 ⟨hi, Finset.mem_univ i⟩)
  funext i
  by_cases hi : i = j
  · rw [hi, h, h']
  · rw [key D h i hi, key E h' i hi]

/-- A degenerate die gives a unit mass at `j / (q - 1)`. -/
lemma dist_of_degenerate (hq : 2 ≤ q) {j : Fin q} (h : D.p j = 1) :
    D.dist = Measure.dirac ((j : ℝ) / (q - 1)) := by
  have h0 : ∀ i, i ≠ j → D.p i = 0 := by
    intro i hi
    have h1 := Finset.add_sum_erase Finset.univ D.p (Finset.mem_univ j)
    rw [D.sum_eq_one, h] at h1
    have h2 : ∑ x ∈ Finset.univ.erase j, D.p x = 0 := by linarith
    exact (Finset.sum_eq_zero_iff_of_nonneg fun x _ => D.nonneg x).1 h2 i
      (Finset.mem_erase.2 ⟨hi, Finset.mem_univ i⟩)
  have hroll : D.roll = Measure.dirac j := by
    rw [roll, Finset.sum_eq_single j]
    · rw [h, ENNReal.ofReal_one, one_smul]
    · intro i _ hi; rw [h0 i hi, ENNReal.ofReal_zero, zero_smul]
    · simp
  have hrolls : D.rolls = Measure.dirac fun _ => j := by
    unfold rolls
    simp_rw [hroll]
    exact Measure.infinitePi_dirac _
  rw [dist, hrolls, Measure.map_dirac' measurable_value]
  congr 1
  have h1 := value_shift (fun _ : ℕ => j)
  have h2 : shift (fun _ : ℕ => j) = fun _ => j := rfl
  rw [h2] at h1
  have hq1 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  rw [eq_div_iff (by linarith)] at h1 ⊢
  linarith

/-- The measure of a non-degenerate die has no atoms. -/
lemma dist_singleton (hq : 2 ≤ q) (hD : ¬ D.IsDegenerate) (c : ℝ) : D.dist {c} = 0 := by
  have h1 := D.dist_singleton_one (by omega) fun h => hD ⟨_, h⟩
  have hq0 : (0 : ℝ) < q := by positivity
  by_cases hc : c ∈ Set.Icc (0 : ℝ) 1
  swap
  · exact measure_mono_null (Set.singleton_subset_iff.2 hc) D.dist_compl_Icc
  rcases eq_or_lt_of_le hc.2 with rfl | hc1
  · exact h1
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ D.p ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hi1 : ENNReal.ofReal (D.p i) < 1 := by
    rw [ENNReal.ofReal_lt_one]
    exact lt_of_le_of_ne (D.le_one i) fun h => hD ⟨i, h⟩
  have key : ∀ n : ℕ, ∀ y ∈ Set.Ico (0 : ℝ) 1, D.dist {y} ≤ ENNReal.ofReal (D.p i) ^ n := by
    intro n
    induction n with
    | zero => intro y _; simpa using prob_le_one
    | succ n ih =>
      intro y hy
      have hqy : 0 ≤ (q : ℝ) * y := mul_nonneg hq0.le hy.1
      have hlt : ⌊(q : ℝ) * y⌋₊ < q := by
        rw [Nat.floor_lt hqy]; nlinarith [hy.2]
      have hmem : (q : ℝ) * y - ⌊(q : ℝ) * y⌋₊ ∈ Set.Ico (0 : ℝ) 1 :=
        ⟨by linarith [Nat.floor_le hqy], by linarith [Nat.lt_floor_add_one ((q : ℝ) * y)]⟩
      have h2 := D.dist_piece (by omega) h1 ⟨_, hlt⟩ (measurableSet_singleton _)
        (Set.singleton_subset_iff.2 hmem)
      have h3 : {x : ℝ | (q : ℝ) * x - ⌊(q : ℝ) * y⌋₊ ∈
          ({(q : ℝ) * y - ⌊(q : ℝ) * y⌋₊} : Set ℝ)} = {y} := by
        ext x
        simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq, sub_left_inj]
        exact mul_right_inj' hq0.ne'
      simp only at h2
      rw [h3] at h2
      rw [h2, pow_succ']
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hi _ (Finset.mem_univ _))) (ih _ hmem)
  have hlim := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hi1
  exact le_antisymm (ge_of_tendsto' hlim fun n => key n c ⟨hc.1, hc1⟩) zero_le

/-- If `log q / log q'` is rational then `q` and `q'` have a common power. -/
lemma exists_pow_eq_pow (hq : 2 ≤ q) (hq' : 2 ≤ q')
    (h : ¬ Irrational (Real.log q / Real.log q')) :
    ∃ s t : ℕ, 0 < s ∧ 0 < t ∧ q ^ s = q' ^ t := by
  have hlq : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq)
  have hlq' : 0 < Real.log q' := Real.log_pos (by exact_mod_cast hq')
  rw [irrational_iff_ne_rational] at h
  push Not at h
  obtain ⟨x, y, hy, hxy⟩ := h
  have hy' : (y : ℝ) ≠ 0 := by exact_mod_cast hy
  have h1 : Real.log q * y = x * Real.log q' := by
    field_simp at hxy; linarith
  have h2 : (y.natAbs : ℝ) * Real.log q = x.natAbs * Real.log q' := by
    have := congrArg abs h1
    rw [abs_mul, abs_mul, abs_of_pos hlq, abs_of_pos hlq'] at this
    rw [Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs]
    linarith
  have hypos : 0 < y.natAbs := Int.natAbs_pos.2 hy
  refine ⟨y.natAbs, x.natAbs, hypos, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos x.natAbs with h0 | h0
    · rw [h0, Nat.cast_zero, zero_mul] at h2
      have : (0 : ℝ) < y.natAbs := by exact_mod_cast hypos
      nlinarith [mul_pos this hlq]
    · exact h0
  · rw [← Real.log_pow, ← Real.log_pow] at h2
    have := Real.log_injOn_pos (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 (by positivity)) h2
    exact_mod_cast this

lemma not_singular_of_eq (h : D.dist = D'.dist) : ¬ D.dist ⟂ₘ D'.dist := by
  rw [← h, Measure.MutuallySingular.self_iff]
  exact IsProbabilityMeasure.ne_zero _

/-- **Target 2: the dichotomy.** -/
theorem dist_eq_or_singular (hq : 2 ≤ q) (hq' : 2 ≤ q') :
    D.dist = D'.dist ∨ D.dist ⟂ₘ D'.dist := by
  have mixed : ∀ {q q' : ℕ} (D : Die q) (D' : Die q'), 2 ≤ q → 2 ≤ q' → ¬ D.IsDegenerate →
      D'.IsDegenerate → D.dist ⟂ₘ D'.dist := by
    rintro q q' D D' hq hq' hD ⟨k, hk⟩
    rw [D'.dist_of_degenerate hq' hk]
    exact ⟨{(k : ℝ) / (q' - 1)}, measurableSet_singleton _, D.dist_singleton hq hD _, by simp⟩
  by_cases hD : D.IsDegenerate <;> by_cases hD' : D'.IsDegenerate
  · obtain ⟨j, hj⟩ := hD
    obtain ⟨k, hk⟩ := hD'
    rw [D.dist_of_degenerate hq hj, D'.dist_of_degenerate hq' hk]
    by_cases h : (j : ℝ) / (q - 1) = k / (q' - 1)
    · left; rw [h]
    · right
      exact ⟨{(k : ℝ) / (q' - 1)}, measurableSet_singleton _, by simp [h], by simp⟩
  · exact Or.inr (mixed D' D hq' hq hD' hD).symm
  · exact Or.inr (mixed D D' hq hq' hD hD')
  · by_cases hirr : Irrational (Real.log q / Real.log q')
    · by_cases hfair : D.IsFair ∧ D'.IsFair
      · exact Or.inl (D.dist_eq_of_fair D' hq hq' hfair.1 hfair.2)
      · exact Or.inr (D.singular_of_irrational D' hq hq' hirr hD hD' hfair)
    · obtain ⟨s, t, hs, ht, h⟩ := exists_pow_eq_pow hq hq' hirr
      rcases D.circ_eq_or_singular D' hs ht h 1 1 with h | h
      · left
        rw [D.dist_eq_map_circ (D.dist_singleton hq hD 1),
          D'.dist_eq_map_circ (D'.dist_singleton hq' hD' 1), h]
      · exact Or.inr (D.dist_singular_of_circ D' h)

end Die

namespace Die

variable {q r : ℕ}

/-- The die made of `a` rolls. -/
noncomputable def pow (s : Die r) (a : ℕ) : Die (r ^ a) where
  p j := ∏ i : Fin a, s.p ⟨j / r ^ (i : ℕ) % r, Nat.mod_lt _ s.pos⟩
  nonneg j := Finset.prod_nonneg fun i _ => s.nonneg _
  sum_eq_one := by
    rw [← Equiv.sum_comp (finFunctionFinEquiv (m := r) (n := a))]
    have h : ∀ f : Fin a → Fin r, ∀ i : Fin a,
        (⟨(finFunctionFinEquiv f : ℕ) / r ^ (i : ℕ) % r, Nat.mod_lt _ s.pos⟩ : Fin r) = f i := by
      intro f i
      have := congrFun (finFunctionFinEquiv.symm_apply_apply f) i
      conv_rhs => rw [← this]
      ext
      simp [finFunctionFinEquiv]
    simp_rw [h]
    have := Finset.prod_univ_sum (fun _ : Fin a => (Finset.univ : Finset (Fin r)))
      (fun _ c => s.p c)
    rw [Fintype.piFinset_univ] at this
    rw [← this]
    simp [s.sum_eq_one]

lemma isPower_pow (s : Die r) (a : ℕ) : IsPower s a (s.pow a) := ⟨rfl, fun _ => rfl⟩

lemma phi_pow (s : Die r) (a : ℕ) (t : ℝ) :
    (s.pow a).phi t = ∏ i : Fin a, s.phi (t * (r : ℝ) ^ (i : ℕ)) := by
  unfold phi
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ,
    ← Equiv.sum_comp (finFunctionFinEquiv (m := r) (n := a))]
  refine Finset.sum_congr rfl fun f _ => ?_
  have h : ∀ i : Fin a,
      (⟨(finFunctionFinEquiv f : ℕ) / r ^ (i : ℕ) % r, Nat.mod_lt _ s.pos⟩ : Fin r) = f i := by
    intro i
    have := congrFun (finFunctionFinEquiv.symm_apply_apply f) i
    conv_rhs => rw [← this]
    ext
    simp [finFunctionFinEquiv]
  simp only [pow]
  simp_rw [h]
  rw [Finset.prod_mul_distrib, ← Complex.exp_sum, finFunctionFinEquiv_apply]
  push_cast
  congr 2
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- Several rolls of a die, read as one roll of a bigger die, give the same measure. -/
theorem dist_pow (hr : 2 ≤ r) (s : Die r) {a : ℕ} (ha : 1 ≤ a) : (s.pow a).dist = s.dist := by
  have hr0 : (r : ℝ) ≠ 0 := by positivity
  have hs : ∀ (n : ℕ) (u : ℝ), charFun s.dist (u * (r : ℝ) ^ n)
      = (∏ i : Fin n, s.phi (u * (r : ℝ) ^ (i : ℕ))) * charFun s.dist u := by
    intro n u
    induction n with
    | zero => simp
    | succ n ih =>
      have e : u * (r : ℝ) ^ (n + 1) / r = u * (r : ℝ) ^ n := by field_simp; ring
      rw [s.charFun_step, e, ih, Fin.prod_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      ring
  have hstep : ∀ t : ℝ, ‖charFun (s.pow a).dist t - charFun s.dist t‖
      ≤ ‖charFun (s.pow a).dist (t / (r : ℝ) ^ a) - charFun s.dist (t / (r : ℝ) ^ a)‖ := by
    intro t
    have e : t = t / (r : ℝ) ^ a * (r : ℝ) ^ a := by field_simp
    have h1 := (s.pow a).charFun_step t
    have h2 := hs a (t / (r : ℝ) ^ a)
    rw [← e, ← phi_pow] at h2
    rw [Nat.cast_pow] at h1
    rw [h1, h2, ← mul_sub, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_phi_le_one _ _)
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [← sub_eq_zero, ← norm_le_zero_iff]
  have hn : ∀ n : ℕ, ‖charFun (s.pow a).dist t - charFun s.dist t‖
      ≤ ‖charFun (s.pow a).dist (t / ((r : ℝ) ^ a) ^ n)
          - charFun s.dist (t / ((r : ℝ) ^ a) ^ n)‖ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      refine ih.trans ((hstep _).trans_eq ?_)
      rw [div_div, ← pow_succ]
  have hR : 1 < (r : ℝ) ^ a := one_lt_pow₀ (by exact_mod_cast hr) (by omega)
  have hlim : Tendsto (fun n : ℕ => t / ((r : ℝ) ^ a) ^ n) atTop (𝓝 0) :=
    (tendsto_pow_atTop_atTop_of_one_lt hR).const_div_atTop t
  have hc : Continuous fun x : ℝ => ‖charFun (s.pow a).dist x - charFun s.dist x‖ :=
    (continuous_charFun.sub continuous_charFun).norm
  have := (hc.tendsto 0).comp hlim
  simp only [charFun_zero, probReal_univ, sub_self, norm_zero] at this
  exact ge_of_tendsto' this hn

lemma dist_eq_of_isPower (hr : 2 ≤ r) {s : Die r} {a : ℕ} (ha : 1 ≤ a) {D : Die q}
    (h : IsPower s a D) : D.dist = s.dist := by
  obtain ⟨rfl, hp⟩ := h
  have : D = s.pow a := by
    cases D; congr 1; exact funext hp
  rw [this, dist_pow hr s ha]

/-! ### Words of digits -/

/-- Deleting the first letter: sum over all first letters. -/
noncomputable def del (F : List (Fin r) → ℝ) : List (Fin r) → ℝ := fun l => ∑ c, F (c :: l)

lemma del_iterate_factor (n : ℕ) {l₁ l₂ : List (Fin r)} {w : ℝ} :
    ∀ F : List (Fin r) → ℝ, (∀ u : List (Fin r), u.length = n → F (u ++ l₁) = F (u ++ l₂) * w) →
      del^[n] F l₁ = del^[n] F l₂ * w := by
  induction n with
  | zero => intro F h; simpa using h [] rfl
  | succ n ih =>
    intro F h
    rw [Function.iterate_succ_apply]
    refine ih (del F) fun u hu => ?_
    unfold del
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun c _ => h (c :: u) (by simp [hu])

lemma del_iterate_nil (n : ℕ) : ∀ F : List (Fin r) → ℝ,
    (∀ l, F l = ∑ c, F (l ++ [c])) → del^[n] F [] = F [] := by
  induction n with
  | zero => intro F _; rfl
  | succ n ih =>
    intro F h
    rw [Function.iterate_succ_apply, ih (del F)]
    · exact (h []).symm
    · intro l
      unfold del
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun c _ => h (c :: l)

/-- The combinatorial core of the equality criterion: a consistent system of word probabilities
which is a product over blocks of length `a` and over blocks of length `b`, `a` and `b` coprime, is
a product over single letters. -/
lemma words_product {W : List (Fin r) → ℝ} (h0 : W [] = 1) (hadd : ∀ l, W l = ∑ c, W (l ++ [c]))
    {a b : ℕ} (ha : 1 ≤ a) (hab : Nat.Coprime a b)
    (hA : ∀ u l : List (Fin r), u.length = a → W (u ++ l) = W u * W l)
    (hB : ∀ u l : List (Fin r), u.length = b → W (u ++ l) = W u * W l) (l : List (Fin r)) :
    W l = (l.map fun c => W [c]).prod := by
  have hper : ∀ n, (∀ u l : List (Fin r), u.length = n → W (u ++ l) = W u * W l) →
      Function.IsPeriodicPt del n W := by
    intro n h
    funext l
    have := del_iterate_factor n (l₁ := l) (l₂ := []) (w := W l) W fun u hu => by
      rw [List.append_nil]; exact h u l hu
    rw [this, del_iterate_nil n W hadd, h0, one_mul]
  have h1 := (hper a hA).gcd (hper b hB)
  rw [hab.gcd_eq_one] at h1
  have hdel : ∀ n, del^[n] W = W := fun n => by
    have h2 := h1.const_mul n
    rw [mul_one] at h2
    exact h2
  have hcons : ∀ c l, W (c :: l) = W [c] * W l := by
    intro c l
    have := del_iterate_factor (a - 1) (l₁ := c :: l) (l₂ := [c]) (w := W l) W fun u hu => by
      have := hA (u ++ [c]) l (by simp [hu]; omega)
      simpa using this
    rwa [hdel] at this
  induction l with
  | nil => simpa using h0
  | cons c l ih => rw [hcons, ih, List.map_cons, List.prod_cons]

/-- The interval of the numbers whose base-`r` digits start with the word `l`. -/
def cyl : List (Fin r) → Set ℝ
  | [] => Set.Ico 0 1
  | c :: l => {x | (r : ℝ) * x - (c : ℕ) ∈ cyl l}

/-- The number with the base-`r` digits `l`, first digit first. -/
def num : List (Fin r) → ℕ
  | [] => 0
  | c :: l => c * r ^ l.length + num l

lemma measurableSet_cyl (l : List (Fin r)) : MeasurableSet (cyl l) := by
  induction l with
  | nil => exact measurableSet_Ico
  | cons c l ih => exact (by fun_prop : Measurable fun x : ℝ => (r : ℝ) * x - (c : ℕ)) ih

lemma cyl_subset (l : List (Fin r)) : cyl l ⊆ Set.Ico 0 1 := by
  induction l with
  | nil => exact subset_rfl
  | cons c l ih =>
    intro x hx
    have h := ih hx
    have hr : (0 : ℝ) < r := by exact_mod_cast (Fin.pos c)
    have hc : ((c : ℕ) : ℝ) + 1 ≤ r := by exact_mod_cast c.2
    have hc0 : (0 : ℝ) ≤ (c : ℕ) := Nat.cast_nonneg _
    constructor
    · by_contra hneg
      push Not at hneg
      nlinarith [h.1]
    · by_contra hneg
      push Not at hneg
      nlinarith [h.2]

lemma num_lt (l : List (Fin r)) : num l < r ^ l.length := by
  induction l with
  | nil => simp [num]
  | cons c l ih =>
    have hc : (c : ℕ) + 1 ≤ r := c.2
    calc num (c :: l) = c * r ^ l.length + num l := rfl
      _ < c * r ^ l.length + r ^ l.length := by omega
      _ = (c + 1) * r ^ l.length := by ring
      _ ≤ r * r ^ l.length := Nat.mul_le_mul_right _ hc
      _ = r ^ (c :: l).length := by rw [List.length_cons, pow_succ']

lemma cyl_append (u l : List (Fin r)) :
    cyl (u ++ l) = {x : ℝ | (r : ℝ) ^ u.length * x - (num u : ℕ) ∈ cyl l} := by
  induction u with
  | nil => simp [num]
  | cons c u ih =>
    ext x
    rw [List.cons_append, cyl, ih]
    simp only [Set.mem_ofPred_eq, num, List.length_cons]
    push_cast
    ring_nf

lemma cyl_eq_iUnion (hr : 1 ≤ r) (l : List (Fin r)) : cyl l = ⋃ c, cyl (l ++ [c]) := by
  induction l with
  | nil =>
    have hr0 : (0 : ℝ) < r := by positivity
    ext x
    simp only [List.nil_append, Set.mem_iUnion]
    constructor
    · intro hx
      have h0 : 0 ≤ (r : ℝ) * x := mul_nonneg hr0.le hx.1
      have hlt : ⌊(r : ℝ) * x⌋₊ < r := by
        rw [Nat.floor_lt h0]; nlinarith [hx.2]
      exact ⟨⟨_, hlt⟩, by linarith [Nat.floor_le h0], by linarith [Nat.lt_floor_add_one ((r : ℝ) * x)]⟩
    · rintro ⟨c, hc⟩
      exact cyl_subset _ hc
  | cons c l ih =>
    ext x
    simp only [List.cons_append, cyl, ih, Set.mem_iUnion, Set.mem_ofPred_eq]

lemma cyl_disjoint (l : List (Fin r)) {c d : Fin r} (h : c ≠ d) :
    Disjoint (cyl (l ++ [c])) (cyl (l ++ [d])) := by
  induction l with
  | nil =>
    refine Set.disjoint_left.2 fun x hc hd => h (Fin.ext ?_)
    have h1 : (r : ℝ) * x - (c : ℕ) ∈ Set.Ico (0 : ℝ) 1 := hc
    have h2 : (r : ℝ) * x - (d : ℕ) ∈ Set.Ico (0 : ℝ) 1 := hd
    have h3 : ((c : ℕ) : ℝ) < (d : ℕ) + 1 := by linarith [h1.1, h2.2]
    have h4 : ((d : ℕ) : ℝ) < (c : ℕ) + 1 := by linarith [h2.1, h1.2]
    have h3' : (c : ℕ) < d + 1 := by exact_mod_cast h3
    have h4' : (d : ℕ) < c + 1 := by exact_mod_cast h4
    omega
  | cons e l ih =>
    exact Set.disjoint_left.2 fun x hc hd => Set.disjoint_left.1 ih hc hd

/-- The word probabilities of a measure on the line. -/
noncomputable def word (r : ℕ) (μ : Measure ℝ) (l : List (Fin r)) : ℝ := μ.real (cyl l)

lemma word_add (hr : 1 ≤ r) (μ : Measure ℝ) [IsFiniteMeasure μ] (l : List (Fin r)) :
    word r μ l = ∑ c, word r μ (l ++ [c]) := by
  unfold word
  rw [cyl_eq_iUnion hr l, measureReal_iUnion_fintype (fun c d h => cyl_disjoint l h)
    fun c => measurableSet_cyl _]

lemma word_nil {D : Die q} (h1 : D.dist {1} = 0) : word r D.dist [] = 1 := by
  simp [word, cyl, measureReal_def, D.dist_Ico h1]

lemma word_append {a : ℕ} (hr : 1 ≤ r) {D : Die (r ^ a)} (h1 : D.dist {1} = 0)
    (u l : List (Fin r)) (hu : u.length = a) :
    word r D.dist (u ++ l) = D.p ⟨num u, hu ▸ num_lt u⟩ * word r D.dist l := by
  subst hu
  have h := D.dist_piece (Nat.one_le_pow _ _ hr) h1 ⟨num u, num_lt u⟩ (measurableSet_cyl l)
    (cyl_subset l)
  unfold word
  rw [cyl_append, measureReal_def]
  rw [Nat.cast_pow] at h
  rw [h, ENNReal.toReal_mul, ENNReal.toReal_ofReal (D.nonneg _), measureReal_def]

/-- The `n` base-`r` digits of `j`, first digit first. -/
def wd (hr : 0 < r) : ℕ → ℕ → List (Fin r)
  | 0, _ => []
  | n + 1, j => ⟨j / r ^ n % r, Nat.mod_lt _ hr⟩ :: wd hr n j

lemma length_wd (hr : 0 < r) (n j : ℕ) : (wd hr n j).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [wd, ih]

lemma num_wd (hr : 0 < r) (n j : ℕ) : num (wd hr n j) = j % r ^ n := by
  induction n with
  | zero => simp [wd, num, Nat.mod_one]
  | succ n ih =>
    simp only [wd, num, length_wd, ih]
    rw [Nat.mod_pow_succ]
    ring

lemma prod_wd (hr : 0 < r) (n j : ℕ) (f : Fin r → ℝ) :
    ((wd hr n j).map f).prod = ∏ i : Fin n, f ⟨j / r ^ (i : ℕ) % r, Nat.mod_lt _ hr⟩ := by
  induction n with
  | zero => simp [wd]
  | succ n ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [wd, List.map_cons, List.prod_cons, ih, Fin.val_castSucc, Fin.val_last]
    ring

/-- The unit mass on the last face. -/
noncomputable def lastDie (r : ℕ) (hr : 0 < r) : Die r where
  p j := if j = ⟨r - 1, by omega⟩ then 1 else 0
  nonneg j := by split_ifs <;> norm_num
  sum_eq_one := by simp

/-- **Target 3, the hard direction.** -/
theorem exists_root (hr : 2 ≤ r) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : Nat.Coprime a b)
    {D : Die (r ^ a)} {D' : Die (r ^ b)} (h : D.dist = D'.dist) :
    ∃ s : Die r, IsPower s a D ∧ IsPower s b D' := by
  have hqa : 2 ≤ r ^ a := hr.trans (Nat.le_self_pow (by omega) r)
  have hqb : 2 ≤ r ^ b := hr.trans (Nat.le_self_pow (by omega) r)
  by_cases h1 : D.dist {1} = 0
  · have h1' : D'.dist {1} = 0 := h ▸ h1
    have hr1 : 1 ≤ r := by omega
    set W := word r D.dist with hW
    have h0 : W [] = 1 := word_nil h1
    have hWA : ∀ u : List (Fin r), ∀ hu : u.length = a, W u = D.p ⟨num u, hu ▸ num_lt u⟩ := by
      intro u hu
      have := word_append hr1 h1 u [] hu
      rwa [List.append_nil, ← hW, h0, mul_one] at this
    have hWB : ∀ u : List (Fin r), ∀ hu : u.length = b, W u = D'.p ⟨num u, hu ▸ num_lt u⟩ := by
      intro u hu
      have := word_append hr1 h1' u [] hu
      rwa [List.append_nil, ← h, ← hW, h0, mul_one] at this
    have hprod := words_product h0 (word_add hr1 D.dist) ha hab
      (fun u l hu => by rw [hWA u hu]; exact word_append hr1 h1 u l hu)
      (fun u l hu => by
        have := word_append hr1 h1' u l hu
        rw [← h] at this
        rw [hWB u hu]; exact this)
    refine ⟨⟨fun c => W [c], fun c => measureReal_nonneg, ?_⟩, ⟨rfl, fun j => ?_⟩, rfl, fun j => ?_⟩
    · have := word_add hr1 D.dist ([] : List (Fin r))
      rw [← h0, hW, this]; rfl
    · have e := hWA (wd (by omega) a j) (length_wd _ _ _)
      rw [hprod, prod_wd] at e
      rw [e]
      congr 1
      exact Fin.ext (by simp only [num_wd]; exact (Nat.mod_eq_of_lt j.2).symm)
    · have e := hWB (wd (by omega) b j) (length_wd _ _ _)
      rw [hprod, prod_wd] at e
      rw [e]
      congr 1
      exact Fin.ext (by simp only [num_wd]; exact (Nat.mod_eq_of_lt j.2).symm)
  · -- both dice always show the last face
    set s := lastDie r (by omega) with hs
    have hsd : s.dist {1} ≠ 0 := by
      have h2 := s.dist_of_degenerate hr (j := ⟨r - 1, by omega⟩) (by simp [hs, lastDie])
      have h3 : ((r - 1 : ℕ) : ℝ) / (r - 1) = 1 := by
        have : (2 : ℝ) ≤ r := by exact_mod_cast hr
        rw [Nat.cast_sub (by omega), Nat.cast_one]
        exact div_self (by linarith)
      rw [h2, h3]
      simp
    have key : ∀ {n : ℕ}, 1 ≤ n → ∀ E : Die (r ^ n), E.dist {1} ≠ 0 → IsPower s n E := by
      intro n hn E hE
      have hq : 1 ≤ r ^ n := Nat.one_le_pow _ _ (by omega)
      have e1 := not_imp_comm.1 (E.dist_singleton_one hq) hE
      have e2 := not_imp_comm.1 ((s.pow n).dist_singleton_one hq) (by rwa [dist_pow hr s hn])
      refine ⟨rfl, fun j => ?_⟩
      rw [E.p_eq_of_one e1 e2]
      rfl
    exact ⟨s, key ha D h1, key hb D' (h ▸ h1)⟩

end Die

namespace Die

variable {q q' : ℕ} (D : Die q) (D' : Die q')

/-- The list of equal cases, first half; in the third case `a` and `b` can be taken coprime. -/
theorem cases_of_dist_eq (hq : 2 ≤ q) (hq' : 2 ≤ q') (h : D.dist = D'.dist) :
    (D.IsFair ∧ D'.IsFair) ∨
    (∃ (j : Fin q) (k : Fin q'), D.p j = 1 ∧ D'.p k = 1 ∧
      (j : ℝ) / (q - 1) = (k : ℝ) / (q' - 1)) ∨
    (∃ (r a b : ℕ) (s : Die r), 2 ≤ r ∧ 1 ≤ a ∧ 1 ≤ b ∧ Nat.Coprime a b ∧
      IsPower s a D ∧ IsPower s b D') := by
  by_cases hirr : Irrational (Real.log q / Real.log q')
  · have mixed : ∀ {q q' : ℕ} (D : Die q) (D' : Die q'), 2 ≤ q → 2 ≤ q' → D.dist = D'.dist →
        ¬ D.IsDegenerate → ¬ D'.IsDegenerate := by
      rintro q q' D D' hq hq' h hD ⟨k, hk⟩
      have h1 := D.dist_singleton hq hD ((k : ℝ) / (q' - 1))
      rw [h, D'.dist_of_degenerate hq' hk] at h1
      simp at h1
    by_cases hD : D.IsDegenerate
    · right; left
      have hD' : D'.IsDegenerate := by
        by_contra h'
        exact mixed D' D hq' hq h.symm h' hD
      obtain ⟨j, hj⟩ := hD
      obtain ⟨k, hk⟩ := hD'
      refine ⟨j, k, hj, hk, ?_⟩
      rw [D.dist_of_degenerate hq hj, D'.dist_of_degenerate hq' hk] at h
      by_contra hne
      have := congrArg (fun μ : Measure ℝ => μ {(j : ℝ) / (q - 1)}) h
      simp [Ne.symm hne] at this
    · left
      by_contra hfair
      exact D.not_singular_of_eq D' h
        (D.singular_of_irrational D' hq hq' hirr hD (mixed D D' hq hq' h hD) hfair)
  · right; right
    obtain ⟨m, n, hm, hn, hmn⟩ := exists_pow_eq_pow hq hq' hirr
    obtain ⟨r, hr, hr'⟩ := Nat.exists_eq_pow_of_pow_eq_pow (Or.inl hm.ne') hmn
    have hg : 0 < Nat.gcd m n := Nat.gcd_pos_of_pos_left _ hm
    set a := n / Nat.gcd m n with ha
    set b := m / Nat.gcd m n with hb
    have ha1 : 1 ≤ a := Nat.div_pos (Nat.gcd_le_right _ hn) hg
    have hb1 : 1 ≤ b := Nat.div_pos (Nat.gcd_le_left _ hm) hg
    have hab : Nat.Coprime a b := (Nat.coprime_div_gcd_div_gcd hg).symm
    have hr2 : 2 ≤ r := by
      by_contra hlt
      have : r ^ a ≤ 1 := Nat.pow_le_one_iff (by omega) |>.2 (by omega)
      omega
    clear_value a b
    subst hr hr'
    obtain ⟨s, h1, h2⟩ := exists_root hr2 ha1 hb1 hab h
    exact ⟨r, a, b, s, hr2, ha1, hb1, hab, h1, h2⟩

/-- **The list of equal cases.** -/
theorem dist_eq_iff (hq : 2 ≤ q) (hq' : 2 ≤ q') : D.dist = D'.dist ↔
    (D.IsFair ∧ D'.IsFair) ∨
    (∃ (j : Fin q) (k : Fin q'), D.p j = 1 ∧ D'.p k = 1 ∧
      (j : ℝ) / (q - 1) = (k : ℝ) / (q' - 1)) ∨
    (∃ (r a b : ℕ) (s : Die r), 2 ≤ r ∧ 1 ≤ a ∧ 1 ≤ b ∧ IsPower s a D ∧ IsPower s b D') := by
  constructor
  · intro h
    rcases D.cases_of_dist_eq D' hq hq' h with h | h | ⟨r, a, b, s, hr, ha, hb, _, h1, h2⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨r, a, b, s, hr, ha, hb, h1, h2⟩)
  · rintro (⟨h1, h2⟩ | ⟨j, k, hj, hk, h⟩ | ⟨r, a, b, s, hr, ha, hb, h1, h2⟩)
    · exact D.dist_eq_of_fair D' hq hq' h1 h2
    · rw [D.dist_of_degenerate hq hj, D'.dist_of_degenerate hq' hk, h]
    · rw [dist_eq_of_isPower hr ha h1, dist_eq_of_isPower hr hb h2]

/-- If `log q / log q'` is irrational, only the first two cases occur. -/
theorem dist_eq_iff_of_irrational (hq : 2 ≤ q) (hq' : 2 ≤ q')
    (hirr : Irrational (Real.log q / Real.log q')) : D.dist = D'.dist ↔
    (D.IsFair ∧ D'.IsFair) ∨
    (∃ (j : Fin q) (k : Fin q'), D.p j = 1 ∧ D'.p k = 1 ∧
      (j : ℝ) / (q - 1) = (k : ℝ) / (q' - 1)) := by
  rw [D.dist_eq_iff D' hq hq']
  refine ⟨?_, fun h => h.elim Or.inl fun h => Or.inr (Or.inl h)⟩
  rintro (h | h | ⟨r, a, b, s, hr, ha, hb, ⟨h1, -⟩, ⟨h2, -⟩⟩)
  · exact Or.inl h
  · exact Or.inr h
  · exfalso
    have hlr : Real.log r ≠ 0 := (Real.log_pos (by exact_mod_cast hr)).ne'
    have hb0 : (b : ℝ) ≠ 0 := by positivity
    refine hirr ⟨(a : ℚ) / b, ?_⟩
    rw [h1, h2]
    push_cast
    rw [Real.log_pow, Real.log_pow]
    field_simp

/-- Without "coprime" the criterion is false: `r = 2`, `a = b = 2`, and the four-sided die
`(1/2, 0, 0, 1/2)` compared with itself. -/
theorem criterion_needs_coprime :
    ∃ D : Die (2 ^ 2), ¬ ∃ s : Die 2, IsPower s 2 D ∧ IsPower s 2 D := by
  refine ⟨⟨![1/2, 0, 0, 1/2], ?_, ?_⟩, ?_⟩
  · intro j; fin_cases j <;> norm_num
  · change ∑ j : Fin 4, (![1/2, 0, 0, 1/2] : Fin 4 → ℝ) j = 1
    norm_num [Fin.sum_univ_succ]
  · rintro ⟨s, ⟨-, h⟩, -⟩
    have h0 := h (0 : Fin 4)
    have h1 := h (1 : Fin 4)
    have h3 := h (3 : Fin 4)
    simp [Fin.prod_univ_two] at h0 h1 h3
    rcases h1 with h1 | h1
    · rw [h1] at h3; norm_num at h3
    · rw [h1] at h0; norm_num at h0

theorem isPower_sixteen : IsPower four 2 sixteen := by
  refine ⟨by norm_num, fun j => ?_⟩
  fin_cases j <;> simp [sixteen, four, Fin.prod_univ_two] <;> norm_num

/-- **The exceptional example.** -/
theorem dist_sixteen : sixteen.dist = four.dist :=
  dist_eq_of_isPower (by norm_num) (by norm_num) isPower_sixteen

theorem support_sixteen (j : Fin 16) : sixteen.p j ≠ 0 ↔ j ∈ ({0, 1, 4, 5} : Finset (Fin 16)) := by
  fin_cases j <;> simp [sixteen]

end Die

/-! ## The theorems -/

theorem singular_of_irrational : Statements.SingularOfIrrational :=
  fun _ _ D D' hq hq' => D.singular_of_irrational D' hq hq'

theorem dichotomy : Statements.Dichotomy :=
  fun _ _ D D' hq hq' => D.dist_eq_or_singular D' hq hq'

theorem criterion : Statements.Criterion :=
  fun _ _ _ _ _ hr ha hb hab => ⟨Die.exists_root hr ha hb hab, fun ⟨_, h1, h2⟩ =>
    (Die.dist_eq_of_isPower hr ha h1).trans (Die.dist_eq_of_isPower hr hb h2).symm⟩

theorem criterion_needs_coprime : Statements.CriterionNeedsCoprime := Die.criterion_needs_coprime

theorem equal_cases : Statements.EqualCases :=
  fun _ _ D D' hq hq' => D.dist_eq_iff D' hq hq'

theorem equal_cases_irrational : Statements.EqualCasesIrrational :=
  fun _ _ D D' hq hq' hirr => D.dist_eq_iff_of_irrational D' hq hq' hirr

theorem example_sixteen : Statements.Example := ⟨Die.support_sixteen, Die.dist_sixteen⟩

end TwoDice

#print axioms TwoDice.singular_of_irrational
#print axioms TwoDice.dichotomy
#print axioms TwoDice.criterion
#print axioms TwoDice.criterion_needs_coprime
#print axioms TwoDice.equal_cases
#print axioms TwoDice.equal_cases_irrational
#print axioms TwoDice.example_sixteen
