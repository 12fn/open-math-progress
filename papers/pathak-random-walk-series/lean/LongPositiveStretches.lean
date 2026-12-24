/-
Long positive stretches of random walks with mean zero.

Let X 0, X 1, ... be independent and identically distributed, integrable, with mean 0, and not
almost surely 0. Let S_n be the sum of the first n of them. Then there is c > 0 such that almost
surely, for infinitely many T, S_k is at least c * sqrt T for all k from T to 3 T / 2. Hence the sum
of n^(-3/2) * max(S_n, 0) is infinite almost surely.

Main results, at the end of the file: `long_positive_stretches`, `summable_iff`, `pathak`.
The statements use only notions of Mathlib. README.md compares them with the paper.
-/
import Mathlib

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

namespace RandomWalk

/-! ## The space of sequences and the Markov property -/

section

/-- The sum of the first `n` terms. -/
def S (n : ℕ) (x : ℕ → ℝ) : ℝ := ∑ i ∈ Finset.range n, x i

/-- The sequence without its first `m` terms. -/
def sh (m : ℕ) (x : ℕ → ℝ) : ℕ → ℝ := fun i => x (m + i)

/-- `A` is a measurable event that depends only on the first `m` steps. -/
def Det (m : ℕ) (A : Set (ℕ → ℝ)) : Prop :=
  MeasurableSet A ∧ ∀ x y, (∀ i < m, x i = y i) → x ∈ A → y ∈ A

@[simp] lemma S_zero (x : ℕ → ℝ) : S 0 x = 0 := by simp [S]

lemma S_succ (n : ℕ) (x : ℕ → ℝ) : S (n + 1) x = S n x + x n := by simp [S, Finset.sum_range_succ]

lemma S_add (m k : ℕ) (x : ℕ → ℝ) : S (m + k) x = S m x + S k (sh m x) := by
  simp [S, sh, Finset.sum_range_add]

@[fun_prop] lemma measurable_S (n : ℕ) : Measurable (S n) := by unfold S; fun_prop

@[fun_prop] lemma measurable_sh (m : ℕ) : Measurable (sh m) := by unfold sh; fun_prop

lemma S_congr {n m : ℕ} (h : n ≤ m) {x y : ℕ → ℝ} (hxy : ∀ i < m, x i = y i) : S n x = S n y :=
  Finset.sum_congr rfl fun i hi => hxy i ((Finset.mem_range.1 hi).trans_le h)

lemma sh_congr {t n m : ℕ} (h : t + n ≤ m) {x y : ℕ → ℝ} (hxy : ∀ i < m, x i = y i) :
    ∀ i < n, sh t x i = sh t y i := fun i hi => hxy _ (by omega)

lemma Det.mono {m n : ℕ} (h : m ≤ n) {A : Set (ℕ → ℝ)} (hA : Det m A) : Det n A :=
  ⟨hA.1, fun x y hxy => hA.2 x y fun i hi => hxy i (by omega)⟩

lemma Det.inter {m : ℕ} {A B : Set (ℕ → ℝ)} (hA : Det m A) (hB : Det m B) : Det m (A ∩ B) :=
  ⟨hA.1.inter hB.1, fun x y hxy h => ⟨hA.2 x y hxy h.1, hB.2 x y hxy h.2⟩⟩

lemma Det.compl {m : ℕ} {A : Set (ℕ → ℝ)} (hA : Det m A) : Det m Aᶜ :=
  ⟨hA.1.compl, fun x y hxy h h' => h (hA.2 y x (fun i hi => (hxy i hi).symm) h')⟩

lemma Det.shift {t n m : ℕ} (h : t + n ≤ m) {A : Set (ℕ → ℝ)} (hA : Det n A) :
    Det m (sh t ⁻¹' A) :=
  ⟨measurable_sh t hA.1, fun _ _ hxy h' => hA.2 _ _ (sh_congr h hxy) h'⟩

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

/-- The law of a sequence of independent steps with law `μ`. -/
noncomputable abbrev W : Measure (ℕ → ℝ) := Measure.infinitePi fun _ => μ

lemma map_sh (m : ℕ) : (W μ).map (sh m) = W μ :=
  Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => μ) (add_right_injective m)

/-- The sequence with all terms from `m` on replaced by `0`. -/
def tr (m : ℕ) (x : ℕ → ℝ) : ℕ → ℝ := fun i => if i < m then x i else 0

@[fun_prop] lemma measurable_tr (m : ℕ) : Measurable (tr m) := by
  unfold tr; refine measurable_pi_iff.2 fun i => ?_
  split_ifs <;> fun_prop

lemma indep_tr_sh (m : ℕ) : IndepFun (tr m) (sh m) (W μ) := by
  have hi : iIndepFun (fun (i : ℕ) (x : ℕ → ℝ) => x i) (W μ) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => μ) (X := fun _ y => y) (fun _ => measurable_id)
  have h := indep_iSup_of_disjoint
    (m := fun i : ℕ => MeasurableSpace.comap (fun x : ℕ → ℝ => x i) inferInstance)
    (fun i => (measurable_pi_apply i).comap_le) hi (S := {i | i < m}) (T := {i | m ≤ i})
    (by rw [Set.disjoint_left]; intro i hi hi'; simp at hi hi'; omega)
  refine indep_of_indep_of_le_left (indep_of_indep_of_le_right h ?_) ?_
  · rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
    refine iSup_le fun i => ?_
    rw [MeasurableSpace.comap_comp]
    exact le_iSup₂_of_le (m + i) (by simp) le_rfl
  · rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
    refine iSup_le fun i => ?_
    rw [MeasurableSpace.comap_comp]
    by_cases hi : i < m
    · refine le_iSup₂_of_le i (by simpa) (le_of_eq ?_)
      congr 1; ext x; simp [tr, hi]
    · have : (fun b : ℕ → ℝ => b i) ∘ tr m = fun _ => 0 := by ext x; simp [tr, hi]
      rw [this, MeasurableSpace.comap_const]; exact bot_le

lemma Det.preimage_tr {m : ℕ} {A : Set (ℕ → ℝ)} (hA : Det m A) : tr m ⁻¹' A = A := by
  ext x
  constructor
  · exact hA.2 _ _ fun i hi => by simp [tr, hi]
  · exact hA.2 _ _ fun i hi => by simp [tr, hi]

lemma prob_sh (m : ℕ) {B : Set (ℕ → ℝ)} (hB : MeasurableSet B) :
    (W μ).real (sh m ⁻¹' B) = (W μ).real B := by
  rw [← map_measureReal_apply (measurable_sh m) hB, map_sh]

/-- The Markov property at a fixed time. -/
lemma markov {m : ℕ} {A B : Set (ℕ → ℝ)} (hA : Det m A) (hB : MeasurableSet B) :
    (W μ).real (A ∩ sh m ⁻¹' B) = (W μ).real A * (W μ).real B := by
  have := (indep_tr_sh μ m).measure_inter_preimage_eq_mul A B hA.1 hB
  rw [hA.preimage_tr] at this
  rw [← prob_sh μ m hB, measureReal_def, this, ENNReal.toReal_mul]
  rfl

/-- The Markov property at a bounded stopping time: `H t` is the event that the time is `t`. -/
lemma strong_markov {n : ℕ} {H : ℕ → Set (ℕ → ℝ)} (hH : ∀ t, Det t (H t))
    (hd : ∀ s t, s < t → Disjoint (H s) (H t)) {B : Set (ℕ → ℝ)} (hB : MeasurableSet B) :
    (W μ).real (⋃ t ∈ Finset.range (n + 1), H t ∩ sh t ⁻¹' B) =
      (W μ).real (⋃ t ∈ Finset.range (n + 1), H t) * (W μ).real B := by
  have hd' : Pairwise fun s t => Disjoint (H s) (H t) := by
    intro s t hst
    rcases lt_or_gt_of_ne hst with h | h
    · exact hd s t h
    · exact (hd t s h).symm
  rw [measureReal_biUnion_finset, measureReal_biUnion_finset, Finset.sum_mul]
  · exact Finset.sum_congr rfl fun t _ => markov μ (hH t) hB
  · exact fun s _ t _ hst => hd' hst
  · exact fun t _ => (hH t).1
  · exact fun s _ t _ hst => (hd' hst).mono inter_subset_left inter_subset_left
  · exact fun t _ => (hH t).1.inter (measurable_sh t hB)

/-- The first time at which the set `C` is entered is `t`. -/
def first (C : Set ℝ) (t : ℕ) : Set (ℕ → ℝ) := {x | S t x ∈ C ∧ ∀ s < t, S s x ∉ C}

lemma det_first {C : Set ℝ} (hC : MeasurableSet C) (t : ℕ) : Det t (first C t) := by
  constructor
  · have : first C t = S t ⁻¹' C ∩ ⋂ s, ⋂ (_ : s < t), (S s ⁻¹' C)ᶜ := by
      ext x; simp [first]
    rw [this]
    exact (measurable_S t hC).inter
      (MeasurableSet.iInter fun s => MeasurableSet.iInter fun _ => (measurable_S s hC).compl)
  · rintro x y hxy ⟨h1, h2⟩
    refine ⟨S_congr le_rfl hxy ▸ h1, fun s hs => S_congr hs.le hxy ▸ h2 s hs⟩

lemma disj_first (C : Set ℝ) (s t : ℕ) (h : s < t) : Disjoint (first C s) (first C t) :=
  Set.disjoint_left.2 fun _ hs ht => ht.2 s h hs.1

lemma iUnion_first (C : Set ℝ) (n : ℕ) :
    ⋃ t ∈ Finset.range (n + 1), first C t = {x | ∃ t ≤ n, S t x ∈ C} := by
  classical
  ext x
  simp only [mem_iUnion, Finset.mem_range, Nat.lt_succ_iff, exists_prop, mem_ofPred_eq]
  constructor
  · rintro ⟨t, ht, h⟩; exact ⟨t, ht, h.1⟩
  · intro h
    have h' : ∃ t, S t x ∈ C := ⟨h.choose, h.choose_spec.2⟩
    exact ⟨Nat.find h', (Nat.find_min' h' h.choose_spec.2).trans h.choose_spec.1,
      Nat.find_spec h', fun s hs => Nat.find_min h' hs⟩

/-- The walk stays at or above `-d` up to time `n`. -/
def Ige (n : ℕ) (d : ℝ) : Set (ℕ → ℝ) := {x | ∀ j ≤ n, -d ≤ S j x}
/-- The walk stays above `-d` up to time `n`. -/
def Igt (n : ℕ) (d : ℝ) : Set (ℕ → ℝ) := {x | ∀ j ≤ n, -d < S j x}
/-- The walk reaches `h` up to time `n`. -/
def Mge (n : ℕ) (h : ℝ) : Set (ℕ → ℝ) := {x | ∃ j ≤ n, h ≤ S j x}

lemma det_all {C : Set ℝ} (hC : MeasurableSet C) (n : ℕ) : Det n {x | ∀ j ≤ n, S j x ∈ C} := by
  constructor
  · have : {x | ∀ j ≤ n, S j x ∈ C} = ⋂ j, ⋂ (_ : j ≤ n), S j ⁻¹' C := by ext x; simp
    rw [this]
    exact MeasurableSet.iInter fun s => MeasurableSet.iInter fun _ => measurable_S s hC
  · exact fun x y hxy h j hj => S_congr hj hxy ▸ h j hj

lemma det_one {C : Set ℝ} (hC : MeasurableSet C) (n : ℕ) : Det n {x | S n x ∈ C} :=
  ⟨measurable_S n hC, fun x y hxy h => by
    rw [mem_ofPred_eq] at h ⊢; exact S_congr le_rfl hxy ▸ h⟩

lemma det_Ige (n : ℕ) (d : ℝ) : Det n (Ige n d) := det_all measurableSet_Ici n
lemma det_Igt (n : ℕ) (d : ℝ) : Det n (Igt n d) := det_all measurableSet_Ioi n
lemma det_Mge (n : ℕ) (h : ℝ) : Det n (Mge n h) := by
  have : Mge n h = {x | ∀ j ≤ n, S j x ∈ Iio h}ᶜ := by ext x; simp [Mge]
  rw [this]; exact (det_all measurableSet_Iio n).compl

/-- Approximation of an event by events that depend on finitely many steps. -/
lemma approx {V : Set (ℕ → ℝ)} (hV : MeasurableSet V) {ε : ℝ} (hε : 0 < ε) :
    ∃ m A, Det m A ∧ (W μ).real (symmDiff A V) < ε := by
  obtain ⟨A, hA, h⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing (μ := W μ)
    (isSetRing_measurableCylinders (α := fun _ : ℕ => ℝ))
    ⟨{univ}, by simp, by
      simp only [singleton_subset_iff]
      exact isSetAlgebra_measurableCylinders.univ_mem, by simp⟩
    generateFrom_measurableCylinders.symm hV (ENNReal.ofReal_pos.2 hε)
  obtain ⟨s, C, hC, rfl⟩ := (mem_measurableCylinders A).1 hA
  refine ⟨s.sup id + 1, _, ⟨hC.cylinder, fun x y hxy hx => ?_⟩, ?_⟩
  · rw [mem_cylinder] at hx ⊢
    convert hx using 1
    ext ⟨i, hi⟩
    exact (hxy i (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))).symm
  · exact (ENNReal.toReal_lt_of_lt_ofReal h)

end

/-! ## The criterion (Lemma 3) -/

section
variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

lemma prob_sdiff {A B : Set (ℕ → ℝ)} (hB : MeasurableSet B) :
    (W μ).real (A ∩ Bᶜ) = (W μ).real A - (W μ).real (A ∩ B) := by
  have := measureReal_inter_add_sdiff (μ := W μ) (s := A) hB
  rw [sdiff_eq] at this; linarith

/-- If every event of the past leaves the events `G i` a proportion `κ`, and the independent events
`D i` have probabilities with an infinite sum, then almost surely `G i` and `D i` occur together
infinitely often. This replaces the conditional Borel-Cantelli lemma and the zero-one law. -/
theorem restart {n : ℕ → ℕ} (hn : ∀ i, 3 * n i ≤ n (i + 1)) (hn0 : ∀ i, 0 < n i)
    {G D : ℕ → Set (ℕ → ℝ)} (hG : ∀ i, Det (n i) (G i)) (hD : ∀ i, Det (2 * n i) (D i))
    {p : ℕ → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp : ∀ i, p i ≤ (W μ).real (D i)) (hs : ¬ Summable p)
    {κ : ℝ} (hκ : 0 < κ)
    (h : ∀ m A, Det m A → 0 < (W μ).real A →
      ∀ᶠ i in atTop, κ * (W μ).real A ≤ (W μ).real (A ∩ G i)) :
    ∀ᵐ x ∂(W μ), ∀ N, ∃ i ≥ N, x ∈ G i ∧ sh (n i) x ∈ D i := by
  set E : ℕ → Set (ℕ → ℝ) := fun i => G i ∩ sh (n i) ⁻¹' D i with hE
  have hEd : ∀ i, Det (n (i + 1)) (E i) := fun i =>
    ((hG i).mono (by have := hn i; omega)).inter ((hD i).shift (by have := hn i; omega))
  have hUm : ∀ N, MeasurableSet (⋃ i ≥ N, E i) := fun N =>
    MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => (hEd i).1
  have hmono : StrictMono n := strictMono_nat_of_lt_succ fun i => by
    have := hn i; have := hn0 i; omega
  -- the first step: a proportion of every past event
  have step1 : ∀ m A, Det m A → ∀ N, κ / 2 * (W μ).real A ≤ (W μ).real (A ∩ ⋃ i ≥ N, E i) := by
    intro m A hA N
    rcases (measureReal_nonneg (μ := W μ) (s := A)).eq_or_lt with h0 | hpos
    · rw [← h0, mul_zero]; exact measureReal_nonneg
    by_contra hlt
    push Not at hlt
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.1
      ((h m A hA hpos).and ((eventually_ge_atTop N).and (eventually_ge_atTop m)))
    let U : ℕ → Set (ℕ → ℝ) := fun k => Nat.rec A (fun k V => V ∩ (E (N₁ + k))ᶜ) k
    have hU1 : ∀ k, U (k + 1) = U k ∩ (E (N₁ + k))ᶜ := fun k => rfl
    have hUd : ∀ k, Det (n (N₁ + k)) (U k) := by
      intro k
      induction k with
      | zero => exact hA.mono ((hN₁ N₁ le_rfl).2.2.trans (hmono.id_le _))
      | succ k ih =>
        rw [hU1]
        exact (ih.mono (hmono.monotone (by omega))).inter ((hEd _).compl)
    have hsub : ∀ k, A ⊆ U k ∪ (A ∩ ⋃ i ≥ N, E i) := by
      intro k
      induction k with
      | zero => exact subset_union_left
      | succ k ih =>
        intro x hx
        rcases ih hx with h1 | h1
        · by_cases hxE : x ∈ E (N₁ + k)
          · refine Or.inr ⟨hx, mem_iUnion₂.2 ⟨N₁ + k, ?_, hxE⟩⟩
            exact (hN₁ _ (Nat.le_add_right _ _)).2.1
          · exact Or.inl ⟨h1, hxE⟩
        · exact Or.inr h1
    have hstep : ∀ k, (W μ).real (U (k + 1)) ≤
        (W μ).real (U k) - κ / 2 * (W μ).real A * p (N₁ + k) := by
      intro k
      rw [hU1, prob_sdiff μ (hEd _).1]
      have h1 : (W μ).real (U k ∩ E (N₁ + k)) =
          (W μ).real (U k ∩ G (N₁ + k)) * (W μ).real (D (N₁ + k)) := by
        rw [← markov μ ((hUd k).inter (hG _)) (hD _).1, hE]
        simp only [inter_assoc]
      have h2 : (W μ).real (A ∩ G (N₁ + k)) ≤
          (W μ).real (U k ∩ G (N₁ + k)) + (W μ).real (A ∩ ⋃ i ≥ N, E i) := by
        refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
        rintro x ⟨hx, hx'⟩
        rcases hsub k hx with h3 | h3
        · exact Or.inl ⟨h3, hx'⟩
        · exact Or.inr h3
      have h3 := (hN₁ (N₁ + k) (Nat.le_add_right _ _)).1
      have h4 : κ / 2 * (W μ).real A ≤ (W μ).real (U k ∩ G (N₁ + k)) := by linarith
      rw [h1]
      have := mul_le_mul h4 (hp (N₁ + k)) (hp0 _) measureReal_nonneg
      linarith
    have hsum : ∀ k, κ / 2 * (W μ).real A * ∑ j ∈ Finset.range k, p (N₁ + j) ≤
        1 - (W μ).real (U k) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, mul_add]; linarith [hstep k]
    apply hs
    rw [← summable_nat_add_iff N₁]
    have hc : 0 < κ / 2 * (W μ).real A := by positivity
    refine summable_of_sum_range_le (c := 1 / (κ / 2 * (W μ).real A)) (fun i => hp0 _) fun k => ?_
    rw [le_div_iff₀ hc, mul_comm]
    have h5 := hsum k
    simp only [add_comm N₁] at h5
    linarith [measureReal_nonneg (μ := W μ) (s := U k)]
  -- the second step: the same for infinitely many
  set V : Set (ℕ → ℝ) := ⋂ N, ⋃ i ≥ N, E i with hV
  have hVm : MeasurableSet V := MeasurableSet.iInter hUm
  have step2 : ∀ m A, Det m A → κ / 2 * (W μ).real A ≤ (W μ).real (A ∩ V) := by
    intro m A hA
    have ht : Tendsto (fun N => (W μ).real (A ∩ ⋃ i ≥ N, E i)) atTop (𝓝 ((W μ).real (A ∩ V))) := by
      rw [hV, inter_iInter]
      refine (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
        (tendsto_measure_iInter_atTop (fun N => (hA.1.inter (hUm N)).nullMeasurableSet) ?_
          ⟨0, measure_ne_top _ _⟩)
      intro N N' hNN x hx
      obtain ⟨i, hi, hx'⟩ := mem_iUnion₂.1 hx.2
      exact ⟨hx.1, mem_iUnion₂.2 ⟨i, le_trans hNN hi, hx'⟩⟩
    exact ge_of_tendsto' ht (step1 m A hA)
  -- the third step
  have step3 : (W μ).real Vᶜ = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) measureReal_nonneg
    have hc : 0 < 2 / κ + 1 := by positivity
    obtain ⟨m, A, hA, hAV⟩ := approx μ hVm.compl (div_pos hε hc)
    have h1 : (W μ).real (A ∩ V) ≤ (W μ).real (symmDiff A Vᶜ) := by
      refine measureReal_mono ?_
      rintro x ⟨hx, hx'⟩
      exact Or.inl ⟨hx, fun h => h hx'⟩
    have h2 : (W μ).real Vᶜ ≤ (W μ).real A + (W μ).real (symmDiff A Vᶜ) := by
      refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
      intro x hx
      by_cases hxA : x ∈ A
      · exact Or.inl hxA
      · exact Or.inr (Or.inr ⟨hx, hxA⟩)
    have h3 := step2 m A hA
    have h4 : (W μ).real A ≤ 2 / κ * (W μ).real (symmDiff A Vᶜ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hκ]; linarith
    have h5 : (W μ).real (symmDiff A Vᶜ) * (2 / κ + 1) < ε := (lt_div_iff₀ hc).1 hAV
    linarith
  have h6 : (W μ) Vᶜ = 0 := by
    rwa [measureReal_def, ENNReal.toReal_eq_zero_iff, or_iff_left (measure_ne_top _ _)] at step3
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h6] with x hx N
  have hx' : x ∈ V := not_not.1 hx
  obtain ⟨i, hi, h7⟩ := mem_iUnion₂.1 (mem_iInter.1 hx' N)
  exact ⟨i, hi, h7⟩

/-- The walk rises by `4 d` within `n` steps and then does not lose more than `d` for `n` steps. -/
def Dn (n : ℕ) (d : ℝ) : Set (ℕ → ℝ) :=
  ⋃ t ∈ Finset.range (n + 1), first (Ici (4 * d)) t ∩ sh t ⁻¹' Ige n d

lemma det_Dn (n : ℕ) (d : ℝ) : Det (2 * n) (Dn n d) := by
  have h : ∀ t ∈ Finset.range (n + 1), Det (2 * n) (first (Ici (4 * d)) t ∩ sh t ⁻¹' Ige n d) := by
    intro t ht
    have := Finset.mem_range.1 ht
    exact ((det_first measurableSet_Ici t).mono (by omega)).inter ((det_Ige n d).shift (by omega))
  refine ⟨Finset.measurableSet_biUnion _ fun t ht => (h t ht).1, fun x y hxy hx => ?_⟩
  obtain ⟨t, ht, hx⟩ := mem_iUnion₂.1 hx
  exact mem_iUnion₂.2 ⟨t, ht, (h t ht).2 x y hxy hx⟩

lemma prob_Dn (n : ℕ) (d : ℝ) :
    (W μ).real (Dn n d) = (W μ).real (Mge n (4 * d)) * (W μ).real (Ige n d) := by
  rw [Dn, strong_markov μ (det_first measurableSet_Ici) (disj_first _) (det_Ige n d).1,
    iUnion_first]
  rfl

/-- The walk is at least `c √T` from the time `T` to the time `3 T / 2`. -/
def Plateau (c : ℝ) (T : ℕ) (x : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, T ≤ k → 2 * k ≤ 3 * T → c * √T ≤ S k x

/-- Lemma 3 of the paper. -/
theorem criterion {a c : ℝ} (ha : 0 < a) (hc : 0 < c) {n : ℕ → ℕ} (hn : ∀ i, 3 * n i ≤ n (i + 1))
    (hn0 : ∀ i, 0 < n i) {d : ℕ → ℝ} (hd : ∀ i, c * √(n i) ≤ d i)
    (hI : ∀ i, a ≤ (W μ).real (Ige (n i) (d i)))
    (hs : ¬ Summable fun i => (W μ).real (Mge (n i) (4 * d i))) :
    ∀ᵐ x ∂(W μ), ∃ᶠ T in atTop, Plateau (c / 2) T x := by
  have hmono : StrictMono n := strictMono_nat_of_lt_succ fun i => by
    have := hn i; have := hn0 i; omega
  have hdt : Tendsto d atTop atTop := by
    refine tendsto_atTop_mono hd (Tendsto.const_mul_atTop hc ?_)
    exact Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hmono.tendsto_atTop)
  have key := restart μ hn hn0 (G := fun i => {x | S (n i) x ∈ Ici (-(2 * d i))})
    (D := fun i => Dn (n i) (d i)) (fun i => det_one measurableSet_Ici _) (fun i => det_Dn _ _)
    (p := fun i => a * (W μ).real (Mge (n i) (4 * d i)))
    (fun i => mul_nonneg ha.le measureReal_nonneg)
    (fun i => by
      rw [prob_Dn, mul_comm]; exact mul_le_mul_of_nonneg_left (hI i) measureReal_nonneg)
    (fun h => hs ((summable_mul_left_iff ha.ne').1 h)) (κ := a / 2) (by positivity) ?_
  · filter_upwards [key] with x hx
    rw [frequently_atTop]
    intro N
    obtain ⟨i, hi, hG, hD⟩ := hx N
    obtain ⟨t, ht, ⟨h1, -⟩, h2⟩ := mem_iUnion₂.1 hD
    have ht' := Finset.mem_range.1 ht
    have hNi : i ≤ n i := hmono.id_le i
    refine ⟨n i + t, by omega, fun k hk hk' => ?_⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    have h3 := h2 j (by omega)
    have h1' : 4 * d i ≤ S t (sh (n i) x) := h1
    have hG' : -(2 * d i) ≤ S (n i) x := hG
    rw [S_add, S_add]
    have h4 : sh (n i + t) x = sh t (sh (n i) x) := by ext l; simp [sh, add_assoc]
    rw [h4]
    have h5 : √((n i + t : ℕ) : ℝ) ≤ 2 * √(n i) := by
      rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
      have : n i + t ≤ 4 * n i := by omega
      calc ((n i + t : ℕ) : ℝ) ≤ ((4 * n i : ℕ) : ℝ) := by exact_mod_cast this
        _ = _ := by push_cast; ring
    have h6 := mul_le_mul_of_nonneg_left h5 (half_pos hc).le
    linarith [hd i]
  · intro m A hA hpos
    -- the start of the walk is negligible
    obtain ⟨R, hR⟩ : ∃ R : ℕ, (W μ).real A / 2 ≤ (W μ).real (A ∩ {x | S m x ∈ Ici (-(R : ℝ))}) := by
      have hu : A = ⋃ R : ℕ, A ∩ {x | S m x ∈ Ici (-(R : ℝ))} := by
        rw [← inter_iUnion]
        refine (inter_eq_left.2 fun x _ => mem_iUnion.2 ?_).symm
        obtain ⟨R, hR⟩ := exists_nat_ge (-S m x)
        exact ⟨R, by simp only [mem_ofPred_eq, mem_Ici]; linarith⟩
      have ht : Tendsto (fun R : ℕ => (W μ).real (A ∩ {x | S m x ∈ Ici (-(R : ℝ))})) atTop
          (𝓝 ((W μ).real A)) := by
        nth_rw 2 [hu]
        refine (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop ?_)
        intro R R' hRR x hx
        refine ⟨hx.1, ?_⟩
        have h1 : -(R : ℝ) ≤ S m x := hx.2
        have h2 : (R : ℝ) ≤ R' := by exact_mod_cast hRR
        change -(R' : ℝ) ≤ S m x
        linarith
      exact ((tendsto_order.1 ht).1 _ (half_lt_self hpos)).exists.imp fun _ h => h.le
    filter_upwards [hdt.eventually_ge_atTop (R : ℝ), eventually_ge_atTop m] with i hi him
    have hmi : m ≤ n i := him.trans (hmono.id_le i)
    calc a / 2 * (W μ).real A = (W μ).real A / 2 * a := by ring
      _ ≤ (W μ).real (A ∩ {x | S m x ∈ Ici (-(R : ℝ))}) * (W μ).real (Ige (n i) (d i)) :=
          mul_le_mul hR (hI i) ha.le measureReal_nonneg
      _ = _ := (markov μ (hA.inter (det_one measurableSet_Ici m)) (det_Ige _ _).1).symm
      _ ≤ _ := by
        refine measureReal_mono ?_
        rintro x ⟨⟨hx, h1⟩, h2⟩
        refine ⟨hx, ?_⟩
        have h1' : -(R : ℝ) ≤ S m x := h1
        have h3 := h2 (n i - m) (by omega)
        change -(2 * d i) ≤ S (n i) x
        have h4 := S_add m (n i - m) x
        rw [Nat.add_sub_cancel' hmi] at h4
        linarith

/-- Infinitely many plateaus make the series diverge. -/
lemma not_summable_of_plateau {c : ℝ} (hc : 0 < c) {x : ℕ → ℝ}
    (h : ∃ᶠ T in atTop, Plateau c T x) :
    ¬ Summable fun n : ℕ => (n : ℝ) ^ (-(3 / 2) : ℝ) * max 0 (S n x) := by
  intro hs
  set f := fun n : ℕ => (n : ℝ) ^ (-(3 / 2) : ℝ) * max 0 (S n x) with hf
  have hf0 : ∀ n, 0 ≤ f n := fun n => by positivity
  have ht := tendsto_sum_nat_add f
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ht.eventually_lt_const (show (0 : ℝ) < c / 8 by positivity))
  obtain ⟨T, hT, hP⟩ := frequently_atTop.1 h (N + 1)
  have h1 := hN T (by omega)
  have h2 : ∑ j ∈ Finset.range (T / 2 + 1), f (j + T) ≤ ∑' j, f (j + T) :=
    ((summable_nat_add_iff T).2 hs).sum_le_tsum _ fun _ _ => hf0 _
  have hT0 : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have h3 : ∀ j ∈ Finset.range (T / 2 + 1), c / 4 / T ≤ f (j + T) := by
    intro j hj
    have hj' := Finset.mem_range.1 hj
    have h4 := hP (j + T) (by omega) (by omega)
    have hk0 : (0 : ℝ) < ((j + T : ℕ) : ℝ) := by exact_mod_cast (show 0 < j + T by omega)
    have hk : ((j + T : ℕ) : ℝ) ≤ 2 * T := by exact_mod_cast (show j + T ≤ 2 * T by omega)
    have h5 : (4 * (T : ℝ) * √T)⁻¹ ≤ ((j + T : ℕ) : ℝ) ^ (-(3 / 2) : ℝ) := by
      rw [Real.rpow_neg hk0.le]
      refine inv_anti₀ (Real.rpow_pos_of_pos hk0 _) ?_
      have h7 : √((j + T : ℕ) : ℝ) ≤ 2 * √T := by
        rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt hT0.le]; linarith
      calc ((j + T : ℕ) : ℝ) ^ (3 / 2 : ℝ) = ((j + T : ℕ) : ℝ) * √((j + T : ℕ) : ℝ) := by
            rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hk0, Real.rpow_one,
              ← Real.sqrt_eq_rpow]
        _ ≤ (2 * T) * (2 * √T) := mul_le_mul hk h7 (Real.sqrt_nonneg _) (by positivity)
        _ = _ := by ring
    calc c / 4 / T = (4 * (T : ℝ) * √T)⁻¹ * (c * √T) := by
          have : √(T : ℝ) ≠ 0 := (Real.sqrt_pos.2 hT0).ne'
          field_simp
      _ ≤ _ := by
          refine mul_le_mul h5 (h4.trans (le_max_right _ _)) (by positivity) (by positivity)
  have h6 := Finset.card_nsmul_le_sum _ _ _ h3
  rw [Finset.card_range, nsmul_eq_mul] at h6
  have h7 : (T : ℝ) / 2 ≤ ((T / 2 + 1 : ℕ) : ℝ) := by
    have : T ≤ 2 * (T / 2 + 1) := by omega
    have : (T : ℝ) ≤ 2 * ((T / 2 + 1 : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have h8 : c / 8 ≤ ((T / 2 + 1 : ℕ) : ℝ) * (c / 4 / T) := by
    calc c / 8 = (T : ℝ) / 2 * (c / 4 / T) := by field_simp; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_right h7 (by positivity)
  linarith

end

/-! ## Concentration (Lemma 4) -/

section
variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

lemma charFun_normSq (t : ℝ) :
    ‖charFun μ t‖ ^ 2 = ∫ z, Real.cos (t * (z.1 - z.2)) ∂(μ.prod μ) := by
  have h1 : (charFun μ t) * (starRingEnd ℂ) (charFun μ t) =
      ∫ z, Complex.exp ((t * (z.1 - z.2) : ℝ) * Complex.I) ∂(μ.prod μ) := by
    rw [← charFun_neg, charFun_apply_real, charFun_apply_real, ← integral_prod_mul]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [← Complex.exp_add]
    congr 1; push_cast; ring
  have hint : Integrable (fun z : ℝ × ℝ => Complex.exp ((t * (z.1 - z.2) : ℝ) * Complex.I))
      (μ.prod μ) := by
    refine Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun z => ?_)
    rw [Complex.norm_exp_ofReal_mul_I]
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at h1
  have h2 := congrArg Complex.re h1
  rw [Complex.ofReal_re] at h2
  rw [h2, ← RCLike.re_eq_complex_re, ← integral_re hint]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [RCLike.re_eq_complex_re, Complex.exp_ofReal_mul_I_re]

/-- Two independent copies of a variable that is not constant differ with positive probability. -/
lemma exists_diff (h : ∀ a, ¬ ∀ᵐ x ∂μ, x = a) :
    ∃ k : ℕ, 0 < (μ.prod μ) {z | 1 / ((k : ℝ) + 1) ≤ |z.1 - z.2| ∧ |z.1 - z.2| ≤ k + 1} := by
  by_contra hk
  push Not at hk
  have h0 : ∀ᵐ z ∂(μ.prod μ), z.1 = z.2 := by
    have h1 : ∀ᵐ z ∂(μ.prod μ), ∀ k : ℕ,
        ¬ (1 / ((k : ℝ) + 1) ≤ |z.1 - z.2| ∧ |z.1 - z.2| ≤ (k : ℝ) + 1) := by
      refine ae_all_iff.2 fun k => ?_
      exact measure_eq_zero_iff_ae_notMem.1 (le_antisymm (hk k) zero_le)
    filter_upwards [h1] with z hz
    by_contra hne
    have hpos : 0 < |z.1 - z.2| := abs_pos.2 (sub_ne_zero.2 hne)
    obtain ⟨k₁, hk₁⟩ := exists_nat_one_div_lt hpos
    obtain ⟨k₂, hk₂⟩ := exists_nat_ge |z.1 - z.2|
    refine hz (max k₁ k₂) ⟨le_trans ?_ hk₁.le, ?_⟩
    · have : (k₁ : ℝ) ≤ (max k₁ k₂ : ℕ) := by exact_mod_cast le_max_left _ _
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    · have : (k₂ : ℝ) ≤ (max k₁ k₂ : ℕ) := by exact_mod_cast le_max_right _ _
      linarith
  obtain ⟨a, ha⟩ := (Measure.ae_ae_of_ae_prod h0).exists
  refine h a ?_
  filter_upwards [ha] with x hx using hx.symm

lemma charFun_bound (h : ∀ a, ¬ ∀ᵐ x ∂μ, x = a) :
    ∃ s > 0, ∃ t₀ > 0, ∀ t : ℝ, |t| ≤ t₀ → ‖charFun μ t‖ ≤ Real.exp (-(s * t ^ 2)) := by
  obtain ⟨k, hk⟩ := exists_diff μ h
  set B : Set (ℝ × ℝ) := {z | 1 / ((k : ℝ) + 1) ≤ |z.1 - z.2| ∧ |z.1 - z.2| ≤ k + 1} with hB
  have hd : Measurable fun z : ℝ × ℝ => |z.1 - z.2| := by fun_prop
  have hBm : MeasurableSet B :=
    (measurableSet_le measurable_const hd).inter (measurableSet_le hd measurable_const)
  have hβ : 0 < (μ.prod μ).real B := ENNReal.toReal_pos hk.ne' (measure_ne_top _ _)
  have hk0 : (0 : ℝ) < k + 1 := by positivity
  set q : ℝ := 2 / Real.pi ^ 2 * (1 / ((k : ℝ) + 1)) ^ 2 with hq
  have hq0 : 0 < q := by have := Real.pi_pos; positivity
  refine ⟨q * (μ.prod μ).real B / 2, by positivity, 1 / (k + 1), by positivity, fun t ht => ?_⟩
  refine abs_le_of_sq_le_sq' ?_ (Real.exp_pos _).le |>.2
  have h1 : ‖charFun μ t‖ ^ 2 ≤ 1 - q * t ^ 2 * (μ.prod μ).real B := by
    rw [charFun_normSq]
    have h2 : ∫ z, (1 - B.indicator (fun _ => q * t ^ 2) z) ∂(μ.prod μ) =
        1 - q * t ^ 2 * (μ.prod μ).real B := by
      rw [integral_sub (integrable_const _) ((integrable_const _).indicator hBm),
        integral_indicator_const _ hBm]
      simp [mul_comm]
    rw [← h2]
    refine integral_mono ?_ ((integrable_const _).sub ((integrable_const _).indicator hBm)) ?_
    · refine Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun z => ?_)
      exact Real.abs_cos_le_one _
    · intro z
      by_cases hz : z ∈ B
      · simp only [indicator_of_mem hz]
        have h3 : |t * (z.1 - z.2)| ≤ 1 := by
          rw [abs_mul]
          calc |t| * |z.1 - z.2| ≤ 1 / (k + 1) * (k + 1) :=
                mul_le_mul ht hz.2 (abs_nonneg _) (by positivity)
            _ = 1 := by field_simp
        have h4 := Real.cos_le_one_sub_mul_cos_sq (h3.trans (by linarith [Real.pi_gt_three]))
        refine h4.trans (sub_le_sub_left ?_ _)
        have h5 : (1 / ((k : ℝ) + 1)) ^ 2 ≤ (z.1 - z.2) ^ 2 := by
          rw [← sq_abs (z.1 - z.2)]
          exact pow_le_pow_left₀ (by positivity) hz.1 2
        rw [hq, mul_pow]
        have h6 : 0 ≤ 2 / Real.pi ^ 2 * t ^ 2 := by positivity
        nlinarith [mul_le_mul_of_nonneg_left h5 h6]
      · simp only [indicator_of_notMem hz, sub_zero]
        exact Real.cos_le_one _
  refine h1.trans ?_
  rw [← Real.exp_nat_mul]
  have := Real.add_one_le_exp (-(q * t ^ 2 * (μ.prod μ).real B))
  refine le_trans (by linarith) (this.trans (le_of_eq ?_))
  congr 1; push_cast; ring

/-- Every step has the law `μ`. -/
lemma integral_step {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (n : ℕ) {f : ℝ → F}
    (hf : AEStronglyMeasurable f μ) : ∫ x, f (x n) ∂(W μ) = ∫ y, f y ∂μ := by
  have h := Measure.infinitePi_map_eval (fun _ : ℕ => μ) n
  have h2 := integral_map (μ := W μ) (φ := fun x : ℕ → ℝ => x n) (f := f)
    (measurable_pi_apply n).aemeasurable (by rw [h]; exact hf)
  rw [h] at h2
  exact h2.symm

/-- The characteristic function of `S n`. -/
lemma integral_exp_S (n : ℕ) (t : ℝ) :
    ∫ x, Complex.exp (t * S n x * Complex.I) ∂(W μ) = charFun μ t ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have m1 : Measurable fun y : ℕ → ℝ => Complex.exp (t * S n y * Complex.I) := by fun_prop
    have m2 : Measurable fun y : ℕ → ℝ => Complex.exp (t * y 0 * Complex.I) := by fun_prop
    have h1 : IndepFun (fun x => Complex.exp (t * S n (tr n x) * Complex.I))
        (fun x => Complex.exp (t * sh n x 0 * Complex.I)) (W μ) :=
      (indep_tr_sh μ n).comp m1 m2
    have h2 := h1.integral_fun_mul_eq_mul_integral
      (m1.comp (measurable_tr n)).aestronglyMeasurable
      (m2.comp (measurable_sh n)).aestronglyMeasurable
    have h3 : ∀ x, S n (tr n x) = S n x := fun x =>
      S_congr le_rfl fun i hi => by simp [tr, hi]
    simp only [h3, ih] at h2
    simp only [sh, add_zero] at h2
    rw [integral_step μ n (f := fun y => Complex.exp (t * y * Complex.I)) (by fun_prop),
      ← charFun_apply_real] at h2
    rw [pow_succ, ← h2]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [S_succ, ← Complex.exp_add]
    congr 1; push_cast; ring

lemma smoothing (n : ℕ) {r : ℝ} (hr : 0 < r) :
    Real.exp (-(1 / 2)) * (W μ).real {x | |S n x| ≤ r} ≤
      ∫ z, ‖charFun μ (z / r)‖ ^ n ∂(gaussianReal 0 1) := by
  have h1 : ∫ x, Complex.exp (-((S n x / r : ℝ) : ℂ) ^ 2 / 2) ∂(W μ) =
      ∫ z, charFun μ (z / r) ^ n ∂(gaussianReal 0 1) := by
    simp_rw [← integral_exp_S]
    rw [integral_integral_swap]
    · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      have := charFun_gaussianReal (μ := 0) (v := 1) (S n x / r)
      rw [charFun_apply_real] at this
      simp only
      convert this.symm using 2
      · push_cast; ring_nf
      · ext z; push_cast; ring_nf
    · refine Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun z => ?_)
      simp only [Function.uncurry]
      rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  have h2 : ∫ x, Real.exp (-(S n x / r) ^ 2 / 2) ∂(W μ) ≤
      ∫ z, ‖charFun μ (z / r)‖ ^ n ∂(gaussianReal 0 1) := by
    calc _ ≤ ‖∫ x, Real.exp (-(S n x / r) ^ 2 / 2) ∂(W μ)‖ := Real.le_norm_self _
      _ = ‖∫ z, charFun μ (z / r) ^ n ∂(gaussianReal 0 1)‖ := by
        rw [← h1, ← Complex.norm_real, ← integral_complex_ofReal]; push_cast; rfl
      _ ≤ _ := by
        refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
        simp only [norm_pow]
  refine le_trans ?_ h2
  have hm : MeasurableSet {x : ℕ → ℝ | |S n x| ≤ r} := measurableSet_le (by fun_prop) (by fun_prop)
  rw [mul_comm, ← smul_eq_mul, ← integral_indicator_const _ hm]
  refine integral_mono ((integrable_const _).indicator hm) ?_ fun x => ?_
  · refine Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, Real.abs_exp, Real.exp_le_one_iff]
    nlinarith [sq_nonneg (S n x / r)]
  · by_cases hx : x ∈ {x : ℕ → ℝ | |S n x| ≤ r}
    · simp only [indicator_of_mem hx]
      refine Real.exp_le_exp.2 ?_
      have h3 : |S n x / r| ≤ 1 := by rw [abs_div, abs_of_pos hr, div_le_one hr]; exact hx
      have := (sq_le_one_iff_abs_le_one _).2 h3
      linarith
    · simp only [indicator_of_notMem hx]; positivity

/-- Lemma 4 of the paper, in the form in which it is used. -/
theorem concentration (h : ∀ a, ¬ ∀ᵐ x ∂μ, x = a) {ε : ℝ} (hε : 0 < ε) :
    ∃ c > 0, ∀ᶠ n : ℕ in atTop, (W μ).real {x | |S n x| ≤ c * √n} ≤ ε := by
  obtain ⟨s, hs, t₀, ht₀, hφ⟩ := charFun_bound μ h
  set γ := gaussianReal 0 1
  set ε' := Real.exp (-(1 / 2)) * ε with hε'
  have hε0 : 0 < ε' := by positivity
  have hlim : Tendsto (fun k : ℕ => ∫ z, Real.exp (-(s * z ^ 2 * (k : ℝ) ^ 2)) ∂γ) atTop (𝓝 0) := by
    rw [← integral_zero ℝ ℝ (μ := γ)]
    refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun k => by fun_prop)
      (integrable_const _) (fun k => Eventually.of_forall fun z => ?_) ?_
    · rw [Real.norm_eq_abs, Real.abs_exp, Real.exp_le_one_iff, neg_nonpos]; positivity
    · have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
      filter_upwards [Measure.ae_ne (gaussianReal 0 1) 0] with z hz
      have hz2 : 0 < s * z ^ 2 := by positivity
      refine Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_
      exact Tendsto.const_mul_atTop hz2
        ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop)
  obtain ⟨k, hk, hk0⟩ := ((hlim.eventually_lt_const (half_pos hε0)).and
    (eventually_gt_atTop 0)).exists
  have hk0' : (0 : ℝ) < k := by exact_mod_cast hk0
  have hsq : Integrable (fun z : ℝ => z ^ 2) γ := (memLp_id_gaussianReal 2).integrable_sq
  set M := ∫ z, z ^ 2 ∂γ with hM
  have hlim2 : Tendsto (fun n : ℕ => M * (k : ℝ) ^ 2 / t₀ ^ 2 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  refine ⟨1 / k, by positivity, ?_⟩
  filter_upwards [hlim2.eventually_lt_const (half_pos hε0), eventually_gt_atTop 0] with n hn hn0
  have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hr : 0 < 1 / (k : ℝ) * √n := by positivity
  have h1 := smoothing μ n hr
  have hr2 : (1 / (k : ℝ) * √n) ^ 2 = n / (k : ℝ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hn0'.le]; field_simp
  have hi1 : Integrable (fun z => Real.exp (-(s * z ^ 2 * (k : ℝ) ^ 2))) γ := by
    refine Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, Real.abs_exp, Real.exp_le_one_iff, neg_nonpos]; positivity
  have hi2 : Integrable (fun z : ℝ => z ^ 2 * ((k : ℝ) ^ 2 / t₀ ^ 2 / n)) γ := hsq.mul_const _
  have h2 : ∫ z, ‖charFun μ (z / (1 / (k : ℝ) * √n))‖ ^ n ∂γ ≤
      ∫ z, (Real.exp (-(s * z ^ 2 * (k : ℝ) ^ 2)) + z ^ 2 * ((k : ℝ) ^ 2 / t₀ ^ 2 / n)) ∂γ := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun z => by positivity) (hi1.add hi2)
      (Eventually.of_forall fun z => ?_)
    simp only
    set r := 1 / (k : ℝ) * √n
    by_cases hz : |z / r| ≤ t₀
    · refine le_add_of_le_of_nonneg ?_ (by positivity)
      calc ‖charFun μ (z / r)‖ ^ n ≤ Real.exp (-(s * (z / r) ^ 2)) ^ n :=
            pow_le_pow_left₀ (norm_nonneg _) (hφ _ hz) n
        _ = _ := by
          rw [← Real.exp_nat_mul, div_pow, hr2]; congr 1; field_simp
    · push Not at hz
      refine le_add_of_nonneg_of_le (Real.exp_pos _).le ?_
      refine (pow_le_one₀ (norm_nonneg _) (norm_charFun_le_one _)).trans ?_
      have h3 : t₀ ^ 2 ≤ (z / r) ^ 2 := by
        rw [← sq_abs (z / r)]; exact pow_le_pow_left₀ ht₀.le hz.le 2
      rw [div_pow, hr2] at h3
      have h4 : 1 ≤ z ^ 2 / (n / (k : ℝ) ^ 2) / t₀ ^ 2 := by
        rwa [le_div_iff₀ (by positivity), one_mul]
      refine h4.trans (le_of_eq ?_)
      field_simp
  rw [integral_add hi1 hi2, integral_mul_const, ← hM] at h2
  have h3 : M * ((k : ℝ) ^ 2 / t₀ ^ 2 / n) = M * (k : ℝ) ^ 2 / t₀ ^ 2 / n := by ring
  rw [h3] at h2
  have h4 := h1.trans h2
  have h5 : Real.exp (-(1 / 2)) * (W μ).real {x | |S n x| ≤ 1 / k * √n} ≤
      Real.exp (-(1 / 2)) * ε := by rw [← hε']; linarith
  exact le_of_mul_le_mul_left h5 (Real.exp_pos _)

end

/-! ## Case A and Lemma 5 -/

section
variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

/-! ### Case A -/

lemma exists_seq {P : ℕ → Prop} (h : ∀ N, ∃ n ≥ N, P n) :
    ∃ m : ℕ → ℕ, (∀ i, 3 * m i ≤ m (i + 1)) ∧ (∀ i, 0 < m i) ∧ ∀ i, P (m i) := by
  choose f hf hP using h
  let m : ℕ → ℕ := fun i => Nat.rec (f 1) (fun _ k => f (3 * k)) i
  have hm : ∀ i, 3 * m i ≤ m (i + 1) := fun i => hf (3 * m i)
  refine ⟨m, hm, fun i => ?_, fun i => ?_⟩
  · induction i with
    | zero => exact hf 1
    | succ i ih => have := hm i; omega
  · cases i with
    | zero => exact hP 1
    | succ i => exact hP _

/-- Case A: the walk stays above `-c √n` with probability at least `δ`, for infinitely many `n`. -/
theorem caseA {δ c : ℝ} (hδ : 0 < δ) (hc : 0 < c)
    (h1 : ∃ᶠ n : ℕ in atTop, δ ≤ (W μ).real (Ige n (c * √n)))
    (h2 : ∀ᶠ n : ℕ in atTop, (W μ).real {x | |S n x| ≤ 2 * c * √n} ≤ δ / 2) :
    ∃ c' > 0, ∀ᵐ x ∂(W μ), ∃ᶠ T in atTop, Plateau c' T x := by
  obtain ⟨m, hm, hm0, hm12⟩ := exists_seq (frequently_atTop.1 (h1.and_eventually h2))
  have hm1 := fun i => (hm12 i).1
  have hm2 := fun i => (hm12 i).2
  -- the walk stays above `-c √n` and ends above `2 c √n`
  let J : ℕ → Set (ℕ → ℝ) := fun n => Ige n (c * √n) ∩ {x | S n x ∈ Ioi (2 * c * √n)}
  have hJd : ∀ n, Det n (J n) := fun n => (det_Ige _ _).inter (det_one measurableSet_Ioi n)
  have hJ : ∀ i, δ / 2 ≤ (W μ).real (J (m i)) := by
    intro i
    have h4 : (W μ).real (Ige (m i) (c * √(m i))) ≤
        (W μ).real (J (m i)) + (W μ).real {x | |S (m i) x| ≤ 2 * c * √(m i)} := by
      refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
      intro x hx
      by_cases hS : 2 * c * √(m i) < S (m i) x
      · exact Or.inl ⟨hx, hS⟩
      · refine Or.inr (abs_le.2 ⟨?_, not_lt.1 hS⟩)
        have h5 := hx (m i) le_rfl
        have : 0 ≤ c * √(m i) := by positivity
        linarith
    linarith [hm1 i, hm2 i]
  have hJJ : ∀ i, (δ / 2) ^ 2 ≤ (W μ).real (J (m i) ∩ sh (m i) ⁻¹' J (m i)) := by
    intro i
    rw [markov μ (hJd _) (hJd _).1, sq]
    exact mul_le_mul (hJ i) (hJ i) (by positivity) measureReal_nonneg
  have hM : ∀ i, (δ / 2) ^ 2 ≤ (W μ).real (Mge (2 * m i) (4 * (c * √(m i)))) := by
    intro i
    refine (hJJ i).trans (measureReal_mono ?_)
    rintro x ⟨⟨-, h5⟩, -, h6⟩
    have h5' : 2 * c * √(m i) < S (m i) x := h5
    have h6' : 2 * c * √(m i) < S (m i) (sh (m i) x) := h6
    refine ⟨2 * m i, le_rfl, ?_⟩
    rw [two_mul, S_add]; linarith
  have hI : ∀ i, (δ / 2) ^ 2 ≤ (W μ).real (Ige (2 * m i) (c * √(m i))) := by
    intro i
    refine (hJJ i).trans (measureReal_mono ?_)
    rintro x ⟨⟨h4, h5⟩, h6, -⟩ j hj
    have h5' : 2 * c * √(m i) < S (m i) x := h5
    rcases le_total j (m i) with hjm | hjm
    · exact h4 j hjm
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hjm
      rw [S_add]
      have := h6 k (by omega)
      have : 0 ≤ c * √(m i) := by positivity
      linarith
  refine ⟨c / 2 / 2, by positivity, criterion μ (a := (δ / 2) ^ 2) (c := c / 2) (by positivity)
    (by positivity) (n := fun i => 2 * m i) (fun i => by have := hm i; omega)
    (fun i => by have := hm0 i; omega) (d := fun i => c * √(m i)) (fun i => ?_) hI
    (fun hs => ?_)⟩
  · have h5 : √((2 * m i : ℕ) : ℝ) ≤ 2 * √(m i) := by
      rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
      push_cast; nlinarith [(m i).cast_nonneg (α := ℝ)]
    have := mul_le_mul_of_nonneg_left h5 (half_pos hc).le
    linarith
  · have := ge_of_tendsto' hs.tendsto_atTop_zero hM
    have : 0 < (δ / 2) ^ 2 := by positivity
    linarith

/-! ### Lemma 5 -/

omit [IsProbabilityMeasure μ] in
lemma Igt_nonpos (n : ℕ) {u : ℝ} (hu : u ≤ 0) : (W μ).real (Igt n u) = 0 := by
  have : Igt n u = ∅ := by
    ext x; simp only [Igt, mem_ofPred_eq, mem_empty_iff_false, iff_false]
    intro h; have := h 0 (Nat.zero_le _); rw [S_zero] at this; linarith
  rw [this, measureReal_empty]

/-- One trial: go on until the walk is at or below `-b`, and at most for `n` steps. -/
lemma trial (n k : ℕ) (b u : ℝ) :
    (W μ).real (Igt ((k + 1) * n) u) ≤ (W μ).real (Igt (k * n) (u - b)) +
      (W μ).real (Igt n b) * (W μ).real (Igt (k * n) (u + 4 * b)) + (W μ).real (Mge n (4 * b)) := by
  have hN : (k + 1) * n = n + k * n := by ring
  have h1 : Igt ((k + 1) * n) u ⊆
      ((⋃ t ∈ Finset.range (n + 1), first (Iic (-b)) t ∩ sh t ⁻¹' Igt (k * n) (u - b)) ∪
        (Igt n b ∩ sh n ⁻¹' Igt (k * n) (u + 4 * b))) ∪ Mge n (4 * b) := by
    intro x hx
    by_cases hM : x ∈ Mge n (4 * b)
    · exact Or.inr hM
    refine Or.inl ?_
    by_cases hI : x ∈ Igt n b
    · refine Or.inr ⟨hI, fun j hj => ?_⟩
      have h2 := hx (n + j) (by omega)
      rw [S_add] at h2
      have h3 : S n x < 4 * b := not_le.1 fun h => hM ⟨n, le_rfl, h⟩
      linarith
    · refine Or.inl ?_
      have h4 : x ∈ {x | ∃ t ≤ n, S t x ∈ Iic (-b)} := by
        simp only [Igt, mem_ofPred_eq, not_forall, not_lt] at hI
        obtain ⟨t, ht, h⟩ := hI
        exact ⟨t, ht, h⟩
      rw [← iUnion_first] at h4
      obtain ⟨t, ht, h5⟩ := mem_iUnion₂.1 h4
      refine mem_iUnion₂.2 ⟨t, ht, h5, fun j hj => ?_⟩
      have := Finset.mem_range.1 ht
      have h2 := hx (t + j) (by omega)
      rw [S_add] at h2
      have h6 : S t x ≤ -b := h5.1
      linarith
  refine (measureReal_mono h1).trans ((measureReal_union_le _ _).trans ?_)
  refine add_le_add_left ((measureReal_union_le _ _).trans ?_) _
  rw [strong_markov μ (det_first measurableSet_Iic) (disj_first _) (det_Igt _ _).1,
    markov μ (det_Igt _ _) (det_Igt _ _).1]
  exact add_le_add_left (mul_le_of_le_one_left measureReal_nonneg measureReal_le_one) _

/-- Lemma 5 (i): eight trials. -/
lemma eight_trials (n : ℕ) (b : ℝ) :
    (W μ).real (Igt (8 * n) (3 * b)) ≤
      18 * (W μ).real (Igt n b) * ((W μ).real (Igt n b) + (W μ).real (Mge n (4 * b))) +
        3 * (W μ).real (Mge n (4 * b)) := by
  set e := (W μ).real (Igt n b)
  set p := (W μ).real (Mge n (4 * b))
  have he : 0 ≤ e := measureReal_nonneg
  have h1 : ∀ k : ℕ, (W μ).real (Igt (k * n) (k * b)) ≤ k * (e + p) := by
    intro k
    induction k with
    | zero => rw [Igt_nonpos μ _ (by simp)]; simp
    | succ k ih =>
      have h2 := trial μ n k b (((k + 1 : ℕ) : ℝ) * b)
      have h3 : ((k + 1 : ℕ) : ℝ) * b - b = k * b := by push_cast; ring
      rw [h3] at h2
      have h4 : e * (W μ).real (Igt (k * n) (((k + 1 : ℕ) : ℝ) * b + 4 * b)) ≤ e :=
        mul_le_of_le_one_right he measureReal_le_one
      push_cast at h2 h4 ⊢
      linarith
  have h6 := trial μ n 5 b b
  have h7 := trial μ n 6 b (2 * b)
  have h8 := trial μ n 7 b (3 * b)
  rw [sub_self, Igt_nonpos μ _ le_rfl] at h6
  have g5 := mul_le_mul_of_nonneg_left (h1 5) he
  have g6 := mul_le_mul_of_nonneg_left (h1 6) he
  have g7 := mul_le_mul_of_nonneg_left (h1 7) he
  norm_num at h6 h7 h8 g5 g6 g7
  rw [show b + 4 * b = 5 * b by ring] at h6
  rw [show 2 * b - b = b by ring, show 2 * b + 4 * b = 6 * b by ring] at h7
  rw [show 3 * b - b = 2 * b by ring, show 3 * b + 4 * b = 7 * b by ring] at h8
  linarith

/-- The tail integral `E (X - u)⁺`. -/
noncomputable def g (u : ℝ) : ℝ := ∫ y, max (y - u) 0 ∂μ

variable {μ}

lemma integrable_g (hi : Integrable id μ) (u : ℝ) : Integrable (fun y => max (y - u) 0) μ :=
  (hi.sub (integrable_const u)).pos_part

omit [IsProbabilityMeasure μ] in
lemma g_nonneg (u : ℝ) : 0 ≤ g μ u := integral_nonneg fun _ => le_max_right _ _

lemma g_anti (hi : Integrable id μ) : Antitone (g μ) := fun u v huv =>
  integral_mono (integrable_g hi v) (integrable_g hi u) fun y =>
    max_le_max (by linarith) le_rfl

omit [IsProbabilityMeasure μ] in
lemma g_tendsto (hi : Integrable id μ) : Tendsto (g μ) atTop (𝓝 0) := by
  rw [← integral_zero ℝ ℝ (μ := μ)]
  refine tendsto_integral_filter_of_dominated_convergence (fun y => |y|)
    (Eventually.of_forall fun u => by fun_prop) ?_ hi.abs (Eventually.of_forall fun y => ?_)
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
    refine Eventually.of_forall fun y => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith [le_abs_self y]) (abs_nonneg _)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop y] with u hu
    exact (max_eq_right (by linarith)).symm

lemma g_diff (hi : Integrable id μ) {u v : ℝ} (huv : u ≤ v) :
    g μ u ≤ g μ v + (v - u) * μ.real (Ici u) := by
  have h1 : ∫ y, (max (y - v) 0 + (Ici u).indicator (fun _ => v - u) y) ∂μ =
      g μ v + (v - u) * μ.real (Ici u) := by
    rw [integral_add (integrable_g hi v) ((integrable_const _).indicator measurableSet_Ici),
      integral_indicator_const _ measurableSet_Ici, smul_eq_mul, mul_comm]
    rfl
  rw [← h1]
  refine integral_mono (integrable_g hi u)
    ((integrable_g hi v).add ((integrable_const _).indicator measurableSet_Ici)) fun y => ?_
  by_cases hy : y ∈ Ici u
  · simp only [indicator_of_mem hy]
    refine max_le ?_ (add_nonneg (le_max_right _ _) (by linarith))
    linarith [le_max_left (y - v) 0]
  · simp only [indicator_of_notMem hy, add_zero]
    exact (max_eq_right (by linarith [not_le.1 (show ¬ u ≤ y from hy)])).le.trans (le_max_right _ _)

/-- The walk is in `(-b, 4 b)` up to time `j`. -/
def Al (b : ℝ) (j : ℕ) : Set (ℕ → ℝ) := {x | ∀ s ≤ j, S s x ∈ Ioo (-b) (4 * b)}

/-- The walk, stopped when it leaves `(-b, 4 b)`. -/
noncomputable def Z (b : ℝ) (n : ℕ) (x : ℕ → ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, (Al b j).indicator (fun _ => (1 : ℝ)) x * x j

lemma integrable_step (hi : Integrable id μ) (j : ℕ) : Integrable (fun x : ℕ → ℝ => x j) (W μ) :=
  (measurePreserving_eval_infinitePi (fun _ : ℕ => μ) j).integrable_comp_of_integrable hi

lemma integrable_Z_term (hi : Integrable id μ) (b : ℝ) (j : ℕ) :
    Integrable (fun x : ℕ → ℝ => (Al b j).indicator (fun _ => (1 : ℝ)) x * x j) (W μ) := by
  refine (integrable_step hi j).bdd_mul (c := 1) ?_ (Eventually.of_forall fun x => ?_)
  · exact (measurable_const.indicator (det_all measurableSet_Ioo j).1).aestronglyMeasurable
  · by_cases hx : x ∈ Al b j <;> simp [hx]

/-- Optional stopping, for this case. -/
lemma integral_Z (hi : Integrable id μ) (h0 : ∫ y, y ∂μ = 0) (b : ℝ) (n : ℕ) :
    ∫ x, Z b n x ∂(W μ) = 0 := by
  unfold Z
  rw [integral_finsetSum _ fun j _ => integrable_Z_term hi b j]
  refine Finset.sum_eq_zero fun j _ => ?_
  have m1 : Measurable ((Al b j).indicator fun _ : ℕ → ℝ => (1 : ℝ)) :=
    measurable_const.indicator (det_all measurableSet_Ioo j).1
  have m2 : Measurable fun y : ℕ → ℝ => y 0 := measurable_pi_apply 0
  have h1 := (indep_tr_sh μ j).comp m1 m2
  have h2 := h1.integral_mul_eq_mul_integral (m1.comp (measurable_tr j)).aestronglyMeasurable
    (m2.comp (measurable_sh j)).aestronglyMeasurable
  have h3 : ∫ x, ((fun y : ℕ → ℝ => y 0) ∘ sh j) x ∂(W μ) = 0 := by
    rw [← h0]; exact integral_step μ j (f := fun y => y) (by fun_prop)
  rw [h3, mul_zero] at h2
  rw [← h2]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have h4 : (Al b j).indicator (fun _ : ℕ → ℝ => (1 : ℝ)) (tr j x) =
      (Al b j).indicator (fun _ => (1 : ℝ)) x := by
    have : tr j ⁻¹' Al b j = Al b j := (det_all measurableSet_Ioo j).preimage_tr
    rw [← indicator_comp_right (f := tr j) (g := fun _ => (1 : ℝ)), this]; rfl
  simp only [Pi.mul_apply, Function.comp, h4]
  rfl

/-- The stopped walk is at `S t` for a time `t`: the time `n`, or the time of the exit. -/
lemma Z_cases {b : ℝ} (hb : 0 < b) (n : ℕ) (x : ℕ → ℝ) :
    (x ∈ Al b n ∧ Z b n x = S n x) ∨ ∃ t < n, x ∈ Al b t ∧
      S (t + 1) x ∉ Ioo (-b) (4 * b) ∧ Z b n x = S (t + 1) x ∧ x ∉ Al b n := by
  induction n with
  | zero =>
    refine Or.inl ⟨fun s hs => ?_, by simp [Z]⟩
    rw [Nat.le_zero.1 hs, S_zero]
    exact ⟨by linarith, by linarith⟩
  | succ n ih =>
    have hZ : Z b (n + 1) x = Z b n x + (Al b n).indicator (fun _ => (1 : ℝ)) x * x n := by
      simp [Z, Finset.sum_range_succ]
    rcases ih with ⟨h1, h2⟩ | ⟨t, ht, h1, h2, h3, h4⟩
    · have h5 : Z b (n + 1) x = S (n + 1) x := by
        rw [hZ, h2, indicator_of_mem h1, one_mul, S_succ]
      by_cases h6 : S (n + 1) x ∈ Ioo (-b) (4 * b)
      · refine Or.inl ⟨fun s hs => ?_, h5⟩
        rcases Nat.le_succ_iff.1 hs with h | rfl
        · exact h1 s h
        · exact h6
      · exact Or.inr ⟨n, Nat.lt_succ_self n, h1, h6, h5, fun h => h6 (h _ le_rfl)⟩
    · refine Or.inr ⟨t, by omega, h1, h2, ?_, fun h => h4 fun s hs => h s (by omega)⟩
      rw [hZ, h3, indicator_of_notMem h4, zero_mul, add_zero]

/-- Lemma 5 (ii). -/
lemma jumps_balance (hi : Integrable id μ) (h0 : ∫ y, y ∂μ = 0) {b : ℝ} (hb : 0 < b) (n : ℕ) :
    b * (1 - 7 * ((W μ).real (Igt n b) + (W μ).real (Mge n (4 * b)))) ≤ n * g μ (2 * b) := by
  have mI := (det_Igt n b).1
  have mM := (det_Mge n (4 * b)).1
  have hp : ∀ x : ℕ → ℝ, Z b n x ≤ -b + ((Igt n b).indicator (fun _ => 7 * b) x +
      (Mge n (4 * b)).indicator (fun _ => 7 * b) x) +
        ∑ j ∈ Finset.range n, max (x j - 2 * b) 0 := by
    intro x
    have hsum : 0 ≤ ∑ j ∈ Finset.range n, max (x j - 2 * b) 0 :=
      Finset.sum_nonneg fun _ _ => le_max_right _ _
    have i1 : 0 ≤ (Igt n b).indicator (fun _ => 7 * b) x :=
      indicator_nonneg (fun _ _ => by positivity) x
    have i2 : 0 ≤ (Mge n (4 * b)).indicator (fun _ => 7 * b) x :=
      indicator_nonneg (fun _ _ => by positivity) x
    rcases Z_cases hb n x with ⟨h1, h2⟩ | ⟨t, ht, h1, h2, h3, -⟩
    · have h4 : x ∈ Igt n b := fun j hj => (h1 j hj).1
      rw [indicator_of_mem h4, h2]
      linarith [(h1 n le_rfl).2]
    · rw [h3]
      by_cases h5 : S (t + 1) x ≤ -b
      · linarith
      · have h6 : 4 * b ≤ S (t + 1) x := by
          by_contra h7
          exact h2 ⟨not_le.1 h5, not_le.1 h7⟩
        have h7 : x ∈ Mge n (4 * b) := ⟨t + 1, ht, h6⟩
        have h8 : max (x t - 2 * b) 0 ≤ ∑ j ∈ Finset.range n, max (x j - 2 * b) 0 :=
          Finset.single_le_sum (f := fun j => max (x j - 2 * b) 0)
            (fun _ _ => le_max_right _ _) (Finset.mem_range.2 ht)
        rw [indicator_of_mem h7, S_succ]
        linarith [(h1 t le_rfl).2, le_max_left (x t - 2 * b) 0]
  have j1 : Integrable (Z b n) (W μ) := integrable_finsetSum _ fun j _ => integrable_Z_term hi b j
  have j2 : Integrable ((Igt n b).indicator fun _ => 7 * b) (W μ) :=
    (integrable_const _).indicator mI
  have j3 : Integrable ((Mge n (4 * b)).indicator fun _ => 7 * b) (W μ) :=
    (integrable_const _).indicator mM
  have j4 : ∀ j ∈ Finset.range n, Integrable (fun x : ℕ → ℝ => max (x j - 2 * b) 0) (W μ) :=
    fun j _ => ((integrable_step hi j).sub (integrable_const _)).pos_part
  have h1 := integral_mono j1 (((integrable_const (-b)).add (j2.add j3)).add
    (integrable_finsetSum _ j4)) hp
  rw [integral_Z hi h0, integral_add' ((integrable_const (-b)).add (j2.add j3))
    (integrable_finsetSum _ j4), integral_add' (integrable_const (-b)) (j2.add j3),
    integral_add' j2 j3, integral_indicator_const _ mI, integral_indicator_const _ mM,
    integral_finsetSum _ j4, integral_const, probReal_univ, one_smul] at h1
  have h2 : ∀ j ∈ Finset.range n, ∫ x : ℕ → ℝ, max (x j - 2 * b) 0 ∂(W μ) = g μ (2 * b) :=
    fun j _ => integral_step μ j (f := fun y => max (y - 2 * b) 0) (by fun_prop)
  rw [Finset.sum_congr rfl h2, Finset.sum_const, Finset.card_range, nsmul_eq_mul, smul_eq_mul,
    smul_eq_mul] at h1
  linarith

/-- Lemma 5 (iii). -/
lemma few_jumps (b : ℝ) (n : ℕ) :
    n * (μ.real (Ici (5 * b)) * ((W μ).real (Ige n b) - (W μ).real (Mge n (4 * b)))) ≤
      (W μ).real (Mge n (4 * b)) := by
  set A : ℕ → Set (ℕ → ℝ) := fun j => {x | ∀ s ≤ j, S s x ∈ Ico (-b) (4 * b)} with hA
  have mB : MeasurableSet {y : ℕ → ℝ | y 0 ∈ Ici (5 * b)} := measurable_pi_apply 0 measurableSet_Ici
  set E : ℕ → Set (ℕ → ℝ) := fun j => A j ∩ sh j ⁻¹' {y | y 0 ∈ Ici (5 * b)} with hE
  have hA' : ∀ j, Det j (A j) := fun j => det_all measurableSet_Ico j
  have hEj : ∀ j x, x ∈ E j → 4 * b ≤ S (j + 1) x := by
    rintro j x ⟨h1, h2⟩
    have h3 : 5 * b ≤ x (j + 0) := h2
    rw [S_succ]; rw [add_zero] at h3; linarith [(h1 j le_rfl).1]
  have hdis : ∀ i j, i < j → Disjoint (E i) (E j) := fun i j hij =>
    Set.disjoint_left.2 fun x hi hj => absurd (hEj i x hi) (not_le.2 (hj.1 (i + 1) hij).2)
  have hdis' : (↑(Finset.range n) : Set ℕ).PairwiseDisjoint E := by
    intro i _ j _ hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hdis i j h
    · exact (hdis j i h).symm
  have hsub : ⋃ j ∈ Finset.range n, E j ⊆ Mge n (4 * b) := by
    intro x hx
    obtain ⟨j, hj, hx⟩ := mem_iUnion₂.1 hx
    exact ⟨j + 1, Finset.mem_range.1 hj, hEj j x hx⟩
  have h1 := measureReal_mono (μ := W μ) hsub
  rw [measureReal_biUnion_finset hdis' fun j _ => (hA' j).1.inter (measurable_sh j mB)] at h1
  refine le_trans ?_ h1
  rw [← nsmul_eq_mul]
  nth_rw 1 [← Finset.card_range n]
  refine Finset.card_nsmul_le_sum _ _ _ fun j hj => ?_
  have h2 : (W μ).real {y : ℕ → ℝ | y 0 ∈ Ici (5 * b)} = μ.real (Ici (5 * b)) := by
    have h := Measure.infinitePi_map_eval (fun _ : ℕ => μ) 0
    have h' := map_measureReal_apply (μ := W μ) (measurable_pi_apply 0)
      (measurableSet_Ici (a := 5 * b))
    rw [h] at h'
    exact h'.symm
  rw [hE]
  simp only
  rw [markov μ (hA' j) mB, h2, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ measureReal_nonneg
  have h3 : (W μ).real (Ige n b) ≤ (W μ).real (A j) + (W μ).real (Mge n (4 * b)) := by
    refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
    intro x hx
    by_cases hM : x ∈ Mge n (4 * b)
    · exact Or.inr hM
    · have := Finset.mem_range.1 hj
      exact Or.inl fun s hs => ⟨hx s (by omega), not_le.1 fun h => hM ⟨s, by omega, h⟩⟩
  linarith

end

/-! ## Case B and the end of the proof -/

section
variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- The depth `b` of the paper: a quantile of the minimum of the walk up to time `n`. -/
lemma exists_depth (n : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ b, δ ≤ (W μ).real (Ige n b) ∧ (W μ).real (Igt n b) ≤ δ := by
  set F : ℝ → ℝ := fun b => (W μ).real (Ige n b) with hF
  have hmono : ∀ {b b' : ℝ}, b ≤ b' → Ige n b ⊆ Ige n b' := fun h x hx j hj => by
    linarith [hx j hj]
  set Q : Set ℝ := {b | δ ≤ F b} with hQ
  have hbdd : BddBelow Q := by
    refine ⟨0, fun b hb => ?_⟩
    by_contra hneg
    have : Ige n b = ∅ := by
      ext x; simp only [Ige, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro h; have := h 0 (Nat.zero_le _); rw [S_zero] at this; linarith [not_le.1 hneg]
    have h2 : δ ≤ F b := hb
    simp only [hF, this, measureReal_empty] at h2
    linarith
  have hne : Q.Nonempty := by
    have hu : (univ : Set (ℕ → ℝ)) = ⋃ R : ℕ, Ige n R := by
      refine (eq_univ_of_forall fun x => mem_iUnion.2 ?_).symm
      obtain ⟨R, hR⟩ := exists_nat_ge (∑ j ∈ Finset.range (n + 1), |S j x|)
      refine ⟨R, fun j hj => ?_⟩
      have := Finset.single_le_sum (f := fun j => |S j x|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
      linarith [neg_abs_le (S j x)]
    have ht : Tendsto (fun R : ℕ => F R) atTop (𝓝 1) := by
      rw [← probReal_univ (μ := W μ), hu]
      refine (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop ?_)
      exact fun R R' h => hmono (by exact_mod_cast h)
    obtain ⟨R, hR⟩ := (ht.eventually_const_lt hδ1).exists
    exact ⟨R, hR.le⟩
  refine ⟨sInf Q, ?_, ?_⟩
  · have hu : Ige n (sInf Q) = ⋂ k : ℕ, Ige n (sInf Q + 1 / ((k : ℝ) + 1)) := by
      refine Subset.antisymm (subset_iInter fun k => hmono ?_) fun x hx j hj => ?_
      · have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        linarith
      · refine le_of_forall_pos_le_add fun ε hε => ?_
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
        linarith [mem_iInter.1 hx k j hj]
    have ht : Tendsto (fun k : ℕ => F (sInf Q + 1 / ((k : ℝ) + 1))) atTop
        (𝓝 ((W μ).real (Ige n (sInf Q)))) := by
      rw [hu]
      refine (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iInter_atTop
        (fun k => (det_Ige _ _).1.nullMeasurableSet) ?_ ⟨0, measure_ne_top _ _⟩)
      refine fun k k' h => hmono ?_
      have : (k : ℝ) ≤ k' := by exact_mod_cast h
      have := one_div_le_one_div_of_le (show (0 : ℝ) < k + 1 by positivity)
        (show (k : ℝ) + 1 ≤ k' + 1 by linarith)
      linarith
    refine ge_of_tendsto' ht fun k => ?_
    obtain ⟨b, hb, hb'⟩ := exists_lt_of_csInf_lt hne
      (show sInf Q < sInf Q + 1 / ((k : ℝ) + 1) by
        linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity])
    exact le_trans hb (measureReal_mono (hmono hb'.le))
  · have hu : Igt n (sInf Q) = ⋃ k : ℕ, Ige n (sInf Q - 1 / ((k : ℝ) + 1)) := by
      refine Subset.antisymm (fun x hx => mem_iUnion.2 ?_) (iUnion_subset fun k x hx j hj => ?_)
      · have hx' : ∀ j ∈ Finset.range (n + 1), 0 < S j x + sInf Q := fun j hj => by
          linarith [hx j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))]
        obtain ⟨j₀, hj₀, hmin⟩ := Finset.exists_min_image (Finset.range (n + 1))
          (fun j => S j x + sInf Q) ⟨0, by simp⟩
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt (hx' j₀ hj₀)
        refine ⟨k, fun j hj => ?_⟩
        linarith [hmin j (Finset.mem_range.2 (Nat.lt_succ_of_le hj))]
      · linarith [hx j hj, show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
    have ht : Tendsto (fun k : ℕ => F (sInf Q - 1 / ((k : ℝ) + 1))) atTop
        (𝓝 ((W μ).real (Igt n (sInf Q)))) := by
      rw [hu]
      refine (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop ?_)
      refine fun k k' h => hmono ?_
      have : (k : ℝ) ≤ k' := by exact_mod_cast h
      have := one_div_le_one_div_of_le (show (0 : ℝ) < k + 1 by positivity)
        (show (k : ℝ) + 1 ≤ k' + 1 by linarith)
      linarith
    refine le_of_tendsto' ht fun k => ?_
    have h1 : sInf Q - 1 / ((k : ℝ) + 1) ∉ Q := fun h => by
      linarith [csInf_le hbdd h, show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
    exact (not_le.1 h1).le

/-- A nonnegative sequence with `G i ≤ (1 + C p i) G (i + 1)` and `∑ p i < ∞` that tends to `0`
is `0`. -/
lemma eq_zero_of_slow {G p : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C) (hG : ∀ i, 0 ≤ G i) (hp : ∀ i, 0 ≤ p i)
    (hs : Summable p) (h : ∀ i, G i ≤ (1 + C * p i) * G (i + 1)) (ht : Tendsto G atTop (𝓝 0)) :
    G 0 ≤ 0 := by
  have h1 : ∀ k, G 0 ≤ Real.exp (C * ∑ j ∈ Finset.range k, p j) * G k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      refine ih.trans ?_
      rw [Finset.sum_range_succ, mul_add, Real.exp_add, mul_assoc]
      refine mul_le_mul_of_nonneg_left ((h k).trans ?_) (Real.exp_pos _).le
      refine mul_le_mul_of_nonneg_right ?_ (hG _)
      linarith [Real.add_one_le_exp (C * p k)]
  have h2 : ∀ k, G 0 ≤ Real.exp (C * ∑' j, p j) * G k := fun k =>
    (h1 k).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_left (hs.sum_le_tsum _ fun j _ => hp j) hC)) (hG k))
  have h3 := ht.const_mul (Real.exp (C * ∑' j, p j))
  rw [mul_zero] at h3
  exact ge_of_tendsto' h3 h2

/-- Case B: the walk goes below `-c √n` with probability more than `99/100` for all large `n`. -/
theorem caseB (hi : Integrable id μ) (h0 : ∫ y, y ∂μ = 0) {c : ℝ} (hc : 0 < c) {N : ℕ}
    (hN : ∀ n ≥ N, (W μ).real (Ige n (c * √n)) < 1 / 100) :
    ∃ c' > 0, ∀ᵐ x ∂(W μ), ∃ᶠ T in atTop, Plateau c' T x := by
  choose b hb1 hb2 using fun n => exists_depth (μ := μ) n (δ := 1 / 100) (by norm_num) (by norm_num)
  have hbc : ∀ n ≥ N, c * √n ≤ b n := by
    intro n hn
    by_contra h
    refine absurd (hN n hn) (not_lt.2 ((hb1 n).trans (measureReal_mono fun x hx j hj => ?_)))
    linarith [hx j hj, not_le.1 h]
  set ν : ℕ → ℕ := fun i => 8 ^ (i + N) with hν
  have hνN : ∀ i, N ≤ ν i := fun i =>
    (Nat.le_add_left N i).trans (Nat.lt_pow_self (by norm_num)).le
  have hν1 : ∀ i, ν (i + 1) = 8 * ν i := fun i => by simp only [hν]; ring
  have hν0 : ∀ i, 0 < ν i := fun i => by positivity
  set B : ℕ → ℝ := fun i => b (ν i) with hB
  have hBc : ∀ i, c * √(ν i) ≤ B i := fun i => hbc _ (hνN i)
  have hB0 : ∀ i, 0 < B i := fun i => by
    have : (0 : ℝ) < ν i := by exact_mod_cast hν0 i
    exact lt_of_lt_of_le (by positivity) (hBc i)
  set p : ℕ → ℝ := fun i => (W μ).real (Mge (ν i) (4 * B i)) with hp
  have hp0 : ∀ i, 0 ≤ p i := fun i => measureReal_nonneg
  by_cases hs : Summable p
  swap
  · exact ⟨c / 2, by positivity, criterion μ (a := 1 / 100) (by norm_num) hc
      (fun i => by rw [hν1]; omega) hν0 hBc (fun i => hb1 _) hs⟩
  exfalso
  obtain ⟨i₀, hi₀⟩ := eventually_atTop.1
    (hs.tendsto_atTop_zero.eventually_le_const (show (0 : ℝ) < 1 / 3200 by norm_num))
  -- Step 1
  have s1 : ∀ i ≥ i₀, 3 * B i ≤ B (i + 1) := by
    intro i hi'
    by_contra h
    have h1 := hb1 (ν (i + 1))
    have h2 := eight_trials μ (ν i) (B i)
    have h3 : (W μ).real (Ige (ν (i + 1)) (b (ν (i + 1)))) ≤
        (W μ).real (Igt (8 * ν i) (3 * B i)) := by
      rw [← hν1]
      refine measureReal_mono fun x hx j hj => ?_
      linarith [hx j hj, not_le.1 h]
    have h4 := hb2 (ν i)
    have h5 := hi₀ i hi'
    have h6 : (0 : ℝ) ≤ (W μ).real (Igt (ν i) (B i)) := measureReal_nonneg
    have h7 := mul_le_mul h4 (add_le_add h4 h5) (add_nonneg h6 (hp0 i)) (by norm_num)
    simp only [hp, hB] at h2 h5 h7
    linarith
  -- Step 2
  have s2 : ∀ i ≥ i₀, B i ≤ 2 * (ν i * g μ (2 * B i)) := by
    intro i hi'
    have h1 := jumps_balance hi h0 (hB0 i) (ν i)
    have h4 := hb2 (ν i)
    have h5 := hi₀ i hi'
    have h6 : B i * (1 / 2) ≤ B i * (1 - 7 * ((W μ).real (Igt (ν i) (B i)) +
        (W μ).real (Mge (ν i) (4 * B i)))) := by
      refine mul_le_mul_of_nonneg_left ?_ (hB0 i).le
      simp only [hp, hB] at h5 ⊢
      linarith
    linarith
  -- Step 3
  have s3 : ∀ i ≥ i₀, ν i * μ.real (Ici (5 * B i)) ≤ 200 * p i := by
    intro i hi'
    have h1 := few_jumps (μ := μ) (B i) (ν i)
    have h4 := hb1 (ν i)
    have h5 := hi₀ i hi'
    have h6 : (0 : ℝ) ≤ ν i * μ.real (Ici (5 * B i)) := by positivity
    have h7 := mul_le_mul_of_nonneg_left (show (1 / 200 : ℝ) ≤ (W μ).real (Ige (ν i) (B i)) -
      (W μ).real (Mge (ν i) (4 * B i)) by simp only [hp, hB] at h5 ⊢; linarith) h6
    simp only [hp]
    linarith
  -- Step 4
  have hBt : Tendsto B atTop atTop := by
    refine tendsto_atTop_mono hBc (Tendsto.const_mul_atTop hc ?_)
    refine Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp ?_)
    exact tendsto_atTop_mono (fun i => (Nat.le_add_right i N).trans
      (Nat.lt_pow_self (by norm_num)).le) tendsto_id
  have s4 : ∀ i ≥ i₀, g μ (5 * B i) ≤ (1 + 51200 * p i) * g μ (5 * B (i + 1)) := by
    intro i hi'
    have h1 := s1 i hi'
    have h2 := s1 (i + 1) (by omega)
    have h3 := s2 (i + 2) (by omega)
    have h4 := s3 i hi'
    have b0 := hB0 i
    have b1 := hB0 (i + 1)
    have h5 := g_diff hi (show 5 * B i ≤ 2 * B (i + 2) by linarith)
    have h6 := g_anti hi (show 5 * B (i + 1) ≤ 2 * B (i + 2) by linarith)
    set q := μ.real (Ici (5 * B i)) with hq
    have q0 : 0 ≤ q := measureReal_nonneg
    set γ := g μ (2 * B (i + 2))
    have g0 : 0 ≤ γ := g_nonneg _
    have hν2 : (ν (i + 2) : ℝ) = 64 * ν i := by
      rw [hν1, hν1]; push_cast; ring
    rw [hν2] at h3
    calc g μ (5 * B i) ≤ γ + (2 * B (i + 2) - 5 * B i) * q := h5
      _ ≤ γ + (2 * (2 * (64 * ν i * γ))) * q := by
        gcongr; linarith
      _ = γ + 256 * γ * (ν i * q) := by ring
      _ ≤ γ + 256 * γ * (200 * p i) := by gcongr
      _ = (1 + 51200 * p i) * γ := by ring
      _ ≤ _ := by
        have := hp0 i
        gcongr
  have h1 := eq_zero_of_slow (G := fun i => g μ (5 * B (i + i₀))) (p := fun i => p (i + i₀))
    (C := 51200) (by norm_num) (fun i => g_nonneg _) (fun i => hp0 _)
    ((summable_nat_add_iff i₀).2 hs)
    (fun i => by have := s4 (i + i₀) (by omega); rwa [show i + 1 + i₀ = i + i₀ + 1 by omega])
    ((g_tendsto hi).comp (Tendsto.const_mul_atTop (by norm_num)
      (hBt.comp (tendsto_add_atTop_nat i₀))))
  simp only [zero_add] at h1
  have h2 := s1 i₀ le_rfl
  have h3 := s1 (i₀ + 1) (by omega)
  have h4 := g_anti hi (show 5 * B i₀ ≤ 2 * B (i₀ + 2) by linarith [hB0 i₀, hB0 (i₀ + 1)])
  have h5 := s2 (i₀ + 2) (by omega)
  have h6 : (ν (i₀ + 2) : ℝ) * g μ (2 * B (i₀ + 2)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (h4.trans h1)
  linarith [hB0 (i₀ + 2)]

/-- Theorem 1 of the paper on the space of sequences. -/
theorem plateaus (hi : Integrable id μ) (h0 : ∫ y, y ∂μ = 0) (hne : ¬ ∀ᵐ y ∂μ, y = 0) :
    ∃ c > 0, ∀ᵐ x ∂(W μ), ∃ᶠ T in atTop, Plateau c T x := by
  have hconst : ∀ a, ¬ ∀ᵐ y ∂μ, y = a := by
    intro a ha
    have : a = 0 := by
      rw [← h0, integral_congr_ae (g := fun _ => a) ha]; simp
    exact hne (this ▸ ha)
  obtain ⟨c, hc, h⟩ := concentration μ hconst (show (0 : ℝ) < 1 / 100 / 2 by norm_num)
  by_cases hA : ∃ᶠ n : ℕ in atTop, 1 / 100 ≤ (W μ).real (Ige n (c / 2 * √n))
  · refine caseA μ (by norm_num) (half_pos hc) hA ?_
    rwa [show 2 * (c / 2) = c by ring]
  · rw [not_frequently] at hA
    obtain ⟨N, hN⟩ := eventually_atTop.1 hA
    exact caseB hi h0 (half_pos hc) fun n hn => not_le.1 (hN n hn)

end

end RandomWalk

/-! ## The theorems for random variables -/

section Main
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}

/-- **Theorem 1.** If `X 0, X 1, …` are independent with the same law, integrable, with mean `0` and
not almost surely `0`, then for some `c > 0`, almost surely, `S_k ≥ c √T` for all `k` from `T` to
`3 T / 2`, for infinitely many `T`; and the sum of `n ^ (-3/2) * max 0 S_n` diverges almost surely. -/
theorem long_positive_stretches (hind : iIndepFun X P)
    (hid : ∀ i, IdentDistrib (X i) (X 0) P P) (hint : Integrable (X 0) P)
    (hmean : ∫ ω, X 0 ω ∂P = 0) (hne : ¬ ∀ᵐ ω ∂P, X 0 ω = 0) :
    (∃ c : ℝ, 0 < c ∧ ∀ᵐ ω ∂P, ∃ᶠ T : ℕ in atTop, ∀ k : ℕ, (T : ℝ) ≤ k → (k : ℝ) ≤ 3 / 2 * T →
      c * √T ≤ ∑ i ∈ Finset.range k, X i ω) ∧
    ∀ᵐ ω ∂P, ¬ Summable fun n : ℕ =>
      (n : ℝ) ^ (-(3 / 2) : ℝ) * max 0 (∑ i ∈ Finset.range n, X i ω) := by
  have hm : ∀ i, AEMeasurable (X i) P := fun i => (hid i).aemeasurable_fst
  set μ := P.map (X 0) with hμ
  have : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map (hm 0)
  have hlaw : P.map (fun ω i => X i ω) = RandomWalk.W μ := by
    rw [hind.map_fun_eq_infinitePi_map₀' hm]
    exact congrArg _ (funext fun i => (hid i).map_eq)
  have h1 : Integrable id μ := (integrable_map_measure (by fun_prop) (hm 0)).2 hint
  have h2 : ∫ y, y ∂μ = 0 := by rw [hμ, integral_map (hm 0) (by fun_prop), hmean]
  have h3 : ¬ ∀ᵐ y ∂μ, y = 0 := fun h => hne (ae_of_ae_map (hm 0) h)
  obtain ⟨c, hc, h⟩ := RandomWalk.plateaus h1 h2 h3
  rw [← hlaw] at h
  have h4 := ae_of_ae_map (aemeasurable_pi_iff.2 hm) h
  constructor
  · refine ⟨c, hc, ?_⟩
    filter_upwards [h4] with ω hω
    refine hω.mono fun T hT k hk hk' => hT k (by exact_mod_cast hk) ?_
    have : (2 * k : ℝ) ≤ 3 * T := by linarith
    exact_mod_cast this
  · filter_upwards [h4] with ω hω using RandomWalk.not_summable_of_plateau hc hω

/-- The series diverges if `s n / n` has a positive limit. -/
lemma not_summable_of_pos_mean {a : ℕ → ℝ} (ha : ∀ n : ℕ, 0 < n → (n : ℝ) ^ (-(3 / 2) : ℝ) ≤ a n)
    {s : ℕ → ℝ} {m : ℝ} (hm : 0 < m) (h : Tendsto (fun n : ℕ => s n / n) atTop (𝓝 m)) :
    ¬ Summable fun n => a n * max 0 (s n) := by
  intro hs
  have h1 : Summable fun n : ℕ => (n : ℝ) ^ (-(1 / 2) : ℝ) := by
    refine Summable.of_norm_bounded_eventually_nat (hs.mul_left (2 / m)) ?_
    filter_upwards [h.eventually_const_lt (half_lt_self hm), eventually_gt_atTop 0] with n hn hn0
    have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
    rw [Real.norm_of_nonneg (by positivity)]
    rw [lt_div_iff₀ hn0'] at hn
    calc (n : ℝ) ^ (-(1 / 2) : ℝ) = 2 / m * ((n : ℝ) ^ (-(3 / 2) : ℝ) * (m / 2 * n)) := by
          rw [show (-(1 / 2) : ℝ) = -(3 / 2) + 1 by norm_num, Real.rpow_add hn0', Real.rpow_one]
          field_simp
      _ ≤ 2 / m * (a n * max 0 (s n)) := by
          have := ha n hn0
          have h5 : 0 ≤ (n : ℝ) ^ (-(3 / 2) : ℝ) := by positivity
          have h6 := hn.le.trans (le_max_right 0 (s n))
          have h7 := h5.trans this
          gcongr
  rw [Real.summable_nat_rpow] at h1
  norm_num at h1

/-- **Corollary 2**, for all weights `a n ≥ n ^ (-3/2)`. -/
theorem summable_iff (hind : iIndepFun X P) (hid : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hint : Integrable (X 0) P) {a : ℕ → ℝ} (ha : ∀ n : ℕ, 0 < n → (n : ℝ) ^ (-(3 / 2) : ℝ) ≤ a n) :
    (∀ᵐ ω ∂P, Summable fun n : ℕ => a n * max 0 (∑ i ∈ Finset.range n, X i ω)) ↔
      ∫ ω, X 0 ω ∂P < 0 ∨ ∀ᵐ ω ∂P, X 0 ω = 0 := by
  have hlln := strong_law_ae_real X hint (fun i j hij => hind.indepFun hij) hid
  constructor
  · intro h
    by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2⟩ := hcon
    rcases h1.eq_or_lt with h3 | h3
    · obtain ⟨ω, h4, h5⟩ := (h.and
        (long_positive_stretches hind hid hint h3.symm (not_eventually.2 h2)).2).exists
      refine h5 (Summable.of_norm_bounded_eventually_nat h4 ?_)
      filter_upwards [eventually_gt_atTop 0] with n hn
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right (ha n hn) (le_max_left _ _)
    · obtain ⟨ω, h4, h5⟩ := (h.and hlln).exists
      exact not_summable_of_pos_mean ha h3 h5 h4
  · rintro (h | h)
    · filter_upwards [hlln] with ω hω
      have h1 : ∀ᶠ n : ℕ in atTop, a n * max 0 (∑ i ∈ Finset.range n, X i ω) = 0 := by
        filter_upwards [hω.eventually_lt_const h, eventually_gt_atTop 0] with n hn hn0
        have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
        have h2 : ∑ i ∈ Finset.range n, X i ω < 0 := by
          rwa [div_lt_iff₀ hn0', zero_mul] at hn
        rw [max_eq_left h2.le, mul_zero]
      obtain ⟨N, hN⟩ := eventually_atTop.1 h1
      exact summable_of_ne_finset_zero (s := Finset.range N) fun n hn =>
        hN n (by simpa using hn)
    · have h1 : ∀ᵐ ω ∂P, ∀ i, X i ω = 0 := ae_all_iff.2 fun i =>
        (hid i).symm.ae_snd (p := fun y => y = 0) (measurableSet_singleton 0) h
      filter_upwards [h1] with ω hω
      simp [hω]

/-- The weight `1 / n` of the question of Pathak. -/
theorem pathak (hind : iIndepFun X P) (hid : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hint : Integrable (X 0) P) :
    (∀ᵐ ω ∂P, Summable fun n : ℕ => max 0 (∑ i ∈ Finset.range n, X i ω) / n) ↔
      ∫ ω, X 0 ω ∂P < 0 ∨ ∀ᵐ ω ∂P, X 0 ω = 0 := by
  rw [← summable_iff hind hid hint (a := fun n => (n : ℝ)⁻¹) fun n hn => ?_]
  · simp only [div_eq_inv_mul]
  · rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num)
end Main

#print axioms long_positive_stretches
#print axioms summable_iff
#print axioms pathak
