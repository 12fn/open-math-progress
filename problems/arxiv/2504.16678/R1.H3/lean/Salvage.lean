import Mathlib

/-! # Reduction to the hard Lefschetz and Hodge–Riemann conjecture
The new implications are in namespace Wannerer at the end.
The preceding material gives the definitions and the two proved low-dimensional inputs. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/914cb9192c3220063f33e4a0e52f381fafdd0c37/statements/arxiv-2504.16678.lean

/-!
# Hard Lefschetz and Hodge–Riemann for the intersection polytope algebra

Thomas Wannerer, arXiv:2504.16678v3, Conjecture 1.8.
https://arxiv.org/html/2504.16678v3#S1
-/

namespace OMA.S_arxiv_2504_16678

open MeasureTheory

abbrev Space (n : ℕ) := Fin n → ℝ

abbrev Polytope (n : ℕ) := {P : Set (Space n) //
  ∃ s : Finset (Space n), convexHull ℝ (s : Set (Space n)) = P}

abbrev Lines (n : ℕ) := Finset (Submodule ℝ (Space n))

def spanningLines {n : ℕ} (E : Lines n) : Prop :=
  (∀ L ∈ E, Module.finrank ℝ L = 1) ∧
    Submodule.span ℝ {u : Space n | ∃ L ∈ E, u ∈ L} = ⊤

def dot {n : ℕ} (u x : Space n) : ℝ := ∑ j, u j * x j

/-- A nonzero functional exposing a face of ambient codimension one. -/
def facetConormal {n : ℕ} (P : Polytope n) (u : Space n) : Prop :=
  u ≠ 0 ∧ ∃ a : ℝ,
    (∀ x ∈ P.val, dot u x ≤ a) ∧
      {x ∈ P.val | dot u x = a}.Nonempty ∧
      Module.finrank ℝ (affineSpan ℝ {x ∈ P.val | dot u x = a}).direction = n - 1

def supportedBy {n : ℕ} (E : Lines n) (P : Polytope n) : Prop :=
  ∀ u, facetConormal P u → ∃ L ∈ E, u ∈ L

def centrallySymmetric {n : ℕ} (P : Polytope n) : Prop :=
  ∃ c : Space n, ∀ x : Space n, x ∈ P.val ↔ (2 : ℝ) • c - x ∈ P.val

/-- Representatives of the cone in Definition 1.7. -/
def coneRepresentative {n : ℕ} (E : Lines n) (P : Polytope n) : Prop :=
  supportedBy E P ∧ centrallySymmetric P ∧
    ∀ L ∈ E, ∃ u ∈ L, facetConormal P u

/-- The coefficient of degree `d` of the Lagrange basis polynomial at sample `s`.
The positive samples `1,...,n+1` recover homogeneous components by dilation. -/
noncomputable def projectionWeight (n d s : ℕ) : ℝ :=
  let p : Polynomial ℝ := ∏ j ∈ (Finset.Icc 1 (n+1)).erase s,
    (Polynomial.X - Polynomial.C (j : ℝ)) * Polynomial.C (((s : ℝ) - (j : ℝ))⁻¹)
  p.coeff d

/-- Euler evaluation of an intersection product of ordinary polytope classes.
This is the volume of relative translations for which their intersection is nonempty. -/
noncomputable def relativeTranslationVolume {n : ℕ} : List (Set (Space n)) → ℝ
  | [] => 1
  | A :: rest =>
    (volume {z : Fin rest.length → Space n | ∃ x ∈ A, ∀ i, x - z i ∈ rest.get i}).toReal

abbrev Factor (n : ℕ) := ℕ × Set (Space n)

/-- A factor stores the dilation degree and a polytope. This evaluates the Euler
characteristic of the product after projecting each factor to that degree. -/
noncomputable def scalarProduct {n : ℕ} (factors : List (Factor n)) : ℝ :=
  ∑ t : Fin factors.length → Fin (n+1),
    (∏ i : Fin factors.length,
      projectionWeight n (factors.get i).1 ((t i).val+1)) *
      relativeTranslationVolume (List.ofFn (fun i : Fin factors.length =>
        (fun x : Space n => (((t i).val+1 : ℕ) : ℝ) • x) '' (factors.get i).2))

/-- A finite real linear combination of products of `k` degree-one generators. -/
abbrev Combination (n k : ℕ) := List (ℝ × (Fin k → Polytope n))

def allowedCombination {n k : ℕ} (E : Lines n) (x : Combination n k) : Prop :=
  ∀ a ∈ x, ∀ i, supportedBy E (a.2 i)

def generatorFactors {n : ℕ} (ps : List (Polytope n)) : List (Factor n) :=
  ps.map (fun P => (n-1, P.val))

def reflectedFactors {n : ℕ} (ps : List (Polytope n)) : List (Factor n) :=
  ps.map (fun P => (n-1, (fun x : Space n => -x) '' P.val))

/-- Vanishing after multiplication by additional degree-one generators.
Poincaré duality in the full intersection algebra detects a class of
intersection degree `r` by pairing with dilation degree `r` classes `[Q]_r`.
Intersection degrees above `n` vanish. -/
noncomputable def vanishesAfter {n k : ℕ} (x : Combination n k) (tail : List (Polytope n)) : Prop :=
  let r := k + tail.length
  if r ≤ n then
    ∀ Q : Polytope n,
      (x.map (fun a => a.1 * scalarProduct
        (generatorFactors (List.ofFn a.2 ++ tail) ++ [(r, Q.val)]))).sum = 0
  else True

/-- Euler–Verdier sends `ℓ_P` to `-ℓ_{-P}`. On a product of `k` such factors
it reflects every polytope and introduces the sign `(-1)^k`. -/
noncomputable def hodgeValue {n k : ℕ} (x : Combination n k) (tail : List (Polytope n)) : ℝ :=
  (x.map (fun a => (x.map (fun b => (-1 : ℝ)^k * a.1 * b.1 *
    scalarProduct (reflectedFactors (List.ofFn a.2) ++
      generatorFactors (List.ofFn b.2 ++ tail)))).sum)).sum

end OMA.S_arxiv_2504_16678
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/914cb9192c3220063f33e4a0e52f381fafdd0c37/reductions/arxiv-2504.16678.R1.lean

/-!
# Reduction of Conjecture 1.8 (Wannerer, arXiv:2504.16678) by dimension and arrangement complexity

Credit: @bigdegenenergy

We decompose Conjecture 1.8 for a finite spanning line arrangement `E` in `ℝ^n` (`0 < n`) into
three disjoint regimes based on ambient dimension `n` and the number of lines `|E|`
(using the linear-algebraic lower bound `n ≤ |E|` for spanning line arrangements and the
uniqueness `|E| = 1` when `n = 1`):

* `H1` (`0 < n ≤ 2` and `E.card = n`): the Boolean arrangement / parallelotope subalgebra in
  dimensions `n ≤ 2` (principally `n = 2, |E| = 2`, covering both `k = 0` and `k = 1`
  injective Hard Lefschetz and Hodge–Riemann relations).
* `H2` (`n = 2` and `2 < E.card`): general planar polygon subalgebras with three or more
  conormal directions.
* `H3` (`3 ≤ n`): higher-dimensional intersection polytope subalgebras.
-/

namespace OMA.R_arxiv_2504_16678_R1

open OMA.S_arxiv_2504_16678

/-- The Boolean arrangement / parallelotope case in dimensions `n ≤ 2` (`E.card = n`). -/
def H1 : Prop :=
  ∀ (n : ℕ), 0 < n → n ≤ 2 → ∀ (E : Lines n), spanningLines E → E.card = n →
    ∀ (k : ℕ), k ≤ n / 2 → ∀ (C₀ : Polytope n), coneRepresentative E C₀ →
    ∀ (C : Fin (n - 2 * k) → Polytope n), (∀ i, coneRepresentative E (C i)) →
    (∀ x : Combination n k, allowedCombination E x →
      vanishesAfter x (List.ofFn C) → vanishesAfter x []) ∧
    (∀ x : Combination n k, allowedCombination E x →
      vanishesAfter x (C₀ :: List.ofFn C) →
      0 ≤ hodgeValue x (List.ofFn C) ∧
        (hodgeValue x (List.ofFn C) = 0 ↔ vanishesAfter x []))

/-- General planar arrangements in `ℝ²` with `2 < E.card` spanning lines. -/
def H2 : Prop :=
  ∀ (E : Lines 2), spanningLines E → 2 < E.card →
    ∀ (k : ℕ), k ≤ 1 → ∀ (C₀ : Polytope 2), coneRepresentative E C₀ →
    ∀ (C : Fin (2 - 2 * k) → Polytope 2), (∀ i, coneRepresentative E (C i)) →
    (∀ x : Combination 2 k, allowedCombination E x →
      vanishesAfter x (List.ofFn C) → vanishesAfter x []) ∧
    (∀ x : Combination 2 k, allowedCombination E x →
      vanishesAfter x (C₀ :: List.ofFn C) →
      0 ≤ hodgeValue x (List.ofFn C) ∧
        (hodgeValue x (List.ofFn C) = 0 ↔ vanishesAfter x []))

/-- Higher-dimensional arrangements (`3 ≤ n`). -/
def H3 : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (E : Lines n), spanningLines E →
    ∀ (k : ℕ), k ≤ n / 2 → ∀ (C₀ : Polytope n), coneRepresentative E C₀ →
    ∀ (C : Fin (n - 2 * k) → Polytope n), (∀ i, coneRepresentative E (C i)) →
    (∀ x : Combination n k, allowedCombination E x →
      vanishesAfter x (List.ofFn C) → vanishesAfter x []) ∧
    (∀ x : Combination n k, allowedCombination E x →
      vanishesAfter x (C₀ :: List.ofFn C) →
      0 ≤ hodgeValue x (List.ofFn C) ∧
        (hodgeValue x (List.ofFn C) = 0 ↔ vanishesAfter x []))

lemma finrank_sup_le_card {n : ℕ} (F : Lines n)
    (hF : ∀ L ∈ F, Module.finrank ℝ L = 1) :
    Module.finrank ℝ ↥(F.sup id) ≤ F.card := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    simp
  | @insert L G hLG ih =>
    rw [Finset.sup_insert, id_eq, Finset.card_insert_of_notMem hLG]
    have hL : Module.finrank ℝ L = 1 := hF L (Finset.mem_insert_self L G)
    have hG : Module.finrank ℝ ↥(G.sup id) ≤ G.card :=
      ih (fun M hM => hF M (Finset.mem_insert_of_mem hM))
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq L (G.sup id)
    omega

lemma sup_eq_top_of_spanningLines {n : ℕ} {E : Lines n} (hE : spanningLines E) :
    E.sup id = ⊤ := by
  apply top_unique
  rw [← hE.2, Submodule.span_le]
  rintro u ⟨L, hLE, huL⟩
  exact Finset.le_sup (f := id) hLE huL

lemma dim_le_card_of_spanningLines {n : ℕ} {E : Lines n} (hE : spanningLines E) :
    n ≤ E.card := by
  have hsup : E.sup id = ⊤ := sup_eq_top_of_spanningLines hE
  have hle : Module.finrank ℝ ↥(E.sup id) ≤ E.card := finrank_sup_le_card E hE.1
  have htop : Module.finrank ℝ (⊤ : Submodule ℝ (Space n)) = n := by
    rw [finrank_top, Module.finrank_fin_fun]
  rwa [hsup, htop] at hle

lemma card_eq_one_of_spanningLines_dim_one {E : Lines 1} (hE : spanningLines E) :
    E.card = 1 := by
  classical
  have hge : 1 ≤ E.card := dim_le_card_of_spanningLines hE
  have hsub : E ⊆ ({⊤} : Finset (Submodule ℝ (Space 1))) := by
    intro L hLE
    rw [Finset.mem_singleton]
    apply Submodule.eq_top_of_finrank_eq
    rw [hE.1 L hLE, Module.finrank_fin_fun]
  have hle : E.card ≤ 1 := by
    simpa using Finset.card_le_card hsub
  omega

end OMA.R_arxiv_2504_16678_R1
section
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/914cb9192c3220063f33e4a0e52f381fafdd0c37/proofs/arxiv-2504.16678.R1.H1.lean

-- Credit: @longvvy

namespace OMA.H1_arxiv_2504_16678_R1

open MeasureTheory OMA.S_arxiv_2504_16678

/-! ### Part 1: Lagrange interpolation weight extraction -/

lemma sum_projectionWeight_eval {n d : ℕ} (_hd : d ≤ n) (f : Polynomial ℝ)
    (hf : f.natDegree ≤ n) :
    (∑ t : Fin (n + 1), projectionWeight n d (t.val + 1) * f.eval ((t.val + 1 : ℕ) : ℝ)) =
      f.coeff d := by
  classical
  let nodes : Finset ℕ := Finset.Icc 1 (n + 1)
  have hnodes_card : nodes.card = n + 1 := by simp [nodes]
  let L : ℕ → Polynomial ℝ := fun s =>
    ∏ j ∈ nodes.erase s,
      (Polynomial.X - Polynomial.C (j : ℝ)) * Polynomial.C (((s : ℝ) - (j : ℝ))⁻¹)
  have hL_deg (s : ℕ) (hs : s ∈ nodes) : (L s).natDegree ≤ n := by
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    have hsum : ∑ j ∈ nodes.erase s,
        ((Polynomial.X - Polynomial.C (j : ℝ)) * Polynomial.C (((s : ℝ) - (j : ℝ))⁻¹)).natDegree
        ≤ ∑ _j ∈ nodes.erase s, 1 := by
      refine Finset.sum_le_sum fun j _ => ?_
      refine Polynomial.natDegree_mul_le.trans ?_
      simpa using (Polynomial.natDegree_X_sub_C (j : ℝ)).le
    refine hsum.trans ?_
    simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hs, hnodes_card]
    omega
  have hL_self (s : ℕ) : (L s).eval (s : ℝ) = 1 := by
    simp only [L, Polynomial.eval_prod]
    refine Finset.prod_eq_one fun j hj => ?_
    have hne : j ≠ s := (Finset.mem_erase.mp hj).1
    have hsub : (s : ℝ) - (j : ℝ) ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne hne.symm)
    simp [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, mul_inv_cancel₀ hsub]
  have hL_other (s k : ℕ) (hk : k ∈ nodes) (hks : k ≠ s) : (L s).eval (k : ℝ) = 0 := by
    simp only [L, Polynomial.eval_prod]
    refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hks, hk⟩) ?_
    simp [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  let g : Polynomial ℝ := f - ∑ s ∈ nodes, Polynomial.C (f.eval (s : ℝ)) * L s
  have hg_deg : g.natDegree ≤ n := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le hf ?_)
    refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun s hs => ?_)
    refine Polynomial.natDegree_mul_le.trans ?_
    simpa [Polynomial.natDegree_C] using hL_deg s hs
  have hg_eval (k : Fin (n + 1)) : g.eval ((k.val + 1 : ℕ) : ℝ) = 0 := by
    have hk : k.val + 1 ∈ nodes := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    simp only [g, Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C]
    rw [Finset.sum_eq_single (k.val + 1)]
    · rw [hL_self, mul_one, sub_self]
    · intro s _ hne
      rw [hL_other s (k.val + 1) hk hne.symm, mul_zero]
    · intro hnot
      exact absurd hk hnot
  have hg_zero : g = 0 := by
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero g
      (f := fun k : Fin (n + 1) => ((k.val + 1 : ℕ) : ℝ)) ?_ hg_eval ?_
    · intro a b hab
      have h' : a.val + 1 = b.val + 1 := Nat.cast_injective hab
      exact Fin.ext (by omega)
    · rw [Fintype.card_fin]
      omega
  have hcoeff := congrArg (fun p : Polynomial ℝ => p.coeff d) hg_zero
  simp only [g, Polynomial.coeff_sub, Polynomial.coeff_zero, sub_eq_zero,
    Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul] at hcoeff
  rw [hcoeff]
  refine Finset.sum_bij (fun t _ => t.val + 1)
    (fun t _ => Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun a _ b _ hab => Fin.ext (by omega))
    (fun s hs => ⟨⟨s - 1, by have := Finset.mem_Icc.mp hs; omega⟩, Finset.mem_univ _, by
      have := Finset.mem_Icc.mp hs; dsimp; omega⟩)
    (fun t _ => ?_)
  rw [mul_comm]
  rfl

lemma scalarProduct_one_poly {n d₀ : ℕ} (hd₀ : d₀ ≤ n) (A₀ : Set (Space n))
    (P₀ : Polynomial ℝ) (hP₀ : P₀.natDegree ≤ n)
    (hvol : ∀ s : ℕ, 1 ≤ s → s ≤ n + 1 →
      relativeTranslationVolume [(fun x : Space n => (s : ℝ) • x) '' A₀] = P₀.eval (s : ℝ)) :
    scalarProduct [(d₀, A₀)] = P₀.coeff d₀ := by
  dsimp only [scalarProduct]
  have hsum : (∑ t : Fin [(d₀, A₀)].length → Fin (n + 1),
      (∏ i : Fin [(d₀, A₀)].length,
        projectionWeight n ([(d₀, A₀)].get i).1 ((t i).val + 1)) *
        relativeTranslationVolume (List.ofFn fun i : Fin [(d₀, A₀)].length =>
          (fun x : Space n => (((t i).val + 1 : ℕ) : ℝ) • x) '' ([(d₀, A₀)].get i).2)) =
      ∑ t₀ : Fin (n + 1), projectionWeight n d₀ (t₀.val + 1) * P₀.eval ((t₀.val + 1 : ℕ) : ℝ) := by
    refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin (n + 1))) _ _ fun t => ?_
    have hprod : (∏ i : Fin [(d₀, A₀)].length,
        projectionWeight n ([(d₀, A₀)].get i).1 ((t i).val + 1)) =
        projectionWeight n d₀ ((t 0).val + 1) := by simp
    have hlist : (List.ofFn fun i : Fin [(d₀, A₀)].length =>
        (fun x : Space n => (((t i).val + 1 : ℕ) : ℝ) • x) '' ([(d₀, A₀)].get i).2) =
        [(fun x : Space n => (((t 0).val + 1 : ℕ) : ℝ) • x) '' A₀] := by
      simp [List.ofFn_succ]
    rw [hprod, hlist, hvol ((t 0).val + 1) (by omega) (by omega)]
    rfl
  exact hsum.trans (sum_projectionWeight_eval hd₀ P₀ hP₀)

lemma scalarProduct_two_sum {n d₀ d₁ : ℕ} (hd₀ : d₀ ≤ n) (hd₁ : d₁ ≤ n)
    (A₀ A₁ : Set (Space n)) {ι : Type*} (S : Finset ι)
    (P Q : ι → Polynomial ℝ) (hP : ∀ i ∈ S, (P i).natDegree ≤ n)
    (hQ : ∀ i ∈ S, (Q i).natDegree ≤ n)
    (hvol : ∀ s₀ s₁ : ℕ, 1 ≤ s₀ → s₀ ≤ n + 1 → 1 ≤ s₁ → s₁ ≤ n + 1 →
      relativeTranslationVolume
        [(fun x : Space n => (s₀ : ℝ) • x) '' A₀, (fun x : Space n => (s₁ : ℝ) • x) '' A₁] =
        ∑ i ∈ S, (P i).eval (s₀ : ℝ) * (Q i).eval (s₁ : ℝ)) :
    scalarProduct [(d₀, A₀), (d₁, A₁)] = ∑ i ∈ S, (P i).coeff d₀ * (Q i).coeff d₁ := by
  dsimp only [scalarProduct]
  let e2 : (Fin 2 → Fin (n + 1)) ≃ Fin (n + 1) × Fin (n + 1) :=
    { toFun := fun t => (t 0, t 1)
      invFun := fun p => ![p.1, p.2]
      left_inv := fun t => by ext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  have hsum : (∑ t : Fin [(d₀, A₀), (d₁, A₁)].length → Fin (n + 1),
      (∏ i : Fin [(d₀, A₀), (d₁, A₁)].length,
        projectionWeight n ([(d₀, A₀), (d₁, A₁)].get i).1 ((t i).val + 1)) *
        relativeTranslationVolume (List.ofFn fun i : Fin [(d₀, A₀), (d₁, A₁)].length =>
          (fun x : Space n => (((t i).val + 1 : ℕ) : ℝ) • x) '' ([(d₀, A₀), (d₁, A₁)].get i).2)) =
      ∑ p : Fin (n + 1) × Fin (n + 1),
        (projectionWeight n d₀ (p.1.val + 1) * projectionWeight n d₁ (p.2.val + 1)) *
          (∑ i ∈ S, (P i).eval ((p.1.val + 1 : ℕ) : ℝ) * (Q i).eval ((p.2.val + 1 : ℕ) : ℝ)) := by
    refine Fintype.sum_equiv e2 _ _ fun t => ?_
    have hprod : (∏ i : Fin [(d₀, A₀), (d₁, A₁)].length,
        projectionWeight n ([(d₀, A₀), (d₁, A₁)].get i).1 ((t i).val + 1)) =
        projectionWeight n d₀ ((t 0).val + 1) * projectionWeight n d₁ ((t 1).val + 1) := by
      simp [Fin.prod_univ_two]
    have hlist : (List.ofFn fun i : Fin [(d₀, A₀), (d₁, A₁)].length =>
        (fun x : Space n => (((t i).val + 1 : ℕ) : ℝ) • x) '' ([(d₀, A₀), (d₁, A₁)].get i).2) =
        [(fun x : Space n => (((t 0).val + 1 : ℕ) : ℝ) • x) '' A₀,
         (fun x : Space n => (((t 1).val + 1 : ℕ) : ℝ) • x) '' A₁] := by
      simp [List.ofFn_succ]
    rw [hprod, hlist, hvol ((t 0).val + 1) ((t 1).val + 1) (by omega) (by omega) (by omega) (by omega)]
    rfl
  have hmain : (∑ p : Fin (n + 1) × Fin (n + 1),
      (projectionWeight n d₀ (p.1.val + 1) * projectionWeight n d₁ (p.2.val + 1)) *
        (∑ i ∈ S, (P i).eval ((p.1.val + 1 : ℕ) : ℝ) * (Q i).eval ((p.2.val + 1 : ℕ) : ℝ))) =
      ∑ i ∈ S, (P i).coeff d₀ * (Q i).coeff d₁ := by
    simp_rw [Finset.mul_sum, Fintype.sum_prod_type]
    have hcomm : (∑ x : Fin (n + 1), ∑ y : Fin (n + 1), ∑ i ∈ S,
        projectionWeight n d₀ (x.val + 1) * projectionWeight n d₁ (y.val + 1) *
          ((P i).eval ((x.val + 1 : ℕ) : ℝ) * (Q i).eval ((y.val + 1 : ℕ) : ℝ))) =
        ∑ i ∈ S, ∑ x : Fin (n + 1), ∑ y : Fin (n + 1),
          projectionWeight n d₀ (x.val + 1) * projectionWeight n d₁ (y.val + 1) *
            ((P i).eval ((x.val + 1 : ℕ) : ℝ) * (Q i).eval ((y.val + 1 : ℕ) : ℝ)) := by
      have h1 : ∀ x : Fin (n + 1),
          (∑ y : Fin (n + 1), ∑ i ∈ S,
            projectionWeight n d₀ (x.val + 1) * projectionWeight n d₁ (y.val + 1) *
              ((P i).eval ((x.val + 1 : ℕ) : ℝ) * (Q i).eval ((y.val + 1 : ℕ) : ℝ))) =
          ∑ i ∈ S, ∑ y : Fin (n + 1),
            projectionWeight n d₀ (x.val + 1) * projectionWeight n d₁ (y.val + 1) *
              ((P i).eval ((x.val + 1 : ℕ) : ℝ) * (Q i).eval ((y.val + 1 : ℕ) : ℝ)) :=
        fun x => Finset.sum_comm
      simp_rw [h1]
      exact Finset.sum_comm
    rw [hcomm]
    refine Finset.sum_congr rfl fun i hi => ?_
    calc
      (∑ x : Fin (n + 1), ∑ y : Fin (n + 1),
        projectionWeight n d₀ (x.val + 1) * projectionWeight n d₁ (y.val + 1) *
          ((P i).eval ((x.val + 1 : ℕ) : ℝ) * (Q i).eval ((y.val + 1 : ℕ) : ℝ)))
          = ∑ x : Fin (n + 1), (projectionWeight n d₀ (x.val + 1) * (P i).eval ((x.val + 1 : ℕ) : ℝ)) *
              (∑ y : Fin (n + 1), projectionWeight n d₁ (y.val + 1) * (Q i).eval ((y.val + 1 : ℕ) : ℝ)) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => by ring
      _ = (∑ x : Fin (n + 1), projectionWeight n d₀ (x.val + 1) * (P i).eval ((x.val + 1 : ℕ) : ℝ)) *
            (∑ y : Fin (n + 1), projectionWeight n d₁ (y.val + 1) * (Q i).eval ((y.val + 1 : ℕ) : ℝ)) :=
            (Finset.sum_mul _ _ _).symm
      _ = (P i).coeff d₀ * (Q i).coeff d₁ := by
            rw [sum_projectionWeight_eval hd₀ (P i) (hP i hi),
              sum_projectionWeight_eval hd₁ (Q i) (hQ i hi)]
  exact hsum.trans hmain

lemma scalarProduct_three_sum {n d₀ d₁ d₂ : ℕ} (hd₀ : d₀ ≤ n) (hd₁ : d₁ ≤ n) (hd₂ : d₂ ≤ n)
    (A₀ A₁ A₂ : Set (Space n)) {ι : Type*} (S : Finset ι)
    (P Q R : ι → Polynomial ℝ) (hP : ∀ i ∈ S, (P i).natDegree ≤ n)
    (hQ : ∀ i ∈ S, (Q i).natDegree ≤ n) (hR : ∀ i ∈ S, (R i).natDegree ≤ n)
    (hvol : ∀ s₀ s₁ s₂ : ℕ, 1 ≤ s₀ → s₀ ≤ n + 1 → 1 ≤ s₁ → s₁ ≤ n + 1 → 1 ≤ s₂ → s₂ ≤ n + 1 →
      relativeTranslationVolume
        [(fun x : Space n => (s₀ : ℝ) • x) '' A₀,
         (fun x : Space n => (s₁ : ℝ) • x) '' A₁,
         (fun x : Space n => (s₂ : ℝ) • x) '' A₂] =
        ∑ i ∈ S, (P i).eval (s₀ : ℝ) * (Q i).eval (s₁ : ℝ) * (R i).eval (s₂ : ℝ)) :
    scalarProduct [(d₀, A₀), (d₁, A₁), (d₂, A₂)] =
      ∑ i ∈ S, (P i).coeff d₀ * (Q i).coeff d₁ * (R i).coeff d₂ := by
  dsimp only [scalarProduct]
  let e : (Fin 3 → Fin (n + 1)) ≃ Fin (n + 1) × Fin (n + 1) × Fin (n + 1) :=
    { toFun := fun t => (t 0, t 1, t 2)
      invFun := fun p => ![p.1, p.2.1, p.2.2]
      left_inv := fun t => by ext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  have hsum : (∑ t : Fin [(d₀, A₀), (d₁, A₁), (d₂, A₂)].length → Fin (n + 1),
      (∏ i : Fin [(d₀, A₀), (d₁, A₁), (d₂, A₂)].length,
        projectionWeight n ([(d₀, A₀), (d₁, A₁), (d₂, A₂)].get i).1 ((t i).val + 1)) *
        relativeTranslationVolume (List.ofFn fun i : Fin [(d₀, A₀), (d₁, A₁), (d₂, A₂)].length =>
          (fun x : Space n => (((t i).val + 1 : ℕ) : ℝ) • x) '' ([(d₀, A₀), (d₁, A₁), (d₂, A₂)].get i).2)) =
      ∑ p : Fin (n + 1) × Fin (n + 1) × Fin (n + 1),
        (projectionWeight n d₀ (p.1.val + 1) * projectionWeight n d₁ (p.2.1.val + 1) *
          projectionWeight n d₂ (p.2.2.val + 1)) *
          (∑ i ∈ S, (P i).eval ((p.1.val + 1 : ℕ) : ℝ) *
            (Q i).eval ((p.2.1.val + 1 : ℕ) : ℝ) * (R i).eval ((p.2.2.val + 1 : ℕ) : ℝ)) := by
    refine Fintype.sum_equiv e _ _ fun t => ?_
    have hprod : (∏ i : Fin [(d₀, A₀), (d₁, A₁), (d₂, A₂)].length,
        projectionWeight n ([(d₀, A₀), (d₁, A₁), (d₂, A₂)].get i).1 ((t i).val + 1)) =
        projectionWeight n d₀ ((t 0).val + 1) * projectionWeight n d₁ ((t 1).val + 1) *
          projectionWeight n d₂ ((t 2).val + 1) := by
      simp [Fin.prod_univ_three, mul_assoc]
    have hlist : (List.ofFn fun i : Fin [(d₀, A₀), (d₁, A₁), (d₂, A₂)].length =>
        (fun x : Space n => (((t i).val + 1 : ℕ) : ℝ) • x) '' ([(d₀, A₀), (d₁, A₁), (d₂, A₂)].get i).2) =
        [(fun x : Space n => (((t 0).val + 1 : ℕ) : ℝ) • x) '' A₀,
         (fun x : Space n => (((t 1).val + 1 : ℕ) : ℝ) • x) '' A₁,
         (fun x : Space n => (((t 2).val + 1 : ℕ) : ℝ) • x) '' A₂] := by
      simp [List.ofFn_succ]
    rw [hprod, hlist, hvol ((t 0).val + 1) ((t 1).val + 1) ((t 2).val + 1)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    rfl
  have hmain : (∑ p : Fin (n + 1) × Fin (n + 1) × Fin (n + 1),
      (projectionWeight n d₀ (p.1.val + 1) * projectionWeight n d₁ (p.2.1.val + 1) *
        projectionWeight n d₂ (p.2.2.val + 1)) *
        (∑ i ∈ S, (P i).eval ((p.1.val + 1 : ℕ) : ℝ) *
          (Q i).eval ((p.2.1.val + 1 : ℕ) : ℝ) * (R i).eval ((p.2.2.val + 1 : ℕ) : ℝ))) =
      ∑ i ∈ S, (P i).coeff d₀ * (Q i).coeff d₁ * (R i).coeff d₂ := by
    simp_rw [Finset.mul_sum, Fintype.sum_prod_type]
    have hcomm : (∑ x : Fin (n + 1), ∑ y : Fin (n + 1), ∑ z : Fin (n + 1), ∑ i ∈ S,
        projectionWeight n d₀ (x.val + 1) * projectionWeight n d₁ (y.val + 1) *
          projectionWeight n d₂ (z.val + 1) *
          ((P i).eval ((x.val + 1 : ℕ) : ℝ) * (Q i).eval ((y.val + 1 : ℕ) : ℝ) *
            (R i).eval ((z.val + 1 : ℕ) : ℝ))) =
        ∑ i ∈ S, ∑ x : Fin (n + 1), ∑ y : Fin (n + 1), ∑ z : Fin (n + 1),
          projectionWeight n d₀ (x.val + 1) * projectionWeight n d₁ (y.val + 1) *
            projectionWeight n d₂ (z.val + 1) *
            ((P i).eval ((x.val + 1 : ℕ) : ℝ) * (Q i).eval ((y.val + 1 : ℕ) : ℝ) *
              (R i).eval ((z.val + 1 : ℕ) : ℝ)) := by
      have h1 : ∀ x y : Fin (n + 1),
          (∑ z : Fin (n + 1), ∑ i ∈ S,
            projectionWeight n d₀ (x.val + 1) * projectionWeight n d₁ (y.val + 1) *
              projectionWeight n d₂ (z.val + 1) *
              ((P i).eval ((x.val + 1 : ℕ) : ℝ) * (Q i).eval ((y.val + 1 : ℕ) : ℝ) *
                (R i).eval ((z.val + 1 : ℕ) : ℝ))) =
          ∑ i ∈ S, ∑ z : Fin (n + 1),
            projectionWeight n d₀ (x.val + 1) * projectionWeight n d₁ (y.val + 1) *
              projectionWeight n d₂ (z.val + 1) *
              ((P i).eval ((x.val + 1 : ℕ) : ℝ) * (Q i).eval ((y.val + 1 : ℕ) : ℝ) *
                (R i).eval ((z.val + 1 : ℕ) : ℝ)) := fun x y => Finset.sum_comm
      simp_rw [h1]
      have h2 : ∀ x : Fin (n + 1),
          (∑ y : Fin (n + 1), ∑ i ∈ S, ∑ z : Fin (n + 1),
            projectionWeight n d₀ (x.val + 1) * projectionWeight n d₁ (y.val + 1) *
              projectionWeight n d₂ (z.val + 1) *
              ((P i).eval ((x.val + 1 : ℕ) : ℝ) * (Q i).eval ((y.val + 1 : ℕ) : ℝ) *
                (R i).eval ((z.val + 1 : ℕ) : ℝ))) =
          ∑ i ∈ S, ∑ y : Fin (n + 1), ∑ z : Fin (n + 1),
            projectionWeight n d₀ (x.val + 1) * projectionWeight n d₁ (y.val + 1) *
              projectionWeight n d₂ (z.val + 1) *
              ((P i).eval ((x.val + 1 : ℕ) : ℝ) * (Q i).eval ((y.val + 1 : ℕ) : ℝ) *
                (R i).eval ((z.val + 1 : ℕ) : ℝ)) := fun x => Finset.sum_comm
      simp_rw [h2]
      exact Finset.sum_comm
    rw [hcomm]
    refine Finset.sum_congr rfl fun i hi => ?_
    have h1 : ∀ x y : Fin (n + 1),
        (∑ z : Fin (n + 1),
          projectionWeight n d₀ (x.val + 1) * projectionWeight n d₁ (y.val + 1) *
            projectionWeight n d₂ (z.val + 1) *
            ((P i).eval ((x.val + 1 : ℕ) : ℝ) * (Q i).eval ((y.val + 1 : ℕ) : ℝ) *
              (R i).eval ((z.val + 1 : ℕ) : ℝ))) =
        (projectionWeight n d₀ (x.val + 1) * (P i).eval ((x.val + 1 : ℕ) : ℝ)) *
          (projectionWeight n d₁ (y.val + 1) * (Q i).eval ((y.val + 1 : ℕ) : ℝ)) *
          (R i).coeff d₂ := by
      intro x y
      rw [← sum_projectionWeight_eval hd₂ (R i) (hR i hi), Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => by ring
    simp_rw [h1]
    have h2 : ∀ x : Fin (n + 1),
        (∑ y : Fin (n + 1),
          projectionWeight n d₀ (x.val + 1) * (P i).eval ((x.val + 1 : ℕ) : ℝ) *
            (projectionWeight n d₁ (y.val + 1) * (Q i).eval ((y.val + 1 : ℕ) : ℝ)) *
            (R i).coeff d₂) =
        (projectionWeight n d₀ (x.val + 1) * (P i).eval ((x.val + 1 : ℕ) : ℝ)) *
          ((Q i).coeff d₁ * (R i).coeff d₂) := by
      intro x
      rw [← sum_projectionWeight_eval hd₁ (Q i) (hQ i hi)]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => by ring
    simp_rw [h2]
    rw [← Finset.sum_mul, sum_projectionWeight_eval hd₀ (P i) (hP i hi), mul_assoc]
  exact hsum.trans hmain

/-! ### Part 2: 1D, 2D box, and Minkowski extrusion volumes -/

lemma measurableSet_prod_pair {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {P : α × β → Prop} (hP : MeasurableSet {p | P p}) {Q : α × β → Prop} (hQ : MeasurableSet {p | Q p}) :
    MeasurableSet {p | P p ∧ Q p} := by
  simpa only [Set.ofPred_and] using hP.inter hQ

lemma measurableSet_pair_fun {α : Type*} [MeasurableSpace α]
    {P : α → Prop} (hP : MeasurableSet {p | P p}) {Q : α → Prop} (hQ : MeasurableSet {p | Q p}) :
    MeasurableSet {p | P p ∧ Q p} := by
  simpa only [Set.ofPred_and] using hP.inter hQ

lemma vol1D_two_enn {a₀ b₀ a₁ b₁ : ℝ} (h₀ : a₀ ≤ b₀) (h₁ : a₁ ≤ b₁) :
    volume {z : Fin 1 → ℝ | ∃ x ∈ Set.Icc a₀ b₀, x - z 0 ∈ Set.Icc a₁ b₁} =
      ENNReal.ofReal ((b₀ - a₀) + (b₁ - a₁)) := by
  have hpre : {z : Fin 1 → ℝ | ∃ x ∈ Set.Icc a₀ b₀, x - z 0 ∈ Set.Icc a₁ b₁} =
      (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' (Set.Icc (a₀ - b₁) (b₀ - a₁)) := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, MeasurableEquiv.funUnique_apply,
      Fin.default_eq_zero, Set.mem_Icc]
    constructor
    · rintro ⟨x, ⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩; constructor <;> linarith
    · rintro ⟨hz0, hz1⟩
      refine ⟨max a₀ (z 0 + a₁), ⟨le_max_left _ _, max_le h₀ (by linarith)⟩, ?_⟩
      exact ⟨le_sub_iff_add_le.mpr (by linarith [le_max_right a₀ (z 0 + a₁)]),
        sub_le_iff_le_add.mpr (max_le (by linarith) (by linarith))⟩
  have hm := (volume_preserving_funUnique (Fin 1) ℝ).measure_preimage
    (measurableSet_Icc (a := a₀ - b₁) (b := b₀ - a₁)).nullMeasurableSet
  rw [hpre]
  erw [hm]
  rw [Real.volume_Icc]
  congr 1; ring

lemma vol1D_two {a₀ b₀ a₁ b₁ : ℝ} (h₀ : a₀ ≤ b₀) (h₁ : a₁ ≤ b₁) :
    (volume {z : Fin 1 → ℝ | ∃ x ∈ Set.Icc a₀ b₀, x - z 0 ∈ Set.Icc a₁ b₁}).toReal =
      (b₀ - a₀) + (b₁ - a₁) := by
  rw [vol1D_two_enn h₀ h₁, ENNReal.toReal_ofReal (by linarith)]

lemma volume_diag_zero : volume {p : ℝ × ℝ | p.1 = p.2} = 0 := by
  have hmeas : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
    measurableSet_eq_fun measurable_fst measurable_snd
  rw [Measure.volume_eq_prod, Measure.prod_apply hmeas]
  have hzero : (fun x : ℝ => volume (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2})) = fun _ => 0 := by
    ext x
    have hsec : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} := by ext y; simp [eq_comm]
    rw [hsec, Real.volume_singleton]
  rw [hzero, lintegral_zero]

lemma volume_tri_half {L : ℝ} (hL : 0 ≤ L) :
    volume {p : ℝ × ℝ | 0 < p.1 ∧ p.1 ≤ L ∧ 0 ≤ p.2 ∧ p.2 < p.1} =
      ENNReal.ofReal (L * L / 2) := by
  let Δ : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ p.1 ≤ L ∧ 0 ≤ p.2 ∧ p.2 < p.1}
  let Δ' : Set (ℝ × ℝ) := Prod.swap ⁻¹' Δ
  let D : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ p.1 ≤ L ∧ p.1 = p.2}
  have hΔ_meas : MeasurableSet Δ :=
    measurableSet_prod_pair (measurableSet_lt measurable_const measurable_fst)
      (measurableSet_prod_pair (measurableSet_le measurable_fst measurable_const)
        (measurableSet_prod_pair (measurableSet_le measurable_const measurable_snd)
          (measurableSet_lt measurable_snd measurable_fst)))
  have hΔ'_eq : Δ' = {p : ℝ × ℝ | 0 < p.2 ∧ p.2 ≤ L ∧ 0 ≤ p.1 ∧ p.1 < p.2} := by
    ext ⟨x, y⟩; simp [Δ', Δ]
  have hΔ'_meas : MeasurableSet Δ' := measurable_swap hΔ_meas
  have hvol_swap : volume Δ' = volume Δ := by
    have hp : MeasurePreserving Prod.swap (volume : Measure (ℝ × ℝ)) volume :=
      ⟨measurable_swap, by rw [Measure.volume_eq_prod, Measure.prod_swap]⟩
    exact hp.measure_preimage hΔ_meas.nullMeasurableSet
  have hD_meas : MeasurableSet D :=
    measurableSet_prod_pair (measurableSet_lt measurable_const measurable_fst)
      (measurableSet_prod_pair (measurableSet_le measurable_fst measurable_const)
        (measurableSet_eq_fun measurable_fst measurable_snd))
  have hvol_D : volume D = 0 :=
    le_antisymm ((measure_mono (fun p hp => hp.2.2)).trans volume_diag_zero.le) bot_le
  have hsub1 : Set.Ioc 0 L ×ˢ Set.Ioc 0 L ⊆ Δ ∪ Δ' ∪ D := by
    intro ⟨x, y⟩ ⟨⟨hx0, hxL⟩, ⟨hy0, hyL⟩⟩
    rcases lt_trichotomy y x with h | h | h
    · exact Or.inl (Or.inl ⟨hx0, hxL, hy0.le, h⟩)
    · exact Or.inr ⟨hx0, hxL, h.symm⟩
    · refine Or.inl (Or.inr ?_)
      rw [hΔ'_eq]; exact ⟨hy0, hyL, hx0.le, h⟩
  have hsub2 : Δ ∪ Δ' ∪ D ⊆ Set.Icc 0 L ×ˢ Set.Icc 0 L := by
    intro ⟨x, y⟩ h
    rcases h with (⟨hx0, hxL, hy0, hyx⟩ | h') | ⟨hx0, hxL, heq⟩
    · exact ⟨⟨hx0.le, hxL⟩, ⟨hy0, hyx.le.trans hxL⟩⟩
    · rw [hΔ'_eq] at h'
      exact ⟨⟨h'.2.2.1, h'.2.2.2.le.trans h'.2.1⟩, ⟨h'.1.le, h'.2.1⟩⟩
    · exact ⟨⟨hx0.le, hxL⟩, ⟨hx0.le.trans heq.le, heq ▸ hxL⟩⟩
  have hvol_lo : volume (Set.Ioc 0 L ×ˢ Set.Ioc 0 L) = ENNReal.ofReal (L * L) := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul hL]
  have hvol_hi : volume (Set.Icc 0 L ×ˢ Set.Icc 0 L) = ENNReal.ofReal (L * L) := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, sub_zero, ← ENNReal.ofReal_mul hL]
  have hvol_U : volume (Δ ∪ Δ' ∪ D) = ENNReal.ofReal (L * L) :=
    le_antisymm ((measure_mono hsub2).trans hvol_hi.le) (hvol_lo.symm.le.trans (measure_mono hsub1))
  have hdisj1 : Disjoint Δ Δ' := by
    rw [Set.disjoint_left]; intro ⟨x, y⟩ hx hy; rw [hΔ'_eq] at hy; linarith [hx.2.2.2, hy.2.2.2]
  have hdisj2 : Disjoint (Δ ∪ Δ') D := by
    rw [Set.disjoint_left]; intro ⟨x, y⟩ hxy hd
    rcases hxy with hx | hy
    · linarith [hx.2.2.2, hd.2.2]
    · rw [hΔ'_eq] at hy; linarith [hy.2.2.2, hd.2.2]
  have hfin : volume Δ ≠ ⊤ := by
    have hle : volume Δ ≤ volume (Δ ∪ Δ' ∪ D) :=
      measure_mono (Set.subset_union_left.trans Set.subset_union_left)
    rw [hvol_U] at hle
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  rw [measure_union hdisj2 hD_meas, measure_union hdisj1 hΔ'_meas, hvol_swap, hvol_D, add_zero] at hvol_U
  have hreal := congrArg ENNReal.toReal hvol_U
  rw [ENNReal.toReal_add hfin hfin, ENNReal.toReal_ofReal (mul_nonneg hL hL)] at hreal
  have heq_real : (volume Δ).toReal = L * L / 2 := by linarith
  rw [← ENNReal.ofReal_toReal hfin, heq_real]

lemma vol1D_three_zero_enn {L₀ L₁ L₂ : ℝ} (h₀ : 0 ≤ L₀) (h₁ : 0 ≤ L₁) (h₂ : 0 ≤ L₂) :
    volume {p : ℝ × ℝ | ∃ x ∈ Set.Icc 0 L₀,
      x - p.1 ∈ Set.Icc 0 L₁ ∧ x - p.2 ∈ Set.Icc 0 L₂} =
      ENNReal.ofReal (L₀ * L₁ + L₀ * L₂ + L₁ * L₂) := by
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | ∃ x ∈ Set.Icc 0 L₀,
    x - p.1 ∈ Set.Icc 0 L₁ ∧ x - p.2 ∈ Set.Icc 0 L₂}
  have hS_eq : S = {p : ℝ × ℝ | (-L₁ ≤ p.1 ∧ p.1 ≤ L₀) ∧ (-L₂ ≤ p.2 ∧ p.2 ≤ L₀) ∧
      (-L₁ ≤ p.1 - p.2 ∧ p.1 - p.2 ≤ L₂)} := by
    ext ⟨u, v⟩
    simp only [S, Set.mem_ofPred_eq, Set.mem_Icc]
    constructor
    · rintro ⟨x, ⟨hx0, hxL⟩, ⟨hu0, huL⟩, ⟨hv0, hvL⟩⟩
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · rintro ⟨⟨hu0, huL⟩, ⟨hv0, hvL⟩, ⟨hd0, hdL⟩⟩
      refine ⟨max 0 (max u v), ⟨le_max_left _ _, max_le h₀ (max_le huL hvL)⟩, ?_, ?_⟩
      · exact ⟨le_sub_iff_add_le.mpr (by linarith [le_trans (le_max_left u v) (le_max_right 0 (max u v))]),
          sub_le_iff_le_add.mpr (max_le (by linarith) (max_le (by linarith) (by linarith)))⟩
      · exact ⟨le_sub_iff_add_le.mpr (by linarith [le_trans (le_max_right u v) (le_max_right 0 (max u v))]),
          sub_le_iff_le_add.mpr (max_le (by linarith) (max_le (by linarith) (by linarith)))⟩
  let R : Set (ℝ × ℝ) := Set.Icc (-L₁) L₀ ×ˢ Set.Icc (-L₂) L₀
  let T₁ : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ p.1 ≤ L₀ ∧ -L₂ ≤ p.2 ∧ p.2 < p.1 - L₂}
  let T₂ : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.2 ∧ p.2 ≤ L₀ ∧ -L₁ ≤ p.1 ∧ p.1 < p.2 - L₁}
  let Δ : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ p.1 ≤ L₀ ∧ 0 ≤ p.2 ∧ p.2 < p.1}
  have hS_meas : MeasurableSet S := by
    rw [hS_eq]
    exact measurableSet_prod_pair
      (measurableSet_prod_pair (measurableSet_le measurable_const measurable_fst)
        (measurableSet_le measurable_fst measurable_const))
      (measurableSet_prod_pair
        (measurableSet_prod_pair (measurableSet_le measurable_const measurable_snd)
          (measurableSet_le measurable_snd measurable_const))
        (measurableSet_prod_pair (measurableSet_le measurable_const (measurable_fst.sub measurable_snd))
          (measurableSet_le (measurable_fst.sub measurable_snd) measurable_const)))
  have hT₁_meas : MeasurableSet T₁ :=
    measurableSet_prod_pair (measurableSet_lt measurable_const measurable_fst)
      (measurableSet_prod_pair (measurableSet_le measurable_fst measurable_const)
        (measurableSet_prod_pair (measurableSet_le measurable_const measurable_snd)
          (measurableSet_lt measurable_snd (measurable_fst.sub measurable_const))))
  have hT₂_meas : MeasurableSet T₂ :=
    measurableSet_prod_pair (measurableSet_lt measurable_const measurable_snd)
      (measurableSet_prod_pair (measurableSet_le measurable_snd measurable_const)
        (measurableSet_prod_pair (measurableSet_le measurable_const measurable_fst)
          (measurableSet_lt measurable_fst (measurable_snd.sub measurable_const))))
  have hΔ_meas : MeasurableSet Δ :=
    measurableSet_prod_pair (measurableSet_lt measurable_const measurable_fst)
      (measurableSet_prod_pair (measurableSet_le measurable_fst measurable_const)
        (measurableSet_prod_pair (measurableSet_le measurable_const measurable_snd)
          (measurableSet_lt measurable_snd measurable_fst)))
  have hR_eq : R = S ∪ T₁ ∪ T₂ := by
    ext ⟨u, v⟩
    simp only [R, Set.mem_prod, Set.mem_Icc, Set.mem_union, T₁, T₂, Set.mem_ofPred_eq]
    rw [hS_eq]
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨hu0, huL⟩, ⟨hv0, hvL⟩⟩
      by_cases hd1 : u - v ≤ L₂
      · by_cases hd2 : -L₁ ≤ u - v
        · exact Or.inl (Or.inl ⟨⟨hu0, huL⟩, ⟨hv0, hvL⟩, ⟨hd2, hd1⟩⟩)
        · exact Or.inr ⟨by linarith, hvL, hu0, by linarith⟩
      · exact Or.inl (Or.inr ⟨by linarith, huL, hv0, by linarith⟩)
    · rintro ((⟨h1, h2, _⟩ | ⟨hu0, huL, hv0, huv⟩) | ⟨hv0, hvL, hu0, huv⟩)
      · exact ⟨h1, h2⟩
      · exact ⟨⟨by linarith, huL⟩, ⟨hv0, by linarith⟩⟩
      · exact ⟨⟨hu0, by linarith⟩, ⟨by linarith, hvL⟩⟩
  have hdisj1 : Disjoint S T₁ := by
    rw [Set.disjoint_left, hS_eq]; intro ⟨u, v⟩ hs ht; linarith [hs.2.2.2, ht.2.2.2]
  have hdisj2 : Disjoint (S ∪ T₁) T₂ := by
    rw [Set.disjoint_left, hS_eq]; intro ⟨u, v⟩ hst ht2
    rcases hst with hs | ht1
    · linarith [hs.2.2.1, ht2.2.2.2]
    · linarith [ht1.2.2.2, ht2.2.2.2]
  have hvol_T₁ : volume T₁ = ENNReal.ofReal (L₀ * L₀ / 2) := by
    have hpre : T₁ = (fun p : ℝ × ℝ => p + (0, L₂)) ⁻¹' Δ := by
      ext ⟨u, v⟩
      simp only [T₁, Δ, Set.mem_preimage, Prod.fst_add, Prod.snd_add, add_zero, Set.mem_ofPred_eq]
      exact ⟨fun ⟨a, b, c, d⟩ => ⟨a, b, by linarith, by linarith⟩,
        fun ⟨a, b, c, d⟩ => ⟨a, b, by linarith, by linarith⟩⟩
    rw [hpre, (measurePreserving_add_right volume (0, L₂)).measure_preimage hΔ_meas.nullMeasurableSet]
    exact volume_tri_half h₀
  have hvol_T₂ : volume T₂ = ENNReal.ofReal (L₀ * L₀ / 2) := by
    have hpre : T₂ = (fun p : ℝ × ℝ => (p.2, p.1 + L₁)) ⁻¹' Δ := by
      ext ⟨u, v⟩
      simp only [T₂, Δ, Set.mem_preimage, Set.mem_ofPred_eq]
      exact ⟨fun ⟨a, b, c, d⟩ => ⟨a, b, by linarith, by linarith⟩,
        fun ⟨a, b, c, d⟩ => ⟨a, b, by linarith, by linarith⟩⟩
    have hmp : MeasurePreserving (fun p : ℝ × ℝ => (p.2, p.1 + L₁)) volume volume := by
      have h1 : MeasurePreserving (fun p : ℝ × ℝ => p + (L₁, 0)) (volume : Measure (ℝ × ℝ)) volume :=
        measurePreserving_add_right volume (L₁, 0)
      have h2 : MeasurePreserving Prod.swap (volume : Measure (ℝ × ℝ)) volume :=
        ⟨measurable_swap, by rw [Measure.volume_eq_prod, Measure.prod_swap]⟩
      have hcomp : (fun p : ℝ × ℝ => (p.2, p.1 + L₁)) = Prod.swap ∘ (fun p : ℝ × ℝ => p + (L₁, 0)) := by
        ext ⟨a, b⟩ <;> simp
      rw [hcomp]
      exact h2.comp h1
    rw [hpre, hmp.measure_preimage hΔ_meas.nullMeasurableSet]
    exact volume_tri_half h₀
  have hvol_R : volume R = ENNReal.ofReal ((L₀ + L₁) * (L₀ + L₂)) := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
      ← ENNReal.ofReal_mul (by linarith)]
    ring_nf
  have hsum := congrArg volume hR_eq
  rw [measure_union hdisj2 hT₂_meas, measure_union hdisj1 hT₁_meas, hvol_R, hvol_T₁, hvol_T₂] at hsum
  have hfin : volume S ≠ ⊤ := by
    have hle : volume S ≤ volume R := measure_mono (hR_eq ▸ Set.subset_union_left.trans Set.subset_union_left)
    rw [hvol_R] at hle
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  have hreal := congrArg ENNReal.toReal hsum
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hfin, ENNReal.ofReal_ne_top⟩) ENNReal.ofReal_ne_top,
    ENNReal.toReal_add hfin ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by nlinarith),
    ENNReal.toReal_ofReal (by positivity)] at hreal
  have hval : (volume S).toReal = L₀ * L₁ + L₀ * L₂ + L₁ * L₂ := by linarith
  rw [← ENNReal.ofReal_toReal hfin, hval]

lemma vol1D_three_enn {a₀ b₀ a₁ b₁ a₂ b₂ : ℝ} (h₀ : a₀ ≤ b₀) (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) :
    volume {z : Fin 2 → ℝ | ∃ x ∈ Set.Icc a₀ b₀,
      x - z 0 ∈ Set.Icc a₁ b₁ ∧ x - z 1 ∈ Set.Icc a₂ b₂} =
      ENNReal.ofReal ((b₀ - a₀) * (b₁ - a₁) + (b₀ - a₀) * (b₂ - a₂) + (b₁ - a₁) * (b₂ - a₂)) := by
  let S₀ : Set (ℝ × ℝ) := {p : ℝ × ℝ | ∃ x ∈ Set.Icc 0 (b₀ - a₀),
    x - p.1 ∈ Set.Icc 0 (b₁ - a₁) ∧ x - p.2 ∈ Set.Icc 0 (b₂ - a₂)}
  let f : (Fin 2 → ℝ) → ℝ × ℝ := fun z => (z 0 - (a₀ - a₁), z 1 - (a₀ - a₂))
  have hpre : {z : Fin 2 → ℝ | ∃ x ∈ Set.Icc a₀ b₀,
      x - z 0 ∈ Set.Icc a₁ b₁ ∧ x - z 1 ∈ Set.Icc a₂ b₂} = f ⁻¹' S₀ := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, f, S₀, Set.mem_Icc]
    constructor
    · rintro ⟨x, ⟨hx0, hx1⟩, ⟨hu0, hu1⟩, ⟨hv0, hv1⟩⟩
      refine ⟨x - a₀, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · rintro ⟨y, ⟨hy0, hy1⟩, ⟨hu0, hu1⟩, ⟨hv0, hv1⟩⟩
      refine ⟨y + a₀, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hS₀_meas : MeasurableSet S₀ := by
    have hS₀_eq : S₀ = {p : ℝ × ℝ | (-(b₁ - a₁) ≤ p.1 ∧ p.1 ≤ b₀ - a₀) ∧
        (-(b₂ - a₂) ≤ p.2 ∧ p.2 ≤ b₀ - a₀) ∧ (-(b₁ - a₁) ≤ p.1 - p.2 ∧ p.1 - p.2 ≤ b₂ - a₂)} := by
      ext ⟨u, v⟩
      simp only [S₀, Set.mem_ofPred_eq, Set.mem_Icc]
      constructor
      · rintro ⟨x, ⟨hx0, hxL⟩, ⟨hu0, huL⟩, ⟨hv0, hvL⟩⟩
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      · rintro ⟨⟨hu0, huL⟩, ⟨hv0, hvL⟩, ⟨hd0, hdL⟩⟩
        refine ⟨max 0 (max u v), ⟨le_max_left _ _, max_le (sub_nonneg.mpr h₀) (max_le huL hvL)⟩, ?_, ?_⟩
        · exact ⟨le_sub_iff_add_le.mpr (by linarith [le_trans (le_max_left u v) (le_max_right 0 (max u v))]),
            sub_le_iff_le_add.mpr (max_le (by linarith) (max_le (by linarith) (by linarith)))⟩
        · exact ⟨le_sub_iff_add_le.mpr (by linarith [le_trans (le_max_right u v) (le_max_right 0 (max u v))]),
            sub_le_iff_le_add.mpr (max_le (by linarith) (max_le (by linarith) (by linarith)))⟩
    rw [hS₀_eq]
    exact measurableSet_prod_pair
      (measurableSet_prod_pair (measurableSet_le measurable_const measurable_fst)
        (measurableSet_le measurable_fst measurable_const))
      (measurableSet_prod_pair
        (measurableSet_prod_pair (measurableSet_le measurable_const measurable_snd)
          (measurableSet_le measurable_snd measurable_const))
        (measurableSet_prod_pair (measurableSet_le measurable_const (measurable_fst.sub measurable_snd))
          (measurableSet_le (measurable_fst.sub measurable_snd) measurable_const)))
  have hmp : MeasurePreserving f (volume : Measure (Fin 2 → ℝ)) volume := by
    have h1 : MeasurePreserving (fun z : Fin 2 → ℝ => z + ![-(a₀ - a₁), -(a₀ - a₂)]) volume volume :=
      measurePreserving_add_right volume ![-(a₀ - a₁), -(a₀ - a₂)]
    have h2 : MeasurePreserving (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)) volume volume :=
      volume_preserving_piFinTwo (fun _ => ℝ)
    have hcomp : f = (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)) ∘
        (fun z : Fin 2 → ℝ => z + ![-(a₀ - a₁), -(a₀ - a₂)]) := by
      ext z <;> simp [f, sub_eq_add_neg, Matrix.vecHead, Matrix.vecTail]
    rw [hcomp]
    exact h2.comp h1
  rw [hpre, hmp.measure_preimage hS₀_meas.nullMeasurableSet]
  exact vol1D_three_zero_enn (sub_nonneg.mpr h₀) (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)

lemma convex_interval_of_compact_convex {S : Set ℝ} (hSc : IsCompact S) (hSx : Convex ℝ S)
    (hSne : S.Nonempty) :
    ∃ a b : ℝ, a ≤ b ∧ S = Set.Icc a b := by
  let a := sInf S
  let b := sSup S
  have hbddB : BddBelow S := hSc.bddBelow
  have hbddA : BddAbove S := hSc.bddAbove
  have ha : a ∈ S := hSc.isClosed.csInf_mem hSne hbddB
  have hb : b ∈ S := hSc.isClosed.csSup_mem hSne hbddA
  have hab : a ≤ b := csInf_le hbddB hb
  refine ⟨a, b, hab, Set.Subset.antisymm (fun x hx => ⟨csInf_le hbddB hx, le_csSup hbddA hx⟩) ?_⟩
  intro x ⟨hax, hxb⟩
  exact hSx.ordConnected.out ha hb ⟨hax, hxb⟩

lemma volume_add_Icc_fst (K : Set (ℝ × ℝ)) (hKc : IsCompact K) (hKx : Convex ℝ K)
    (hKne : K.Nonempty) {α : ℝ} (hα : 0 ≤ α) :
    ∃ ymin ymax : ℝ, ymin ≤ ymax ∧
      (∀ p ∈ K, ymin ≤ p.2 ∧ p.2 ≤ ymax) ∧
      (∀ y ∈ Set.Icc ymin ymax, ∃ x, (x, y) ∈ K) ∧
      (volume {p : ℝ × ℝ | ∃ k ∈ K, k.2 = p.2 ∧ p.1 - k.1 ∈ Set.Icc 0 α}).toReal =
        (volume K).toReal + (ymax - ymin) * α := by
  let π₂K : Set ℝ := Prod.snd '' K
  have hπc : IsCompact π₂K := hKc.image continuous_snd
  have hπx : Convex ℝ π₂K := hKx.linear_image (LinearMap.snd ℝ ℝ ℝ)
  have hπne : π₂K.Nonempty := hKne.image Prod.snd
  obtain ⟨ymin, ymax, hymin_max, hπeq⟩ := convex_interval_of_compact_convex hπc hπx hπne
  let K' : Set (ℝ × ℝ) := {p : ℝ × ℝ | ∃ k ∈ K, k.2 = p.2 ∧ p.1 - k.1 ∈ Set.Icc 0 α}
  have hK'c : IsCompact K' := by
    have heq : K' = (fun q : (ℝ × ℝ) × ℝ => (q.1.1 + q.2, q.1.2)) '' (K ×ˢ Set.Icc 0 α) := by
      ext ⟨p1, p2⟩
      simp only [K', Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod]
      constructor
      · rintro ⟨k, hk, h2, h1⟩
        exact ⟨(k, p1 - k.1), ⟨hk, h1⟩, Prod.ext (by ring) h2⟩
      · rintro ⟨⟨⟨k1, k2⟩, t⟩, ⟨hk, ht⟩, heq⟩
        have h1 : k1 + t = p1 := congrArg Prod.fst heq
        have h2 : k2 = p2 := congrArg Prod.snd heq
        exact ⟨(k1, k2), hk, h2, by rw [← h1]; simpa using ht⟩
    rw [heq]
    exact (hKc.prod isCompact_Icc).image (by fun_prop)
  have hsw : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) volume volume :=
    ⟨measurable_swap, by rw [Measure.volume_eq_prod, Measure.prod_swap]⟩
  have hvolK : volume K = ∫⁻ y : ℝ, volume {x : ℝ | (x, y) ∈ K} := by
    have hm : MeasurableSet (Prod.swap ⁻¹' K) := measurable_swap hKc.measurableSet
    rw [← hsw.measure_preimage hKc.measurableSet.nullMeasurableSet, Measure.volume_eq_prod, Measure.prod_apply hm]
    congr 1
  have hvolK' : volume K' = ∫⁻ y : ℝ, volume {x : ℝ | (x, y) ∈ K'} := by
    have hm : MeasurableSet (Prod.swap ⁻¹' K') := measurable_swap hK'c.measurableSet
    rw [← hsw.measure_preimage hK'c.measurableSet.nullMeasurableSet, Measure.volume_eq_prod, Measure.prod_apply hm]
    congr 1
  have hslice (y : ℝ) :
      volume {x : ℝ | (x, y) ∈ K'} =
        volume {x : ℝ | (x, y) ∈ K} + (if y ∈ Set.Icc ymin ymax then ENNReal.ofReal α else 0) := by
    by_cases hy : y ∈ Set.Icc ymin ymax
    · rw [if_pos hy]
      have hyπ : y ∈ π₂K := hπeq ▸ hy
      obtain ⟨k₀, hk₀, hk₀_eq⟩ := hyπ
      subst hk₀_eq
      let Sy : Set ℝ := {x : ℝ | (x, k₀.2) ∈ K}
      have hSy_c : IsCompact Sy := by
        have hsub : Sy ⊆ Prod.fst '' K := fun x hx => ⟨(x, k₀.2), hx, rfl⟩
        exact (hKc.image continuous_fst).of_isClosed_subset
          (hKc.isClosed.preimage (by fun_prop)) hsub
      have hSy_x : Convex ℝ Sy := by
        intro u hu v hv a b ha hb hab
        change (a • u + b • v, k₀.2) ∈ K
        have hcomb : a • (u, k₀.2) + b • (v, k₀.2) = (a • u + b • v, k₀.2) := by
          ext <;> simp [smul_eq_mul]; rw [← add_mul, hab, one_mul]
        rw [← hcomb]
        exact hKx hu hv ha hb hab
      have hSy_ne : Sy.Nonempty := ⟨k₀.1, hk₀⟩
      obtain ⟨l, r, hlr, hSy_eq⟩ := convex_interval_of_compact_convex hSy_c hSy_x hSy_ne
      have hS'y_eq : {x : ℝ | (x, k₀.2) ∈ K'} = Set.Icc l (r + α) := by
        ext x
        simp only [K', Set.mem_ofPred_eq, Set.mem_Icc]
        constructor
        · rintro ⟨k, hk, h2, h1⟩
          have hkSy : k.1 ∈ Sy := by
            show (k.1, k₀.2) ∈ K
            rw [← h2]; exact hk
          rw [hSy_eq] at hkSy
          exact ⟨by linarith [hkSy.1, h1.1], by linarith [hkSy.2, h1.2]⟩
        · rintro ⟨hx1, hx2⟩
          by_cases hx_r : x ≤ r
          · have hxSy : x ∈ Sy := hSy_eq ▸ ⟨hx1, hx_r⟩
            exact ⟨(x, k₀.2), hxSy, rfl, by simp [hα]⟩
          · have hrSy : r ∈ Sy := hSy_eq ▸ ⟨hlr, le_rfl⟩
            exact ⟨(r, k₀.2), hrSy, rfl, ⟨by linarith, by linarith⟩⟩
      have hSy_eq' : {x : ℝ | (x, k₀.2) ∈ K} = Set.Icc l r := hSy_eq
      rw [hS'y_eq, hSy_eq', Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_add (sub_nonneg.mpr hlr) hα]
      congr 1; ring
    · rw [if_neg hy]
      have h1 : {x : ℝ | (x, y) ∈ K} = ∅ := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hx
        exact hy (hπeq ▸ ⟨(x, y), hx, rfl⟩)
      have h2 : {x : ℝ | (x, y) ∈ K'} = ∅ := by
        ext x; simp only [K', Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨k, hk, h2, _⟩
        exact hy (hπeq ▸ ⟨k, hk, h2⟩)
      rw [h1, h2, measure_empty, add_zero]
  have hmeas_slice : Measurable (fun y : ℝ => volume {x : ℝ | (x, y) ∈ K}) := by
    have hm : MeasurableSet (Prod.swap ⁻¹' K) := measurable_swap hKc.measurableSet
    have := measurable_measure_prodMk_left (ν := (volume : Measure ℝ)) hm
    simpa [Set.preimage] using this
  have hvol_eq : volume K' = volume K + ENNReal.ofReal ((ymax - ymin) * α) := by
    rw [hvolK', hvolK]
    simp_rw [hslice]
    rw [lintegral_add_left hmeas_slice]
    congr 1
    have hind : (fun y : ℝ => if y ∈ Set.Icc ymin ymax then ENNReal.ofReal α else 0) =
        (Set.Icc ymin ymax).indicator (fun _ => ENNReal.ofReal α) := by
      ext y; simp [Set.indicator]
    rw [hind, lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc,
      mul_comm (ENNReal.ofReal α), ← ENNReal.ofReal_mul (sub_nonneg.mpr hymin_max)]
  have hfin : volume K ≠ ⊤ := hKc.measure_lt_top.ne
  refine ⟨ymin, ymax, hymin_max, fun p hp => ?_, fun y hy => ?_, ?_⟩
  · have hmem : p.2 ∈ π₂K := ⟨p, hp, rfl⟩
    rwa [hπeq] at hmem
  · obtain ⟨k, hp, hkeq⟩ := hπeq ▸ hy
    subst hkeq
    exact ⟨k.1, hp⟩
  · rw [hvol_eq, ENNReal.toReal_add hfin ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (mul_nonneg (sub_nonneg.mpr hymin_max) hα)]

lemma volume_add_Box2 (K : Set (ℝ × ℝ)) (hKc : IsCompact K) (hKx : Convex ℝ K)
    (hKne : K.Nonempty) :
    ∃ xmin xmax ymin ymax : ℝ, xmin ≤ xmax ∧ ymin ≤ ymax ∧
      ∀ (α β : ℝ), 0 ≤ α → 0 ≤ β →
        (volume {p : ℝ × ℝ | ∃ k ∈ K, p.1 - k.1 ∈ Set.Icc 0 α ∧ p.2 - k.2 ∈ Set.Icc 0 β}).toReal =
          α * β + α * (ymax - ymin) + β * (xmax - xmin) + (volume K).toReal := by
  obtain ⟨xmin, xmax, hxmin_max, hπ₁eq⟩ := convex_interval_of_compact_convex
    (hKc.image continuous_fst) (hKx.linear_image (LinearMap.fst ℝ ℝ ℝ)) (hKne.image Prod.fst)
  obtain ⟨ymin, ymax, hymin_max, hπ₂eq⟩ := convex_interval_of_compact_convex
    (hKc.image continuous_snd) (hKx.linear_image (LinearMap.snd ℝ ℝ ℝ)) (hKne.image Prod.snd)
  refine ⟨xmin, xmax, ymin, ymax, hxmin_max, hymin_max, fun α β hα hβ => ?_⟩
  let K' : Set (ℝ × ℝ) := {p : ℝ × ℝ | ∃ k ∈ K, k.2 = p.2 ∧ p.1 - k.1 ∈ Set.Icc 0 α}
  have hK'c : IsCompact K' := by
    have heq : K' = (fun q : (ℝ × ℝ) × ℝ => (q.1.1 + q.2, q.1.2)) '' (K ×ˢ Set.Icc 0 α) := by
      ext ⟨p1, p2⟩
      simp only [K', Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod]
      constructor
      · rintro ⟨k, hk, h2, h1⟩
        exact ⟨(k, p1 - k.1), ⟨hk, h1⟩, Prod.ext (by ring) h2⟩
      · rintro ⟨⟨⟨k1, k2⟩, t⟩, ⟨hk, ht⟩, heq⟩
        have h1 : k1 + t = p1 := congrArg Prod.fst heq
        have h2 : k2 = p2 := congrArg Prod.snd heq
        exact ⟨(k1, k2), hk, h2, by rw [← h1]; simpa using ht⟩
    rw [heq]
    exact (hKc.prod isCompact_Icc).image (by fun_prop)
  have hK'x : Convex ℝ K' := by
    intro p hp q hq a b ha hb hab
    obtain ⟨kp, hkp, hp2, hp1⟩ := hp
    obtain ⟨kq, hkq, hq2, hq1⟩ := hq
    refine ⟨a • kp + b • kq, hKx hkp hkq ha hb hab, ?_, ?_⟩
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, hp2, hq2]
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Set.mem_Icc] at hp1 hq1 ⊢
      constructor <;> nlinarith
  have hK'ne : K'.Nonempty := by
    obtain ⟨k, hk⟩ := hKne
    exact ⟨k, k, hk, rfl, by simp [hα]⟩
  obtain ⟨ymin', ymax', hymin'_max, hK'y_bd, hK'y_mem, hvol_K'⟩ := volume_add_Icc_fst K hKc hKx hKne hα
  have hymin_eq : ymin' = ymin := by
    apply le_antisymm
    · have hy : ymin ∈ Prod.snd '' K := hπ₂eq ▸ ⟨le_rfl, hymin_max⟩
      obtain ⟨k, hk, hkeq⟩ := hy
      have := (hK'y_bd k hk).1
      linarith
    · obtain ⟨x, hx⟩ := hK'y_mem ymin' ⟨le_rfl, hymin'_max⟩
      have hk2 : (x, ymin').2 ∈ Set.Icc ymin ymax := hπ₂eq ▸ ⟨(x, ymin'), hx, rfl⟩
      exact hk2.1
  have hymax_eq : ymax' = ymax := by
    apply le_antisymm
    · obtain ⟨x, hx⟩ := hK'y_mem ymax' ⟨hymin'_max, le_rfl⟩
      have hk2 : (x, ymax').2 ∈ Set.Icc ymin ymax := hπ₂eq ▸ ⟨(x, ymax'), hx, rfl⟩
      exact hk2.2
    · have hy : ymax ∈ Prod.snd '' K := hπ₂eq ▸ ⟨hymin_max, le_rfl⟩
      obtain ⟨k, hk, hkeq⟩ := hy
      have := (hK'y_bd k hk).2
      linarith
  rw [hymin_eq, hymax_eq] at hvol_K'
  let K's : Set (ℝ × ℝ) := Prod.swap '' K'
  have hK'sc : IsCompact K's := hK'c.image continuous_swap
  have hK'sx : Convex ℝ K's := by
    intro p hp q hq a b ha hb hab
    obtain ⟨p', hp', rfl⟩ := hp
    obtain ⟨q', hq', rfl⟩ := hq
    exact ⟨a • p' + b • q', hK'x hp' hq' ha hb hab, by ext <;> simp⟩
  have hK'sne : K's.Nonempty := hK'ne.image Prod.swap
  obtain ⟨xmin', xmax', hxmin'_max, hK'sx_bd, hK'sx_mem, hvol_K''⟩ := volume_add_Icc_fst K's hK'sc hK'sx hK'sne hβ
  have hxmin_eq : xmin' = xmin := by
    apply le_antisymm
    · have hx : xmin ∈ Prod.fst '' K := hπ₁eq ▸ ⟨le_rfl, hxmin_max⟩
      obtain ⟨k, hk, hkeq⟩ := hx
      have hmem : (k.2, k.1) ∈ K's := ⟨k, ⟨k, hk, rfl, by simp [hα]⟩, rfl⟩
      have := (hK'sx_bd (k.2, k.1) hmem).1
      dsimp at this; linarith
    · obtain ⟨x, hx⟩ := hK'sx_mem xmin' ⟨le_rfl, hxmin'_max⟩
      obtain ⟨p', ⟨k, hk, _, h1⟩, hp'⟩ := hx
      have hfst : p'.1 = xmin' := congrArg Prod.snd hp'
      have hk1 : k.1 ∈ Set.Icc xmin xmax := hπ₁eq ▸ ⟨k, hk, rfl⟩
      linarith [hk1.1, h1.1]
  have hxmax_eq : xmax' = xmax + α := by
    apply le_antisymm
    · obtain ⟨x, hx⟩ := hK'sx_mem xmax' ⟨hxmin'_max, le_rfl⟩
      obtain ⟨p', ⟨k, hk, _, h1⟩, hp'⟩ := hx
      have hfst : p'.1 = xmax' := congrArg Prod.snd hp'
      have hk1 : k.1 ∈ Set.Icc xmin xmax := hπ₁eq ▸ ⟨k, hk, rfl⟩
      linarith [hk1.2, h1.2]
    · have hx : xmax ∈ Prod.fst '' K := hπ₁eq ▸ ⟨hxmin_max, le_rfl⟩
      obtain ⟨k, hk, hkeq⟩ := hx
      have hmem : (k.2, k.1 + α) ∈ K's :=
        ⟨(k.1 + α, k.2), ⟨k, hk, rfl, by simp [hα]⟩, rfl⟩
      have := (hK'sx_bd (k.2, k.1 + α) hmem).2
      dsimp at this; linarith
  have hsw : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) volume volume :=
    ⟨measurable_swap, by rw [Measure.volume_eq_prod, Measure.prod_swap]⟩
  have hvol_K's : volume K's = volume K' := by
    have hpre : K' = Prod.swap ⁻¹' K's := by
      ext ⟨a, b⟩; simp [K's]
    rw [hpre]
    exact (hsw.measure_preimage hK'sc.measurableSet.nullMeasurableSet).symm
  have hK''_eq : {p : ℝ × ℝ | ∃ k ∈ K, p.1 - k.1 ∈ Set.Icc 0 α ∧ p.2 - k.2 ∈ Set.Icc 0 β} =
      Prod.swap ⁻¹' {q : ℝ × ℝ | ∃ k' ∈ K's, k'.2 = q.2 ∧ q.1 - k'.1 ∈ Set.Icc 0 β} := by
    ext ⟨p1, p2⟩
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Prod.swap_prod_mk, K's, Set.mem_image, K']
    constructor
    · rintro ⟨k, hk, h1, h2⟩
      refine ⟨(k.2, p1), ⟨(p1, k.2), ⟨k, hk, rfl, h1⟩, rfl⟩, rfl, h2⟩
    · rintro ⟨k', ⟨p', ⟨k, hk, h2, h1⟩, rfl⟩, heq2, heq1⟩
      dsimp at heq2 heq1
      rw [heq2] at h1
      rw [← h2] at heq1
      exact ⟨k, hk, h1, heq1⟩
  have hK''_meas : MeasurableSet {q : ℝ × ℝ | ∃ k' ∈ K's, k'.2 = q.2 ∧ q.1 - k'.1 ∈ Set.Icc 0 β} := by
    have heq : {q : ℝ × ℝ | ∃ k' ∈ K's, k'.2 = q.2 ∧ q.1 - k'.1 ∈ Set.Icc 0 β} =
        (fun q : (ℝ × ℝ) × ℝ => (q.1.1 + q.2, q.1.2)) '' (K's ×ˢ Set.Icc 0 β) := by
      ext ⟨q1, q2⟩
      simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod]
      constructor
      · rintro ⟨k, hk, h2, h1⟩
        exact ⟨(k, q1 - k.1), ⟨hk, h1⟩, Prod.ext (by ring) h2⟩
      · rintro ⟨⟨⟨k1, k2⟩, t⟩, ⟨hk, ht⟩, heq⟩
        have h1 : k1 + t = q1 := congrArg Prod.fst heq
        have h2 : k2 = q2 := congrArg Prod.snd heq
        exact ⟨(k1, k2), hk, h2, ⟨by dsimp; linarith [ht.1], by dsimp; linarith [ht.2]⟩⟩
    rw [heq]
    exact ((hK'sc.prod isCompact_Icc).image (by fun_prop)).isClosed.measurableSet
  have hm := hsw.measure_preimage hK''_meas.nullMeasurableSet
  rw [hK''_eq]
  erw [hm]
  rw [hvol_K'', hvol_K's, hvol_K', hxmin_eq, hxmax_eq]
  ring

/-! ### Part 3: Space 1 and Space 2 box characterization & volume factorization -/

def Box1 (a b : ℝ) : Set (Space 1) := Set.pi Set.univ (fun _ => Set.Icc a b)

def Box2 (a₀ b₀ a₁ b₁ : ℝ) : Set (Space 2) :=
  Set.pi Set.univ ![Set.Icc a₀ b₀, Set.Icc a₁ b₁]

lemma relativeTranslationVolume_empty_head {n : ℕ} (rest : List (Set (Space n))) :
    relativeTranslationVolume ((∅ : Set (Space n)) :: rest) = 0 := by
  simp [relativeTranslationVolume]

lemma relativeTranslationVolume_empty_two {n : ℕ} (A₀ : Set (Space n)) :
    relativeTranslationVolume [A₀, (∅ : Set (Space n))] = 0 := by
  dsimp only [relativeTranslationVolume]
  have hempty : {z : Fin [(∅ : Set (Space n))].length → Space n |
      ∃ x ∈ A₀, ∀ j, x - z j ∈ ([∅] : List (Set (Space n))).get j} = ∅ := by
    ext z; simp
  rw [hempty]
  simp

lemma relativeTranslationVolume_empty_three_mid {n : ℕ} (A₀ A₂ : Set (Space n)) :
    relativeTranslationVolume [A₀, (∅ : Set (Space n)), A₂] = 0 := by
  dsimp only [relativeTranslationVolume]
  have hempty : {z : Fin [(∅ : Set (Space n)), A₂].length → Space n |
      ∃ x ∈ A₀, ∀ j, x - z j ∈ ([∅, A₂] : List (Set (Space n))).get j} = ∅ := by
    ext z; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨x, _, h⟩; exact h 0
  rw [hempty]
  simp

lemma relativeTranslationVolume_empty_three_last {n : ℕ} (A₀ A₁ : Set (Space n)) :
    relativeTranslationVolume [A₀, A₁, (∅ : Set (Space n))] = 0 := by
  dsimp only [relativeTranslationVolume]
  have hempty : {z : Fin [A₁, (∅ : Set (Space n))].length → Space n |
      ∃ x ∈ A₀, ∀ j, x - z j ∈ ([A₁, ∅] : List (Set (Space n))).get j} = ∅ := by
    ext z; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨x, _, h⟩; exact h 1
  rw [hempty]
  simp

def piLinearEquiv {n m : ℕ} (Φ : Space n ≃ₗ[ℝ] Space n) :
    (Fin m → Space n) ≃ₗ[ℝ] (Fin m → Space n) where
  toFun z i := Φ (z i)
  invFun w i := Φ.symm (w i)
  left_inv z := by ext i; simp
  right_inv w := by ext i; simp
  map_add' z w := by ext i; simp
  map_smul' c z := by ext i; simp

lemma piLinearEquiv_det_ne_zero {n m : ℕ} (Φ : Space n ≃ₗ[ℝ] Space n) :
    LinearMap.det ((piLinearEquiv (m := m) Φ).toLinearMap) ≠ 0 := by
  let e := piLinearEquiv (m := m) Φ
  have hcomp : e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id := by
    ext w i; simp [e, piLinearEquiv]
  have hdet := congrArg LinearMap.det hcomp
  rw [LinearMap.det_comp, LinearMap.det_id] at hdet
  exact left_ne_zero_of_mul_eq_one hdet

lemma relativeTranslationVolume_linearEquiv_two {n : ℕ} (Φ : Space n ≃ₗ[ℝ] Space n) :
    ∃ c : ℝ, 0 < c ∧
      (∀ B₀ B₁ : Set (Space n),
        relativeTranslationVolume [B₀, B₁] = c * relativeTranslationVolume [Φ '' B₀, Φ '' B₁]) := by
  let Ψ : (Fin 1 → Space n) →ₗ[ℝ] (Fin 1 → Space n) := (piLinearEquiv (m := 1) Φ).toLinearMap
  let Ψc : (Fin 1 → Space n) →L[ℝ] (Fin 1 → Space n) := Ψ.toContinuousLinearMap
  have hdet_ne : LinearMap.det (Ψc : (Fin 1 → Space n) →ₗ[ℝ] (Fin 1 → Space n)) ≠ 0 :=
    piLinearEquiv_det_ne_zero (m := 1) Φ
  refine ⟨|(LinearMap.det (Ψc : (Fin 1 → Space n) →ₗ[ℝ] (Fin 1 → Space n)))⁻¹|,
    abs_pos.mpr (inv_ne_zero hdet_ne), fun B₀ B₁ => ?_⟩
  dsimp only [relativeTranslationVolume]
  have hpre : {z : Fin [B₁].length → Space n | ∃ x ∈ B₀, ∀ i, x - z i ∈ ([B₁] : List (Set (Space n))).get i} =
      Ψc ⁻¹' {w : Fin [Φ '' B₁].length → Space n | ∃ y ∈ Φ '' B₀, ∀ i, y - w i ∈ ([Φ '' B₁] : List (Set (Space n))).get i} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    constructor
    · rintro ⟨x, hx, h⟩
      refine ⟨Φ x, ⟨x, hx, rfl⟩, fun i => ?_⟩
      fin_cases i
      exact ⟨x - z 0, h 0, by simp [Ψc, Ψ, piLinearEquiv]⟩
    · rintro ⟨y, ⟨x, hx, rfl⟩, h⟩
      refine ⟨x, hx, fun i => ?_⟩
      fin_cases i
      obtain ⟨u, hu, hu_eq⟩ := h 0
      have hsub : Φ x - Φ (z 0) = Φ u := by simpa [Ψc, Ψ, piLinearEquiv] using hu_eq.symm
      rw [← map_sub] at hsub
      exact (Φ.injective hsub) ▸ hu
  have hm := Measure.addHaar_preimage_continuousLinearMap (volume : Measure (Fin 1 → Space n)) hdet_ne
    {w : Fin [Φ '' B₁].length → Space n | ∃ y ∈ Φ '' B₀, ∀ i, y - w i ∈ ([Φ '' B₁] : List (Set (Space n))).get i}
  rw [hpre]
  erw [hm]
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]

lemma relativeTranslationVolume_linearEquiv_three {n : ℕ} (Φ : Space n ≃ₗ[ℝ] Space n) :
    ∃ c : ℝ, 0 < c ∧
      (∀ B₀ B₁ B₂ : Set (Space n),
        relativeTranslationVolume [B₀, B₁, B₂] =
          c * relativeTranslationVolume [Φ '' B₀, Φ '' B₁, Φ '' B₂]) := by
  let Ψ : (Fin 2 → Space n) →ₗ[ℝ] (Fin 2 → Space n) := (piLinearEquiv (m := 2) Φ).toLinearMap
  let Ψc : (Fin 2 → Space n) →L[ℝ] (Fin 2 → Space n) := Ψ.toContinuousLinearMap
  have hdet_ne : LinearMap.det (Ψc : (Fin 2 → Space n) →ₗ[ℝ] (Fin 2 → Space n)) ≠ 0 :=
    piLinearEquiv_det_ne_zero (m := 2) Φ
  refine ⟨|(LinearMap.det (Ψc : (Fin 2 → Space n) →ₗ[ℝ] (Fin 2 → Space n)))⁻¹|,
    abs_pos.mpr (inv_ne_zero hdet_ne), fun B₀ B₁ B₂ => ?_⟩
  dsimp only [relativeTranslationVolume]
  have hpre : {z : Fin [B₁, B₂].length → Space n |
      ∃ x ∈ B₀, ∀ i, x - z i ∈ ([B₁, B₂] : List (Set (Space n))).get i} =
      Ψc ⁻¹' {w : Fin [Φ '' B₁, Φ '' B₂].length → Space n |
        ∃ y ∈ Φ '' B₀, ∀ i, y - w i ∈ ([Φ '' B₁, Φ '' B₂] : List (Set (Space n))).get i} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    constructor
    · rintro ⟨x, hx, h⟩
      refine ⟨Φ x, ⟨x, hx, rfl⟩, fun i => ?_⟩
      fin_cases i
      · exact ⟨x - z 0, h 0, by simp [Ψc, Ψ, piLinearEquiv]⟩
      · exact ⟨x - z 1, h 1, by simp [Ψc, Ψ, piLinearEquiv]⟩
    · rintro ⟨y, ⟨x, hx, rfl⟩, h⟩
      refine ⟨x, hx, fun i => ?_⟩
      fin_cases i
      · obtain ⟨u, hu, hu_eq⟩ := h 0
        have hsub : Φ x - Φ (z 0) = Φ u := by simpa [Ψc, Ψ, piLinearEquiv] using hu_eq.symm
        rw [← map_sub] at hsub
        exact (Φ.injective hsub) ▸ hu
      · obtain ⟨u, hu, hu_eq⟩ := h 1
        have hsub : Φ x - Φ (z 1) = Φ u := by simpa [Ψc, Ψ, piLinearEquiv] using hu_eq.symm
        rw [← map_sub] at hsub
        exact (Φ.injective hsub) ▸ hu
  have hm := Measure.addHaar_preimage_continuousLinearMap (volume : Measure (Fin 2 → Space n)) hdet_ne
    {w : Fin [Φ '' B₁, Φ '' B₂].length → Space n |
      ∃ y ∈ Φ '' B₀, ∀ i, y - w i ∈ ([Φ '' B₁, Φ '' B₂] : List (Set (Space n))).get i}
  rw [hpre]
  erw [hm]
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]

lemma smul_Box1 {a b : ℝ} {s : ℕ} (hs : 1 ≤ s) :
    (fun x : Space 1 => (s : ℝ) • x) '' Box1 a b = Box1 ((s : ℝ) * a) ((s : ℝ) * b) := by
  have hs0 : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
  ext y
  simp only [Set.mem_image, Box1, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_Icc]
  constructor
  · rintro ⟨x, hx, rfl⟩ i
    have := hx i
    exact ⟨mul_le_mul_of_nonneg_left this.1 hs0.le, mul_le_mul_of_nonneg_left this.2 hs0.le⟩
  · intro hy
    refine ⟨((s : ℝ)⁻¹) • y, fun i => ?_, ?_⟩
    · have := hy i
      exact ⟨(le_inv_mul_iff₀ hs0).mpr (by simpa [mul_comm] using this.1),
        (inv_mul_le_iff₀ hs0).mpr (by simpa [mul_comm] using this.2)⟩
    · ext i; simp [hs0.ne']

lemma smul_Box2 {a₀ b₀ a₁ b₁ : ℝ} {s : ℕ} (hs : 1 ≤ s) :
    (fun x : Space 2 => (s : ℝ) • x) '' Box2 a₀ b₀ a₁ b₁ =
      Box2 ((s : ℝ) * a₀) ((s : ℝ) * b₀) ((s : ℝ) * a₁) ((s : ℝ) * b₁) := by
  have hs0 : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
  ext y
  simp only [Set.mem_image, Box2, Set.mem_pi, Set.mem_univ, forall_const]
  constructor
  · rintro ⟨x, hx, rfl⟩ j
    fin_cases j
    · have h0 := hx 0; simp at h0
      exact ⟨mul_le_mul_of_nonneg_left h0.1 hs0.le, mul_le_mul_of_nonneg_left h0.2 hs0.le⟩
    · have h1 := hx 1; simp at h1
      exact ⟨mul_le_mul_of_nonneg_left h1.1 hs0.le, mul_le_mul_of_nonneg_left h1.2 hs0.le⟩
  · intro hy
    refine ⟨((s : ℝ)⁻¹) • y, fun j => ?_, ?_⟩
    · fin_cases j
      · have h0 := hy 0; simp at h0
        exact ⟨(le_inv_mul_iff₀ hs0).mpr (by simpa [mul_comm] using h0.1),
          (inv_mul_le_iff₀ hs0).mpr (by simpa [mul_comm] using h0.2)⟩
      · have h1 := hy 1; simp at h1
        exact ⟨(le_inv_mul_iff₀ hs0).mpr (by simpa [mul_comm] using h1.1),
          (inv_mul_le_iff₀ hs0).mpr (by simpa [mul_comm] using h1.2)⟩
    · ext i; simp [hs0.ne']

lemma neg_Box2 {a₀ b₀ a₁ b₁ : ℝ} :
    (fun x : Space 2 => -x) '' Box2 a₀ b₀ a₁ b₁ = Box2 (-b₀) (-a₀) (-b₁) (-a₁) := by
  ext y
  simp only [Set.mem_image, Box2, Set.mem_pi, Set.mem_univ, forall_const]
  constructor
  · rintro ⟨x, hx, rfl⟩ j
    fin_cases j
    · have h0 := hx 0; simp at h0
      exact ⟨neg_le_neg h0.2, neg_le_neg h0.1⟩
    · have h1 := hx 1; simp at h1
      exact ⟨neg_le_neg h1.2, neg_le_neg h1.1⟩
  · intro hy
    refine ⟨-y, fun j => ?_, neg_neg y⟩
    fin_cases j
    · have h0 := hy 0; simp at h0
      exact ⟨le_neg_of_le_neg h0.2, neg_le_of_neg_le h0.1⟩
    · have h1 := hy 1; simp at h1
      exact ⟨le_neg_of_le_neg h1.2, neg_le_of_neg_le h1.1⟩

lemma vol_Box1_two {a₀ b₀ a₁ b₁ : ℝ} (h₀ : a₀ ≤ b₀) (h₁ : a₁ ≤ b₁) :
    relativeTranslationVolume [Box1 a₀ b₀, Box1 a₁ b₁] = (b₀ - a₀) + (b₁ - a₁) := by
  dsimp only [relativeTranslationVolume]
  let f : (Fin 1 → Space 1) ≃ (Fin 1 → ℝ) :=
    { toFun := fun z i => z i 0
      invFun := fun w i _ => w i
      left_inv := fun z => by ext i j; fin_cases j; rfl
      right_inv := fun w => by ext i; rfl }
  have hf_meas : Measurable f := by
    change Measurable (fun z : Fin 1 → Space 1 => fun i => z i 0)
    fun_prop
  have hmp : MeasurePreserving f (volume : Measure (Fin 1 → Space 1)) volume := by
    refine ⟨hf_meas, ?_⟩
    symm
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply hf_meas (MeasurableSet.univ_pi hs), volume_pi]
    have hpre : f ⁻¹' (Set.univ.pi s) = Set.univ.pi (fun i => Set.univ.pi (fun _ : Fin 1 => s i)) := by
      ext z; simp [f]
    rw [hpre, Measure.pi_pi]
    have hpi : ∀ (A : Set ℝ), (volume : Measure (Fin 1 → ℝ)) (Set.univ.pi fun _ => A) = volume A := by
      intro A
      rw [volume_pi, Measure.pi_pi, Fin.prod_univ_one]
    simp_rw [hpi]
  have hpre : {z : Fin [Box1 a₁ b₁].length → Space 1 |
      ∃ x ∈ Box1 a₀ b₀, ∀ i, x - z i ∈ ([Box1 a₁ b₁] : List (Set (Space 1))).get i} =
      f ⁻¹' {w : Fin 1 → ℝ | ∃ x ∈ Set.Icc a₀ b₀, x - w 0 ∈ Set.Icc a₁ b₁} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, f, Box1, Set.mem_pi, Set.mem_univ,
      forall_const, List.get_eq_getElem]
    constructor
    · rintro ⟨x, hx, h⟩
      exact ⟨x 0, hx 0, by simpa using h 0 0⟩
    · rintro ⟨x, hx, h⟩
      refine ⟨fun _ => x, fun _ => hx, fun i => ?_⟩
      fin_cases i
      intro j _; fin_cases j; exact h
  have hmeas : MeasurableSet {w : Fin 1 → ℝ | ∃ x ∈ Set.Icc a₀ b₀, x - w 0 ∈ Set.Icc a₁ b₁} := by
    have heq : {w : Fin 1 → ℝ | ∃ x ∈ Set.Icc a₀ b₀, x - w 0 ∈ Set.Icc a₁ b₁} =
        {w : Fin 1 → ℝ | a₀ - b₁ ≤ w 0 ∧ w 0 ≤ b₀ - a₁} := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_Icc]
      constructor
      · rintro ⟨x, ⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩; constructor <;> linarith
      · rintro ⟨hw0, hw1⟩
        refine ⟨max a₀ (w 0 + a₁), ⟨le_max_left _ _, max_le h₀ (by linarith)⟩, ?_⟩
        exact ⟨le_sub_iff_add_le.mpr (by linarith [le_max_right a₀ (w 0 + a₁)]),
          sub_le_iff_le_add.mpr (max_le (by linarith) (by linarith))⟩
    rw [heq]
    exact measurableSet_pair_fun
      (measurableSet_le (measurable_const : Measurable fun _ : Fin 1 → ℝ => a₀ - b₁) (measurable_pi_apply 0))
      (measurableSet_le (measurable_pi_apply 0) (measurable_const : Measurable fun _ : Fin 1 → ℝ => b₀ - a₁))
  have hm := hmp.measure_preimage hmeas.nullMeasurableSet
  rw [hpre]
  erw [hm]
  exact vol1D_two h₀ h₁

lemma vol_Box2_two {a₀ b₀ c₀ d₀ a₁ b₁ c₁ d₁ : ℝ}
    (ha₀ : a₀ ≤ b₀) (hc₀ : c₀ ≤ d₀) (ha₁ : a₁ ≤ b₁) (hc₁ : c₁ ≤ d₁) :
    relativeTranslationVolume [Box2 a₀ b₀ c₀ d₀, Box2 a₁ b₁ c₁ d₁] =
      ((b₀ - a₀) + (b₁ - a₁)) * ((d₀ - c₀) + (d₁ - c₁)) := by
  dsimp only [relativeTranslationVolume]
  let S₀ : Set ℝ := Set.Icc (a₀ - b₁) (b₀ - a₁)
  let S₁ : Set ℝ := Set.Icc (c₀ - d₁) (d₀ - c₁)
  let e1 : (Fin 1 → Space 2) ≃ᵐ Space 2 := MeasurableEquiv.funUnique (Fin 1) (Space 2)
  let e2 : Space 2 ≃ᵐ ℝ × ℝ := MeasurableEquiv.piFinTwo (fun _ => ℝ)
  have hmp : MeasurePreserving (e2 ∘ e1) (volume : Measure (Fin 1 → Space 2)) volume :=
    (volume_preserving_piFinTwo (fun _ => ℝ)).comp (volume_preserving_funUnique (Fin 1) (Space 2))
  have hpre : {z : Fin [Box2 a₁ b₁ c₁ d₁].length → Space 2 |
      ∃ x ∈ Box2 a₀ b₀ c₀ d₀, ∀ i, x - z i ∈ ([Box2 a₁ b₁ c₁ d₁] : List (Set (Space 2))).get i} =
      (e2 ∘ e1) ⁻¹' (S₀ ×ˢ S₁) := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Function.comp_apply, e1, e2,
      MeasurableEquiv.funUnique_apply, Fin.default_eq_zero, MeasurableEquiv.piFinTwo_apply,
      Set.mem_prod, S₀, S₁, Set.mem_Icc, Box2, Set.mem_pi, Set.mem_univ, forall_const,
      List.get_eq_getElem]
    constructor
    · rintro ⟨x, hx, hz⟩
      have hx0 := hx 0; have hx1 := hx 1
      have hz0 := hz 0 0; have hz1 := hz 0 1
      simp at hx0 hx1 hz0 hz1
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · rintro ⟨⟨h0a, h0b⟩, ⟨h1a, h1b⟩⟩
      let x : Space 2 := fun j => if j = 0 then max a₀ (z 0 0 + a₁) else max c₀ (z 0 1 + c₁)
      refine ⟨x, fun j => ?_, fun i => ?_⟩
      · fin_cases j
        · change max a₀ (z 0 0 + a₁) ∈ Set.Icc a₀ b₀
          exact ⟨le_max_left _ _, max_le ha₀ (by linarith)⟩
        · change max c₀ (z 0 1 + c₁) ∈ Set.Icc c₀ d₀
          exact ⟨le_max_left _ _, max_le hc₀ (by linarith)⟩
      · fin_cases i; intro j _; fin_cases j
        · change max a₀ (z 0 0 + a₁) - z 0 0 ∈ Set.Icc a₁ b₁
          exact ⟨le_sub_iff_add_le.mpr (by linarith [le_max_right a₀ (z 0 0 + a₁)]),
            sub_le_iff_le_add.mpr (max_le (by linarith) (by linarith))⟩
        · change max c₀ (z 0 1 + c₁) - z 0 1 ∈ Set.Icc c₁ d₁
          exact ⟨le_sub_iff_add_le.mpr (by linarith [le_max_right c₀ (z 0 1 + c₁)]),
            sub_le_iff_le_add.mpr (max_le (by linarith) (by linarith))⟩
  have hmeas : MeasurableSet (S₀ ×ˢ S₁) := measurableSet_Icc.prod measurableSet_Icc
  have hm := hmp.measure_preimage hmeas.nullMeasurableSet
  rw [hpre]
  erw [hm]
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)]
  ring

lemma vol_Box2_three {a₀ b₀ c₀ d₀ a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℝ}
    (ha₀ : a₀ ≤ b₀) (hc₀ : c₀ ≤ d₀) (ha₁ : a₁ ≤ b₁) (hc₁ : c₁ ≤ d₁) (ha₂ : a₂ ≤ b₂) (hc₂ : c₂ ≤ d₂) :
    relativeTranslationVolume [Box2 a₀ b₀ c₀ d₀, Box2 a₁ b₁ c₁ d₁, Box2 a₂ b₂ c₂ d₂] =
      ((b₀ - a₀) * (b₁ - a₁) + (b₀ - a₀) * (b₂ - a₂) + (b₁ - a₁) * (b₂ - a₂)) *
        ((d₀ - c₀) * (d₁ - c₁) + (d₀ - c₀) * (d₂ - c₂) + (d₁ - c₁) * (d₂ - c₂)) := by
  dsimp only [relativeTranslationVolume]
  let S₀ : Set (Fin 2 → ℝ) := {w | ∃ x ∈ Set.Icc a₀ b₀, x - w 0 ∈ Set.Icc a₁ b₁ ∧ x - w 1 ∈ Set.Icc a₂ b₂}
  let S₁ : Set (Fin 2 → ℝ) := {w | ∃ x ∈ Set.Icc c₀ d₀, x - w 0 ∈ Set.Icc c₁ d₁ ∧ x - w 1 ∈ Set.Icc c₂ d₂}
  let S₀p : Set (ℝ × ℝ) := {p | ∃ x ∈ Set.Icc a₀ b₀, x - p.1 ∈ Set.Icc a₁ b₁ ∧ x - p.2 ∈ Set.Icc a₂ b₂}
  let S₁p : Set (ℝ × ℝ) := {p | ∃ x ∈ Set.Icc c₀ d₀, x - p.1 ∈ Set.Icc c₁ d₁ ∧ x - p.2 ∈ Set.Icc c₂ d₂}
  have hS₀p_eq : S₀p = {p : ℝ × ℝ | (a₀ - b₁ ≤ p.1 ∧ p.1 ≤ b₀ - a₁) ∧
      (a₀ - b₂ ≤ p.2 ∧ p.2 ≤ b₀ - a₂) ∧ (a₂ - b₁ ≤ p.1 - p.2 ∧ p.1 - p.2 ≤ b₂ - a₁)} := by
    ext ⟨u, v⟩; simp only [S₀p, Set.mem_ofPred_eq, Set.mem_Icc]
    constructor
    · rintro ⟨x, ⟨hx0, hx1⟩, ⟨hu0, hu1⟩, ⟨hv0, hv1⟩⟩
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · rintro ⟨⟨hu0, hu1⟩, ⟨hv0, hv1⟩, ⟨hd0, hd1⟩⟩
      refine ⟨max a₀ (max (u + a₁) (v + a₂)), ⟨le_max_left _ _, max_le ha₀ (max_le (by linarith) (by linarith))⟩, ?_, ?_⟩
      · exact ⟨le_sub_iff_add_le.mpr (by linarith [le_max_left (u + a₁) (v + a₂), le_max_right a₀ (max (u + a₁) (v + a₂))]),
          sub_le_iff_le_add.mpr (max_le (by linarith) (max_le (by linarith) (by linarith)))⟩
      · exact ⟨le_sub_iff_add_le.mpr (by linarith [le_max_right (u + a₁) (v + a₂), le_max_right a₀ (max (u + a₁) (v + a₂))]),
          sub_le_iff_le_add.mpr (max_le (by linarith) (max_le (by linarith) (by linarith)))⟩
  have hS₁p_eq : S₁p = {p : ℝ × ℝ | (c₀ - d₁ ≤ p.1 ∧ p.1 ≤ d₀ - c₁) ∧
      (c₀ - d₂ ≤ p.2 ∧ p.2 ≤ d₀ - c₂) ∧ (c₂ - d₁ ≤ p.1 - p.2 ∧ p.1 - p.2 ≤ d₂ - c₁)} := by
    ext ⟨u, v⟩; simp only [S₁p, Set.mem_ofPred_eq, Set.mem_Icc]
    constructor
    · rintro ⟨x, ⟨hx0, hx1⟩, ⟨hu0, hu1⟩, ⟨hv0, hv1⟩⟩
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · rintro ⟨⟨hu0, hu1⟩, ⟨hv0, hv1⟩, ⟨hd0, hd1⟩⟩
      refine ⟨max c₀ (max (u + c₁) (v + c₂)), ⟨le_max_left _ _, max_le hc₀ (max_le (by linarith) (by linarith))⟩, ?_, ?_⟩
      · exact ⟨le_sub_iff_add_le.mpr (by linarith [le_max_left (u + c₁) (v + c₂), le_max_right c₀ (max (u + c₁) (v + c₂))]),
          sub_le_iff_le_add.mpr (max_le (by linarith) (max_le (by linarith) (by linarith)))⟩
      · exact ⟨le_sub_iff_add_le.mpr (by linarith [le_max_right (u + c₁) (v + c₂), le_max_right c₀ (max (u + c₁) (v + c₂))]),
          sub_le_iff_le_add.mpr (max_le (by linarith) (max_le (by linarith) (by linarith)))⟩
  have hS₀p_meas : MeasurableSet S₀p := by
    rw [hS₀p_eq]
    exact measurableSet_prod_pair
      (measurableSet_prod_pair (measurableSet_le measurable_const measurable_fst)
        (measurableSet_le measurable_fst measurable_const))
      (measurableSet_prod_pair
        (measurableSet_prod_pair (measurableSet_le measurable_const measurable_snd)
          (measurableSet_le measurable_snd measurable_const))
        (measurableSet_prod_pair (measurableSet_le measurable_const (measurable_fst.sub measurable_snd))
          (measurableSet_le (measurable_fst.sub measurable_snd) measurable_const)))
  have hS₁p_meas : MeasurableSet S₁p := by
    rw [hS₁p_eq]
    exact measurableSet_prod_pair
      (measurableSet_prod_pair (measurableSet_le measurable_const measurable_fst)
        (measurableSet_le measurable_fst measurable_const))
      (measurableSet_prod_pair
        (measurableSet_prod_pair (measurableSet_le measurable_const measurable_snd)
          (measurableSet_le measurable_snd measurable_const))
        (measurableSet_prod_pair (measurableSet_le measurable_const (measurable_fst.sub measurable_snd))
          (measurableSet_le (measurable_fst.sub measurable_snd) measurable_const)))
  let e1 : (Fin 2 → Space 2) ≃ᵐ Space 2 × Space 2 := MeasurableEquiv.piFinTwo (fun _ => Space 2)
  let e2 : Space 2 × Space 2 ≃ᵐ (ℝ × ℝ) × (ℝ × ℝ) :=
    (MeasurableEquiv.piFinTwo (fun _ => ℝ)).prodCongr (MeasurableEquiv.piFinTwo (fun _ => ℝ))
  have hmp1 : MeasurePreserving e1 (volume : Measure (Fin 2 → Space 2)) volume :=
    volume_preserving_piFinTwo (fun _ => Space 2)
  have hmp2 : MeasurePreserving e2 (volume : Measure (Space 2 × Space 2)) (volume.prod volume) := by
    have ha := volume_preserving_piFinTwo (fun _ : Fin 2 => ℝ)
    change MeasurePreserving (Prod.map (MeasurableEquiv.piFinTwo (fun _ => ℝ))
      (MeasurableEquiv.piFinTwo (fun _ => ℝ))) (volume.prod volume) (volume.prod volume)
    exact ha.prod ha
  have hmp : MeasurePreserving (e2 ∘ e1) (volume : Measure (Fin 2 → Space 2)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod] at hmp2
    exact hmp2.comp hmp1
  let Qset : Set ((ℝ × ℝ) × (ℝ × ℝ)) := {q | (q.1.1, q.2.1) ∈ S₀p ∧ (q.1.2, q.2.2) ∈ S₁p}
  have hpre : {z : Fin [Box2 a₁ b₁ c₁ d₁, Box2 a₂ b₂ c₂ d₂].length → Space 2 |
      ∃ x ∈ Box2 a₀ b₀ c₀ d₀, ∀ i, x - z i ∈ ([Box2 a₁ b₁ c₁ d₁, Box2 a₂ b₂ c₂ d₂] : List (Set (Space 2))).get i} =
      (e2 ∘ e1) ⁻¹' Qset := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Function.comp_apply, e1,
      MeasurableEquiv.piFinTwo_apply, Qset, S₀p, S₁p, Set.mem_Icc, Box2, Set.mem_pi,
      Set.mem_univ, forall_const, List.get_eq_getElem]
    have he2 : ∀ p : Space 2 × Space 2, e2 p = ((p.1 0, p.1 1), (p.2 0, p.2 1)) := fun _ => rfl
    rw [he2]
    dsimp only
    constructor
    · rintro ⟨x, hx, hz⟩
      have hx0 := hx 0; have hx1 := hx 1
      have hz00 := hz 0 0 (Set.mem_univ _); have hz01 := hz 0 1 (Set.mem_univ _)
      have hz10 := hz 1 0 (Set.mem_univ _); have hz11 := hz 1 1 (Set.mem_univ _)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Set.mem_Icc, Pi.sub_apply] at hx0 hx1 hz00 hz01 hz10 hz11
      exact ⟨⟨x 0, hx0, hz00, hz10⟩, ⟨x 1, hx1, hz01, hz11⟩⟩
    · rintro ⟨⟨x0, hx0, hz00, hz10⟩, ⟨x1, hx1, hz01, hz11⟩⟩
      refine ⟨![x0, x1], fun j => ?_, fun i => ?_⟩
      · fin_cases j <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Set.mem_Icc] <;> assumption
      · fin_cases i <;> intro j _ <;> fin_cases j <;>
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Set.mem_Icc, Pi.sub_apply] <;> assumption
  have hQ_meas : MeasurableSet Qset := by
    have hf0 : Measurable (fun q : (ℝ × ℝ) × (ℝ × ℝ) => (q.1.1, q.2.1)) := by fun_prop
    have hf1 : Measurable (fun q : (ℝ × ℝ) × (ℝ × ℝ) => (q.1.2, q.2.2)) := by fun_prop
    exact measurableSet_pair_fun (hS₀p_meas.preimage hf0) (hS₁p_meas.preimage hf1)
  have hm := hmp.measure_preimage hQ_meas.nullMeasurableSet
  rw [hpre]
  erw [hm]
  have hvolQ : (volume.prod volume) Qset = volume S₀p * volume S₁p := by
    rw [Measure.prod_apply hQ_meas]
    have hsec : ∀ p : ℝ × ℝ, (Prod.mk p ⁻¹' Qset) = (Prod.mk p.1 ⁻¹' S₀p) ×ˢ (Prod.mk p.2 ⁻¹' S₁p) := by
      intro p; ext r; simp [Qset]
    simp_rw [hsec]
    have hprod : ∀ p : ℝ × ℝ,
        (volume : Measure (ℝ × ℝ)) ((Prod.mk p.1 ⁻¹' S₀p) ×ˢ (Prod.mk p.2 ⁻¹' S₁p)) =
          volume (Prod.mk p.1 ⁻¹' S₀p) * volume (Prod.mk p.2 ⁻¹' S₁p) := by
      intro p; rw [Measure.volume_eq_prod, Measure.prod_prod]
    simp_rw [hprod]
    rw [Measure.volume_eq_prod, lintegral_prod_mul (f := fun x => volume (Prod.mk x ⁻¹' S₀p))
      (g := fun y => volume (Prod.mk y ⁻¹' S₁p))
      (measurable_measure_prodMk_left (ν := (volume : Measure ℝ)) hS₀p_meas).aemeasurable
      (measurable_measure_prodMk_left (ν := (volume : Measure ℝ)) hS₁p_meas).aemeasurable]
    rw [← Measure.prod_apply hS₀p_meas, ← Measure.prod_apply hS₁p_meas, ← Measure.volume_eq_prod]
  rw [hvolQ]
  have hS₀_vol : volume S₀p = ENNReal.ofReal ((b₀ - a₀) * (b₁ - a₁) + (b₀ - a₀) * (b₂ - a₂) + (b₁ - a₁) * (b₂ - a₂)) := by
    have hpre0 : S₀ = (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)) ⁻¹' S₀p := by
      ext w; simp [S₀, S₀p]
    have hm0 := (volume_preserving_piFinTwo (fun _ : Fin 2 => ℝ)).measure_preimage hS₀p_meas.nullMeasurableSet
    rw [← hm0, ← hpre0]
    exact vol1D_three_enn ha₀ ha₁ ha₂
  have hS₁_vol : volume S₁p = ENNReal.ofReal ((d₀ - c₀) * (d₁ - c₁) + (d₀ - c₀) * (d₂ - c₂) + (d₁ - c₁) * (d₂ - c₂)) := by
    have hpre1 : S₁ = (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)) ⁻¹' S₁p := by
      ext w; simp [S₁, S₁p]
    have hm1 := (volume_preserving_piFinTwo (fun _ : Fin 2 => ℝ)).measure_preimage hS₁p_meas.nullMeasurableSet
    rw [← hm1, ← hpre1]
    exact vol1D_three_enn hc₀ hc₁ hc₂
  rw [hS₀_vol, hS₁_vol, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by nlinarith), ENNReal.toReal_ofReal (by nlinarith)]

lemma polytope_dim1_box (P : Polytope 1) :
    P.val = ∅ ∨ ∃ a b : ℝ, a ≤ b ∧ P.val = Box1 a b := by
  classical
  obtain ⟨s, hs⟩ := P.property
  by_cases hne : s.Nonempty
  · right
    let s' : Finset ℝ := s.image (fun x => x 0)
    have hs' : s'.Nonempty := hne.image _
    let a := s'.min' hs'
    let b := s'.max' hs'
    have hab : a ≤ b := by
      obtain ⟨x₀, hx₀⟩ := hne
      have hx' : x₀ 0 ∈ s' := Finset.mem_image_of_mem _ hx₀
      exact (Finset.min'_le s' _ hx').trans (Finset.le_max' s' _ hx')
    refine ⟨a, b, hab, ?_⟩
    rw [← hs]
    apply Set.Subset.antisymm
    · refine convexHull_min (fun x hx => ?_) ?_
      · intro i _
        fin_cases i
        have hx' : x 0 ∈ s' := Finset.mem_image_of_mem _ hx
        exact ⟨Finset.min'_le s' _ hx', Finset.le_max' s' _ hx'⟩
      · exact convex_pi fun _ _ => convex_Icc a b
    · intro y hy
      have hy0 := hy 0 (Set.mem_univ _)
      simp only [Set.mem_Icc] at hy0
      obtain ⟨pa, hpa, hpa_eq⟩ := Finset.mem_image.mp (Finset.min'_mem s' hs')
      obtain ⟨pb, hpb, hpb_eq⟩ := Finset.mem_image.mp (Finset.max'_mem s' hs')
      by_cases heq : a = b
      · have hy_eq : y = pa := by
          ext i; fin_cases i
          change y 0 = pa 0
          linarith [hy0.1, hy0.2, hpa_eq, heq]
        rw [hy_eq]
        exact subset_convexHull ℝ (s : Set (Space 1)) hpa
      · have hlt : a < b := lt_of_le_of_ne hab heq
        let t : ℝ := (y 0 - a) / (b - a)
        have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hy0.1) (sub_pos.mpr hlt).le
        have ht1 : t ≤ 1 := (div_le_one (sub_pos.mpr hlt)).mpr (by linarith [hy0.2])
        have hcomb : (1 - t) • pa + t • pb = y := by
          ext i; fin_cases i
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          change (1 - t) * pa 0 + t * pb 0 = y 0
          rw [hpa_eq, hpb_eq]
          dsimp only [t]
          field_simp; ring
        rw [← hcomb]
        exact (convex_convexHull ℝ (s : Set (Space 1))) (subset_convexHull ℝ _ hpa)
          (subset_convexHull ℝ _ hpb) (by linarith) ht0 (by linarith)
  · left
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [← hs, hne]
    simp

lemma vectorSpan_image (Φ : Space 2 →ₗ[ℝ] Space 2) (s : Set (Space 2)) :
    vectorSpan ℝ (Φ '' s) = (vectorSpan ℝ s).map Φ := by
  rw [vectorSpan_def, vectorSpan_def, Submodule.map_span]
  congr 1
  ext w
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨w', hw', rfl⟩, rfl⟩
    exact ⟨x -ᵥ w', Set.vsub_mem_vsub hx hw', show Φ (x - w') = Φ x - Φ w' from map_sub Φ x w'⟩
  · rintro ⟨v', ⟨x, hx, w', hw', rfl⟩, rfl⟩
    exact ⟨Φ x, ⟨x, hx, rfl⟩, Φ w', ⟨w', hw', rfl⟩, show Φ x - Φ w' = Φ (x - w') from (map_sub Φ x w').symm⟩

lemma exists_coord_equiv_of_spanningLines {E : Lines 2} (hE : spanningLines E) (hEcard : E.card = 2) :
    ∃ (L₀ L₁ : Submodule ℝ (Space 2)) (f₀ f₁ : Space 2),
      L₀ ≠ L₁ ∧ E = {L₀, L₁} ∧ Module.finrank ℝ L₀ = 1 ∧ Module.finrank ℝ L₁ = 1 ∧
      f₀ ∈ L₀ ∧ f₀ ≠ 0 ∧ f₁ ∈ L₁ ∧ f₁ ≠ 0 ∧
      LinearIndependent ℝ ![f₀, f₁] ∧
      ∃ Φ : Space 2 ≃ₗ[ℝ] Space 2, ∀ x, Φ x = ![dot f₀ x, dot f₁ x] := by
  obtain ⟨L₀, L₁, hLne, hEeq⟩ := Finset.card_eq_two.mp hEcard
  have hL₀ : Module.finrank ℝ L₀ = 1 := hE.1 L₀ (hEeq ▸ Finset.mem_insert_self L₀ {L₁})
  have hL₁ : Module.finrank ℝ L₁ = 1 := hE.1 L₁ (hEeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self L₁))
  obtain ⟨⟨f₀, hf₀L⟩, hf₀ne⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := ℝ) (M := L₀)).mp (by omega)
  obtain ⟨⟨f₁, hf₁L⟩, hf₁ne⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := ℝ) (M := L₁)).mp (by omega)
  have hf₀_nz : f₀ ≠ 0 := fun h => hf₀ne (Subtype.ext h)
  have hf₁_nz : f₁ ≠ 0 := fun h => hf₁ne (Subtype.ext h)
  have hspan0 : Submodule.span ℝ {f₀} = L₀ := by
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hf₀L)) ?_
    rw [finrank_span_singleton hf₀_nz, hL₀]
  have hspan1 : Submodule.span ℝ {f₁} = L₁ := by
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hf₁L)) ?_
    rw [finrank_span_singleton hf₁_nz, hL₁]
  have hli : LinearIndependent ℝ ![f₀, f₁] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hsum : g 0 • f₀ + g 1 • f₁ = 0 := by simpa [Fin.sum_univ_two] using hg
    by_cases hg0 : g 0 = 0
    · have h1 : g 1 • f₁ = 0 := by simpa [hg0] using hsum
      have hg1 : g 1 = 0 := (smul_eq_zero.mp h1).resolve_right hf₁_nz
      fin_cases i <;> assumption
    · exfalso
      have hf0_in : f₀ ∈ L₁ := by
        have hscaled := congrArg (fun v : Space 2 => (g 0)⁻¹ • v) hsum
        simp only [smul_add, smul_smul, inv_mul_cancel₀ hg0, one_smul, smul_zero] at hscaled
        have heq : f₀ = (-((g 0)⁻¹ * g 1)) • f₁ := by
          rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hscaled
        rw [heq]
        exact L₁.smul_mem _ hf₁L
      have hle : L₀ ≤ L₁ := by
        rw [← hspan0, Submodule.span_le, Set.singleton_subset_iff]
        exact hf0_in
      exact hLne (Submodule.eq_of_le_of_finrank_eq hle (by rw [hL₀, hL₁]))
  let Φlin : Space 2 →ₗ[ℝ] Space 2 :=
    { toFun := fun x => ![dot f₀ x, dot f₁ x]
      map_add' := fun x y => by
        ext i; fin_cases i <;> simp [dot, Fin.sum_univ_two, mul_add] <;> ring
      map_smul' := fun c x => by
        ext i; fin_cases i <;> simp [dot, Fin.sum_univ_two] <;> ring }
  have hker : LinearMap.ker Φlin = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    have h0 : dot f₀ x = 0 := by simpa [Φlin] using congrFun hx 0
    have h1 : dot f₁ x = 0 := by simpa [Φlin] using congrFun hx 1
    have hdot : ∀ u : Space 2, dot u x = 0 := by
      have hmem : ∀ u ∈ ({u : Space 2 | ∃ L ∈ E, u ∈ L} : Set (Space 2)), dot u x = 0 := by
        rintro u ⟨L, hLE, huL⟩
        rw [hEeq] at hLE
        rcases Finset.mem_insert.mp hLE with rfl | hLE1
        · rw [← hspan0, Submodule.mem_span_singleton] at huL
          obtain ⟨c, rfl⟩ := huL
          simp only [dot, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul]
          simp only [dot, Fin.sum_univ_two] at h0
          linear_combination c * h0
        · rw [Finset.mem_singleton] at hLE1
          subst hLE1
          rw [← hspan1, Submodule.mem_span_singleton] at huL
          obtain ⟨c, rfl⟩ := huL
          simp only [dot, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul]
          simp only [dot, Fin.sum_univ_two] at h1
          linear_combination c * h1
      intro u
      have hu : u ∈ Submodule.span ℝ {u : Space 2 | ∃ L ∈ E, u ∈ L} := by rw [hE.2]; trivial
      induction hu using Submodule.span_induction with
      | mem _ h => exact hmem _ h
      | zero => simp [dot]
      | add a b _ _ ha hb =>
        have : dot (a + b) x = dot a x + dot b x := by simp [dot, Fin.sum_univ_two, add_mul]; ring
        linarith
      | smul c a _ ha =>
        have : dot (c • a) x = c * dot a x := by simp [dot, Fin.sum_univ_two]; ring
        rw [this, ha, mul_zero]
    have hxx := hdot x
    simp only [dot, Fin.sum_univ_two] at hxx
    have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    ext i; fin_cases i <;> assumption
  have hinj : Function.Injective Φlin := LinearMap.ker_eq_bot.mp hker
  exact ⟨L₀, L₁, f₀, f₁, hLne, hEeq, hL₀, hL₁, hf₀L, hf₀_nz, hf₁L, hf₁_nz, hli,
    LinearEquiv.ofBijective Φlin ⟨hinj, LinearMap.surjective_of_injective hinj⟩, fun _ => rfl⟩

lemma top_right_corner_mem (s' : Finset (Space 2)) (hs' : s'.Nonempty)
    (hface : ∀ u : Space 2, u ≠ 0 →
      (∃ a : ℝ, (∀ x ∈ convexHull ℝ (s' : Set (Space 2)), dot u x ≤ a) ∧
        {x ∈ convexHull ℝ (s' : Set (Space 2)) | dot u x = a}.Nonempty ∧
        Module.finrank ℝ (affineSpan ℝ {x ∈ convexHull ℝ (s' : Set (Space 2)) | dot u x = a}).direction = 1) →
      u 0 = 0 ∨ u 1 = 0) :
    (![s'.sup' hs' (fun p => p 0), s'.sup' hs' (fun p => p 1)] : Space 2) ∈
      convexHull ℝ (s' : Set (Space 2)) := by
  classical
  let b₀ := s'.sup' hs' (fun p => p 0)
  let b₁ := s'.sup' hs' (fun p => p 1)
  have hb₀_mem : (s'.filter (fun p => p 0 = b₀)).Nonempty := by
    obtain ⟨q, hq, hqb⟩ := Finset.exists_mem_eq_sup' hs' (fun p => p 0)
    exact ⟨q, Finset.mem_filter.mpr ⟨hq, hqb.symm⟩⟩
  obtain ⟨p, hp_mem, hp_max⟩ := Finset.exists_max_image _ (fun p => p 1) hb₀_mem
  obtain ⟨hp_s, hp0⟩ := Finset.mem_filter.mp hp_mem
  have hp1_le : p 1 ≤ b₁ := Finset.le_sup' (fun q => q 1) hp_s
  rcases eq_or_lt_of_le hp1_le with hp1 | hp1
  · have heq : p = ![b₀, b₁] := by
      ext i; fin_cases i <;> simp [hp0, hp1]
    rw [← heq]
    exact subset_convexHull ℝ _ hp_s
  · exfalso
    let S₁ := s'.filter (fun r => p 1 < r 1)
    have hS₁_ne : S₁.Nonempty := by
      obtain ⟨q, hq, hqb⟩ := Finset.exists_mem_eq_sup' hs' (fun p => p 1)
      exact ⟨q, Finset.mem_filter.mpr ⟨hq, by linarith [show q 1 = b₁ from hqb.symm]⟩⟩
    obtain ⟨r₀, hr₀_mem, hr₀_max⟩ :=
      Finset.exists_max_image S₁ (fun r => (r 0 - b₀) / (r 1 - p 1)) hS₁_ne
    obtain ⟨hr₀_s, hr₀_gt⟩ := Finset.mem_filter.mp hr₀_mem
    have hr₀_0 : r₀ 0 < b₀ := by
      have hle : r₀ 0 ≤ b₀ := Finset.le_sup' (fun q => q 0) hr₀_s
      rcases eq_or_lt_of_le hle with heq | hlt
      · have hle1 : r₀ 1 ≤ p 1 := hp_max r₀ (Finset.mem_filter.mpr ⟨hr₀_s, heq⟩)
        linarith
      · exact hlt
    let u : Space 2 := ![r₀ 1 - p 1, b₀ - r₀ 0]
    have hu0 : 0 < u 0 := by simp only [u, Matrix.cons_val_zero]; linarith
    have hu1 : 0 < u 1 := by simp only [u, Matrix.cons_val_one, Matrix.cons_val_zero]; linarith
    have hu_nz : u ≠ 0 := by
      intro h
      have h0 : u 0 = 0 := congrFun h 0
      linarith
    let a : ℝ := u 0 * b₀ + u 1 * p 1
    have hdot_le_s : ∀ r ∈ s', dot u r ≤ a := by
      intro r hr
      have hr_b₀ : r 0 ≤ b₀ := Finset.le_sup' (fun q => q 0) hr
      simp only [dot, Fin.sum_univ_two, u, Matrix.cons_val_zero, Matrix.cons_val_one, a]
      by_cases hr_1 : r 1 ≤ p 1
      · nlinarith
      · have hr_S₁ : r ∈ S₁ := Finset.mem_filter.mpr ⟨hr, not_le.mp hr_1⟩
        have hslope := hr₀_max r hr_S₁
        have hd1 : 0 < r 1 - p 1 := by linarith [not_le.mp hr_1]
        have hd2 : 0 < r₀ 1 - p 1 := by linarith
        rw [div_le_div_iff₀ hd1 hd2] at hslope
        linarith
    have hdot_le : ∀ x ∈ convexHull ℝ (s' : Set (Space 2)), dot u x ≤ a := by
      refine convexHull_min (fun r hr => hdot_le_s r hr) ?_
      change Convex ℝ {x : Space 2 | dot u x ≤ a}
      intro x hx y hy c d hc hd hab
      simp only [Set.mem_ofPred_eq] at hx hy ⊢
      have hlin : dot u (c • x + d • y) = c * dot u x + d * dot u y := by
        simp only [dot, Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [hlin]
      calc c * dot u x + d * dot u y ≤ c * a + d * a :=
            add_le_add (mul_le_mul_of_nonneg_left hx hc) (mul_le_mul_of_nonneg_left hy hd)
        _ = a := by linear_combination a * hab
    have hp_face : p ∈ {x ∈ convexHull ℝ (s' : Set (Space 2)) | dot u x = a} := by
      refine ⟨subset_convexHull ℝ _ hp_s, ?_⟩
      simp [dot, Fin.sum_univ_two, u, a, hp0]
    have hr₀_face : r₀ ∈ {x ∈ convexHull ℝ (s' : Set (Space 2)) | dot u x = a} := by
      refine ⟨subset_convexHull ℝ _ hr₀_s, ?_⟩
      simp [dot, Fin.sum_univ_two, u, a]; ring
    have hpr_ne : r₀ ≠ p := fun h => by rw [h] at hr₀_gt; exact lt_irrefl _ hr₀_gt
    have hfin1 : 1 ≤ Module.finrank ℝ (affineSpan ℝ {x ∈ convexHull ℝ (s' : Set (Space 2)) | dot u x = a}).direction := by
      rw [Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, Module.finrank_pos_iff_exists_ne_zero]
      refine ⟨⟨r₀ -ᵥ p, ?_⟩, ?_⟩
      · rw [direction_affineSpan, vectorSpan_def]
        exact Submodule.subset_span (Set.vsub_mem_vsub hr₀_face hp_face)
      · intro h0
        exact hpr_ne (vsub_eq_zero_iff_eq.mp (congrArg Subtype.val h0))
    let φ : Space 2 →ₗ[ℝ] ℝ :=
      { toFun := fun x => dot u x
        map_add' := fun x y => by simp [dot, Fin.sum_univ_two, mul_add]; ring
        map_smul' := fun c x => by simp [dot, Fin.sum_univ_two]; ring }
    have hdir_le : (affineSpan ℝ {x ∈ convexHull ℝ (s' : Set (Space 2)) | dot u x = a}).direction ≤
        LinearMap.ker φ := by
      rw [direction_affineSpan, vectorSpan_def, Submodule.span_le]
      rintro v ⟨x, hx, y, hy, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      show φ (x - y) = 0
      rw [map_sub, sub_eq_zero]
      exact hx.2.trans hy.2.symm
    have hker_fin : Module.finrank ℝ (LinearMap.ker φ) = 1 := by
      have hrange : Module.finrank ℝ (LinearMap.range φ) = 1 := by
        refine le_antisymm ?_ ?_
        · exact (Submodule.finrank_le _).trans (by simp)
        · rw [Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, Module.finrank_pos_iff_exists_ne_zero]
          refine ⟨⟨φ u, LinearMap.mem_range_self φ u⟩, fun h => ?_⟩
          have h0 : u 0 ^ 2 + u 1 ^ 2 = 0 := by
            have := congrArg Subtype.val h
            simpa [φ, dot, Fin.sum_univ_two, sq] using this
          nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
      have heq := LinearMap.finrank_range_add_finrank_ker φ
      have hdim : Module.finrank ℝ (Space 2) = 2 := by simp
      omega
    have hfin_le : Module.finrank ℝ (affineSpan ℝ {x ∈ convexHull ℝ (s' : Set (Space 2)) | dot u x = a}).direction ≤ 1 :=
      (Submodule.finrank_mono hdir_le).trans hker_fin.le
    have hfin_eq : Module.finrank ℝ (affineSpan ℝ {x ∈ convexHull ℝ (s' : Set (Space 2)) | dot u x = a}).direction = 1 :=
      le_antisymm hfin_le hfin1
    have h01 := hface u hu_nz ⟨a, hdot_le, ⟨p, hp_face⟩, hfin_eq⟩
    rcases h01 with h0 | h1 <;> linarith

lemma corner_mem_of_signs (s' : Finset (Space 2)) (hs' : s'.Nonempty)
    (hface : ∀ u : Space 2, u ≠ 0 →
      (∃ a : ℝ, (∀ x ∈ convexHull ℝ (s' : Set (Space 2)), dot u x ≤ a) ∧
        {x ∈ convexHull ℝ (s' : Set (Space 2)) | dot u x = a}.Nonempty ∧
        Module.finrank ℝ (affineSpan ℝ {x ∈ convexHull ℝ (s' : Set (Space 2)) | dot u x = a}).direction = 1) →
      u 0 = 0 ∨ u 1 = 0)
    (σ₀ σ₁ : ℝ) (hσ₀ : σ₀ = 1 ∨ σ₀ = -1) (hσ₁ : σ₁ = 1 ∨ σ₁ = -1) :
    (![if σ₀ = 1 then s'.sup' hs' (fun p => p 0) else s'.inf' hs' (fun p => p 0),
       if σ₁ = 1 then s'.sup' hs' (fun p => p 1) else s'.inf' hs' (fun p => p 1)] : Space 2) ∈
      convexHull ℝ (s' : Set (Space 2)) := by
  let R : Space 2 ≃ₗ[ℝ] Space 2 :=
    { toFun := fun x => ![σ₀ * x 0, σ₁ * x 1]
      invFun := fun x => ![σ₀ * x 0, σ₁ * x 1]
      left_inv := fun x => by
        ext i; fin_cases i
        · rcases hσ₀ with rfl | rfl <;> simp
        · rcases hσ₁ with rfl | rfl <;> simp
      right_inv := fun x => by
        ext i; fin_cases i
        · rcases hσ₀ with rfl | rfl <;> simp
        · rcases hσ₁ with rfl | rfl <;> simp
      map_add' := fun x y => by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun c x => by ext i; fin_cases i <;> simp <;> ring }
  let t' : Finset (Space 2) := s'.image R
  have ht' : t'.Nonempty := hs'.image R
  have ht_face : ∀ v : Space 2, v ≠ 0 →
      (∃ a : ℝ, (∀ y ∈ convexHull ℝ (t' : Set (Space 2)), dot v y ≤ a) ∧
        {y ∈ convexHull ℝ (t' : Set (Space 2)) | dot v y = a}.Nonempty ∧
        Module.finrank ℝ (affineSpan ℝ {y ∈ convexHull ℝ (t' : Set (Space 2)) | dot v y = a}).direction = 1) →
      v 0 = 0 ∨ v 1 = 0 := by
    intro v hv ⟨a, hle, hne, hdim⟩
    let u : Space 2 := ![σ₀ * v 0, σ₁ * v 1]
    have hu_nz : u ≠ 0 := by
      intro h
      apply hv
      ext i; fin_cases i
      · have h0 := congrFun h 0; rcases hσ₀ with rfl | rfl <;> simpa [u] using h0
      · have h1 := congrFun h 1; rcases hσ₁ with rfl | rfl <;> simpa [u] using h1
    have hdot_eq : ∀ x : Space 2, dot v (R x) = dot u x := by
      intro x; simp only [dot, Fin.sum_univ_two, R, u, LinearEquiv.coe_mk, LinearMap.coe_mk,
        AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    have hhull : convexHull ℝ (t' : Set (Space 2)) = R '' convexHull ℝ (s' : Set (Space 2)) := by
      simp only [t', Finset.coe_image]
      exact (LinearMap.image_convexHull R.toLinearMap _).symm
    have hset_eq : {y ∈ convexHull ℝ (t' : Set (Space 2)) | dot v y = a} =
        R '' {x ∈ convexHull ℝ (s' : Set (Space 2)) | dot u x = a} := by
      ext y
      rw [hhull]
      simp only [Set.mem_ofPred_eq, Set.mem_image]
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, hvy⟩
        exact ⟨x, ⟨hx, (hdot_eq x).symm.trans hvy⟩, rfl⟩
      · rintro ⟨x, ⟨hx, hux⟩, rfl⟩
        exact ⟨⟨x, hx, rfl⟩, (hdot_eq x).trans hux⟩
    have hdim_u : Module.finrank ℝ (affineSpan ℝ {x ∈ convexHull ℝ (s' : Set (Space 2)) | dot u x = a}).direction = 1 := by
      rw [hset_eq, direction_affineSpan] at hdim
      change Module.finrank ℝ (vectorSpan ℝ (R.toLinearMap '' {x ∈ convexHull ℝ (s' : Set (Space 2)) | dot u x = a})) = 1 at hdim
      rw [vectorSpan_image, LinearEquiv.finrank_map_eq R] at hdim
      rw [direction_affineSpan]
      exact hdim
    have hle_u : ∀ x ∈ convexHull ℝ (s' : Set (Space 2)), dot u x ≤ a := by
      intro x hx
      rw [← hdot_eq x]
      exact hle (R x) (hhull ▸ ⟨x, hx, rfl⟩)
    have hne_u : {x ∈ convexHull ℝ (s' : Set (Space 2)) | dot u x = a}.Nonempty := by
      obtain ⟨y, hy⟩ := hne
      rw [hset_eq] at hy
      obtain ⟨x, hx, _⟩ := hy
      exact ⟨x, hx⟩
    have hu01 := hface u hu_nz ⟨a, hle_u, hne_u, hdim_u⟩
    rcases hu01 with h0 | h1
    · left; rcases hσ₀ with rfl | rfl <;> simpa [u] using h0
    · right; rcases hσ₁ with rfl | rfl <;> simpa [u] using h1
  have htr := top_right_corner_mem t' ht' ht_face
  have hhull : convexHull ℝ (t' : Set (Space 2)) = R '' convexHull ℝ (s' : Set (Space 2)) := by
    simp only [t', Finset.coe_image]
    exact (LinearMap.image_convexHull R.toLinearMap _).symm
  rw [hhull] at htr
  obtain ⟨x, hx, hx_eq⟩ := htr
  have h0_eq : t'.sup' ht' (fun q => q 0) =
      σ₀ * (if σ₀ = 1 then s'.sup' hs' (fun p => p 0) else s'.inf' hs' (fun p => p 0)) := by
    rcases hσ₀ with rfl | rfl
    · simp only [↓reduceIte, one_mul]
      apply le_antisymm
      · refine Finset.sup'_le ht' _ fun q hq => ?_
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
        have hp_le : p 0 ≤ s'.sup' hs' (fun p => p 0) := Finset.le_sup' (fun p => p 0) hp
        simpa [R] using hp_le
      · obtain ⟨p, hp, hpeq⟩ := Finset.exists_mem_eq_sup' hs' (fun p => p 0)
        rw [hpeq]
        have hmem : R p ∈ t' := Finset.mem_image_of_mem _ hp
        calc p 0 = (R p) 0 := by simp [R]
          _ ≤ t'.sup' ht' (fun q => q 0) := Finset.le_sup' (fun q => q 0) hmem
    · simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte, neg_mul, one_mul]
      apply le_antisymm
      · refine Finset.sup'_le ht' _ fun q hq => ?_
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
        have hp_ge := Finset.inf'_le (fun p => p 0) hp
        have hR0 : (R p) 0 = -p 0 := by simp [R]
        rw [hR0]; linarith
      · obtain ⟨p, hp, hpeq⟩ := Finset.exists_mem_eq_inf' hs' (fun p => p 0)
        rw [hpeq]
        have hmem : R p ∈ t' := Finset.mem_image_of_mem _ hp
        calc -p 0 = (R p) 0 := by simp [R]
          _ ≤ t'.sup' ht' (fun q => q 0) := Finset.le_sup' (fun q => q 0) hmem
  have h1_eq : t'.sup' ht' (fun q => q 1) =
      σ₁ * (if σ₁ = 1 then s'.sup' hs' (fun p => p 1) else s'.inf' hs' (fun p => p 1)) := by
    rcases hσ₁ with rfl | rfl
    · simp only [↓reduceIte, one_mul]
      apply le_antisymm
      · refine Finset.sup'_le ht' _ fun q hq => ?_
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
        have hp_le : p 1 ≤ s'.sup' hs' (fun p => p 1) := Finset.le_sup' (fun p => p 1) hp
        simpa [R] using hp_le
      · obtain ⟨p, hp, hpeq⟩ := Finset.exists_mem_eq_sup' hs' (fun p => p 1)
        rw [hpeq]
        have hmem : R p ∈ t' := Finset.mem_image_of_mem _ hp
        calc p 1 = (R p) 1 := by simp [R]
          _ ≤ t'.sup' ht' (fun q => q 1) := Finset.le_sup' (fun q => q 1) hmem
    · simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte, neg_mul, one_mul]
      apply le_antisymm
      · refine Finset.sup'_le ht' _ fun q hq => ?_
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
        have hp_ge := Finset.inf'_le (fun p => p 1) hp
        have hR1 : (R p) 1 = -p 1 := by simp [R]
        rw [hR1]; linarith
      · obtain ⟨p, hp, hpeq⟩ := Finset.exists_mem_eq_inf' hs' (fun p => p 1)
        rw [hpeq]
        have hmem : R p ∈ t' := Finset.mem_image_of_mem _ hp
        calc -p 1 = (R p) 1 := by simp [R]
          _ ≤ t'.sup' ht' (fun q => q 1) := Finset.le_sup' (fun q => q 1) hmem
  have hx_goal : x = ![if σ₀ = 1 then s'.sup' hs' (fun p => p 0) else s'.inf' hs' (fun p => p 0),
      if σ₁ = 1 then s'.sup' hs' (fun p => p 1) else s'.inf' hs' (fun p => p 1)] := by
    ext i; fin_cases i
    · have h0 := congrFun hx_eq 0
      simp only [R, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero] at h0
      rw [h0_eq] at h0
      rcases hσ₀ with rfl | rfl
      · simp only [↓reduceIte, one_mul] at h0; simpa using h0
      · simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte, neg_mul, one_mul] at h0
        simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte, Matrix.cons_val_zero]
        exact neg_inj.mp h0
    · have h1 := congrFun hx_eq 1
      simp only [R, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_one,
        Matrix.cons_val_zero] at h1
      rw [h1_eq] at h1
      rcases hσ₁ with rfl | rfl
      · simp only [↓reduceIte, one_mul] at h1; simpa using h1
      · simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte, neg_mul, one_mul] at h1
        simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte, Matrix.cons_val_one,
          Matrix.cons_val_zero]
        exact neg_inj.mp h1
  exact hx_goal ▸ hx

lemma polytope_dim2_box (L₀ L₁ : Submodule ℝ (Space 2)) (f₀ f₁ : Space 2)
    (hL₀ : Module.finrank ℝ L₀ = 1) (hL₁ : Module.finrank ℝ L₁ = 1)
    (hf₀L : f₀ ∈ L₀) (hf₀nz : f₀ ≠ 0) (hf₁L : f₁ ∈ L₁) (hf₁nz : f₁ ≠ 0)
    (hli : LinearIndependent ℝ ![f₀, f₁]) (Φ : Space 2 ≃ₗ[ℝ] Space 2)
    (hΦ : ∀ x, Φ x = ![dot f₀ x, dot f₁ x])
    (P : Polytope 2) (hP : supportedBy {L₀, L₁} P) :
    P.val = ∅ ∨ ∃ a₀ b₀ a₁ b₁ : ℝ, a₀ ≤ b₀ ∧ a₁ ≤ b₁ ∧ Φ '' P.val = Box2 a₀ b₀ a₁ b₁ := by
  classical
  have hspan0 : Submodule.span ℝ {f₀} = L₀ := by
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hf₀L)) ?_
    rw [finrank_span_singleton hf₀nz, hL₀]
  have hspan1 : Submodule.span ℝ {f₁} = L₁ := by
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hf₁L)) ?_
    rw [finrank_span_singleton hf₁nz, hL₁]
  obtain ⟨s, hs⟩ := P.property
  by_cases hne : s.Nonempty
  · right
    let s' : Finset (Space 2) := s.image Φ
    have hs' : s'.Nonempty := hne.image Φ
    let a₀ := s'.inf' hs' (fun p => p 0)
    let b₀ := s'.sup' hs' (fun p => p 0)
    let a₁ := s'.inf' hs' (fun p => p 1)
    let b₁ := s'.sup' hs' (fun p => p 1)
    have ha₀b₀ : a₀ ≤ b₀ := by
      obtain ⟨x₀, hx₀⟩ := hs'
      exact (Finset.inf'_le (fun p => p 0) hx₀).trans (Finset.le_sup' (fun p => p 0) hx₀)
    have ha₁b₁ : a₁ ≤ b₁ := by
      obtain ⟨x₀, hx₀⟩ := hs'
      exact (Finset.inf'_le (fun p => p 1) hx₀).trans (Finset.le_sup' (fun p => p 1) hx₀)
    have hhull : Φ '' P.val = convexHull ℝ (s' : Set (Space 2)) := by
      rw [← hs]
      simp only [s', Finset.coe_image]
      exact LinearMap.image_convexHull Φ.toLinearMap _
    have hface : ∀ u : Space 2, u ≠ 0 →
        (∃ a : ℝ, (∀ y ∈ convexHull ℝ (s' : Set (Space 2)), dot u y ≤ a) ∧
          {y ∈ convexHull ℝ (s' : Set (Space 2)) | dot u y = a}.Nonempty ∧
          Module.finrank ℝ (affineSpan ℝ {y ∈ convexHull ℝ (s' : Set (Space 2)) | dot u y = a}).direction = 1) →
        u 0 = 0 ∨ u 1 = 0 := by
      intro u hu ⟨a, hle, hne_f, hdim⟩
      let u' : Space 2 := u 0 • f₀ + u 1 • f₁
      have hu'_nz : u' ≠ 0 := by
        intro h
        have hli' := Fintype.linearIndependent_iff.mp hli ![u 0, u 1] (by simpa [Fin.sum_univ_two, u'] using h)
        apply hu
        ext i; fin_cases i
        · exact hli' 0
        · exact hli' 1
      have hdot_eq : ∀ x : Space 2, dot u' x = dot u (Φ x) := by
        intro x
        simp only [dot, Fin.sum_univ_two, u', hΦ, Matrix.cons_val_zero, Matrix.cons_val_one,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      have hset_eq : {y ∈ convexHull ℝ (s' : Set (Space 2)) | dot u y = a} =
          Φ '' {x ∈ P.val | dot u' x = a} := by
        ext y
        simp only [Set.mem_ofPred_eq, Set.mem_image, ← hhull]
        constructor
        · rintro ⟨⟨x, hx, rfl⟩, huy⟩
          exact ⟨x, ⟨hx, (hdot_eq x).trans huy⟩, rfl⟩
        · rintro ⟨x, ⟨hx, hux⟩, rfl⟩
          exact ⟨⟨x, hx, rfl⟩, (hdot_eq x).symm.trans hux⟩
      have hdim' : Module.finrank ℝ (affineSpan ℝ {x ∈ P.val | dot u' x = a}).direction = 1 := by
        rw [hset_eq, direction_affineSpan] at hdim
        change Module.finrank ℝ (vectorSpan ℝ (Φ.toLinearMap '' {x ∈ P.val | dot u' x = a})) = 1 at hdim
        rw [vectorSpan_image, LinearEquiv.finrank_map_eq Φ] at hdim
        rw [direction_affineSpan]
        exact hdim
      have hfc : facetConormal P u' := by
        refine ⟨hu'_nz, a, fun x hx => ?_, ?_, by simpa using hdim'⟩
        · rw [hdot_eq x]
          exact hle (Φ x) (hhull ▸ ⟨x, hx, rfl⟩)
        · obtain ⟨y, hy⟩ := hne_f
          rw [hset_eq] at hy
          obtain ⟨x, hx, _⟩ := hy
          exact ⟨x, hx⟩
      obtain ⟨L, hLE, huL⟩ := hP u' hfc
      rcases Finset.mem_insert.mp hLE with rfl | hLE1
      · right
        rw [← hspan0, Submodule.mem_span_singleton] at huL
        obtain ⟨c, hc⟩ := huL
        have hli' := Fintype.linearIndependent_iff.mp hli ![u 0 - c, u 1] (by
          simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, sub_smul]
          have : u 0 • f₀ + u 1 • f₁ - c • f₀ = 0 := by
            change u' - c • f₀ = 0
            rw [hc, sub_self]
          linear_combination this)
        exact hli' 1
      · left
        rw [Finset.mem_singleton] at hLE1
        subst hLE1
        rw [← hspan1, Submodule.mem_span_singleton] at huL
        obtain ⟨c, hc⟩ := huL
        have hli' := Fintype.linearIndependent_iff.mp hli ![u 0, u 1 - c] (by
          simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, sub_smul]
          have : u 0 • f₀ + u 1 • f₁ - c • f₁ = 0 := by
            change u' - c • f₁ = 0
            rw [hc, sub_self]
          linear_combination this)
        exact hli' 0
    have c11 : ![b₀, b₁] ∈ convexHull ℝ (s' : Set (Space 2)) := by
      simpa [b₀, b₁] using corner_mem_of_signs s' hs' hface 1 1 (Or.inl rfl) (Or.inl rfl)
    have c01 : ![a₀, b₁] ∈ convexHull ℝ (s' : Set (Space 2)) := by
      have h := corner_mem_of_signs s' hs' hface (-1) 1 (Or.inr rfl) (Or.inl rfl)
      simpa [a₀, b₁, show (-1 : ℝ) ≠ 1 by norm_num] using h
    have c10 : ![b₀, a₁] ∈ convexHull ℝ (s' : Set (Space 2)) := by
      have h := corner_mem_of_signs s' hs' hface 1 (-1) (Or.inl rfl) (Or.inr rfl)
      simpa [b₀, a₁, show (-1 : ℝ) ≠ 1 by norm_num] using h
    have c00 : ![a₀, a₁] ∈ convexHull ℝ (s' : Set (Space 2)) := by
      have h := corner_mem_of_signs s' hs' hface (-1) (-1) (Or.inr rfl) (Or.inr rfl)
      simpa [a₀, a₁, show (-1 : ℝ) ≠ 1 by norm_num] using h
    refine ⟨a₀, b₀, a₁, b₁, ha₀b₀, ha₁b₁, ?_⟩
    rw [hhull]
    apply Set.Subset.antisymm
    · refine convexHull_min (fun x hx => ?_) ?_
      · intro j _; fin_cases j
        · exact ⟨Finset.inf'_le (fun p => p 0) hx, Finset.le_sup' (fun p => p 0) hx⟩
        · exact ⟨Finset.inf'_le (fun p => p 1) hx, Finset.le_sup' (fun p => p 1) hx⟩
      · refine convex_pi fun j _ => ?_
        fin_cases j
        · exact convex_Icc a₀ b₀
        · exact convex_Icc a₁ b₁
    · intro y hy
      have hy0 := hy 0 (Set.mem_univ _)
      have hy1 := hy 1 (Set.mem_univ _)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Set.mem_Icc] at hy0 hy1
      let t₀ : ℝ := if a₀ = b₀ then 0 else (y 0 - a₀) / (b₀ - a₀)
      let t₁ : ℝ := if a₁ = b₁ then 0 else (y 1 - a₁) / (b₁ - a₁)
      have ht₀0 : 0 ≤ t₀ := by
        dsimp [t₀]; split_ifs with h
        · exact le_rfl
        · exact div_nonneg (sub_nonneg.mpr hy0.1) (sub_pos.mpr (lt_of_le_of_ne ha₀b₀ h)).le
      have ht₀1 : t₀ ≤ 1 := by
        dsimp [t₀]; split_ifs with h
        · norm_num
        · exact (div_le_one (sub_pos.mpr (lt_of_le_of_ne ha₀b₀ h))).mpr (by linarith [hy0.2])
      have ht₁0 : 0 ≤ t₁ := by
        dsimp [t₁]; split_ifs with h
        · exact le_rfl
        · exact div_nonneg (sub_nonneg.mpr hy1.1) (sub_pos.mpr (lt_of_le_of_ne ha₁b₁ h)).le
      have ht₁1 : t₁ ≤ 1 := by
        dsimp [t₁]; split_ifs with h
        · norm_num
        · exact (div_le_one (sub_pos.mpr (lt_of_le_of_ne ha₁b₁ h))).mpr (by linarith [hy1.2])
      have hc0 : (1 - t₀) • (![a₀, a₁] : Space 2) + t₀ • (![b₀, a₁] : Space 2) ∈
          convexHull ℝ (s' : Set (Space 2)) :=
        (convex_convexHull ℝ _) c00 c10 (by linarith) ht₀0 (by linarith)
      have hc1 : (1 - t₀) • (![a₀, b₁] : Space 2) + t₀ • (![b₀, b₁] : Space 2) ∈
          convexHull ℝ (s' : Set (Space 2)) :=
        (convex_convexHull ℝ _) c01 c11 (by linarith) ht₀0 (by linarith)
      have hcomb : (1 - t₁) • ((1 - t₀) • (![a₀, a₁] : Space 2) + t₀ • (![b₀, a₁] : Space 2)) +
          t₁ • ((1 - t₀) • (![a₀, b₁] : Space 2) + t₀ • (![b₀, b₁] : Space 2)) = y := by
        ext j; fin_cases j
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
          dsimp [t₀]; split_ifs with h
          · have hy_eq : y 0 = a₀ := by linarith [hy0.1, hy0.2]
            rw [hy_eq, h]; ring
          · have hne0 : b₀ - a₀ ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
            field_simp; ring
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one]
          dsimp [t₁]; split_ifs with h
          · have hy_eq : y 1 = a₁ := by linarith [hy1.1, hy1.2]
            rw [hy_eq, h]; ring
          · have hne1 : b₁ - a₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
            field_simp; ring
      rw [← hcomb]
      exact (convex_convexHull ℝ _) hc0 hc1 (by linarith) ht₁0 (by linarith)
  · left
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [← hs, hne]
    simp

lemma coneRepresentative_dim2_pos (L₀ L₁ : Submodule ℝ (Space 2)) (f₀ f₁ : Space 2)
    (hL₀ : Module.finrank ℝ L₀ = 1) (hL₁ : Module.finrank ℝ L₁ = 1)
    (hf₀L : f₀ ∈ L₀) (hf₀nz : f₀ ≠ 0) (hf₁L : f₁ ∈ L₁) (hf₁nz : f₁ ≠ 0)
    (hli : LinearIndependent ℝ ![f₀, f₁]) (Φ : Space 2 ≃ₗ[ℝ] Space 2)
    (hΦ : ∀ x, Φ x = ![dot f₀ x, dot f₁ x])
    (P : Polytope 2) (hP : coneRepresentative {L₀, L₁} P) :
    ∃ a₀ b₀ a₁ b₁ : ℝ, a₀ < b₀ ∧ a₁ < b₁ ∧ Φ '' P.val = Box2 a₀ b₀ a₁ b₁ := by
  have hbox := polytope_dim2_box L₀ L₁ f₀ f₁ hL₀ hL₁ hf₀L hf₀nz hf₁L hf₁nz hli Φ hΦ P hP.1
  have hspan0 : Submodule.span ℝ {f₀} = L₀ := by
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hf₀L)) ?_
    rw [finrank_span_singleton hf₀nz, hL₀]
  have hspan1 : Submodule.span ℝ {f₁} = L₁ := by
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hf₁L)) ?_
    rw [finrank_span_singleton hf₁nz, hL₁]
  obtain ⟨u₀, hu₀L, hu₀nz, a, _, hne₀, hdim₀⟩ := hP.2.2 L₀ (Finset.mem_insert_self L₀ {L₁})
  obtain ⟨u₁, hu₁L, hu₁nz, a', _, hne₁, hdim₁⟩ := hP.2.2 L₁ (Finset.mem_insert_of_mem (Finset.mem_singleton_self L₁))
  rcases hbox with hempty | ⟨a₀, b₀, a₁, b₁, ha₀b₀, ha₁b₁, hP_eq⟩
  · exfalso
    obtain ⟨x, hx, _⟩ := hne₀
    rw [hempty] at hx
    exact hx
  · have two_pts : ∀ (u : Space 2) (c : ℝ),
        Module.finrank ℝ (affineSpan ℝ {x ∈ P.val | dot u x = c}).direction = 1 →
        {x ∈ P.val | dot u x = c}.Nonempty →
        ∃ x y : Space 2, x ∈ P.val ∧ y ∈ P.val ∧ dot u x = c ∧ dot u y = c ∧ x ≠ y := by
      intro u c hdim hne
      by_contra hno
      push Not at hno
      obtain ⟨x₀, hx₀P, hx₀c⟩ := hne
      have hsub : {x ∈ P.val | dot u x = c} = {x₀} := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
        exact ⟨fun ⟨hxP, hxc⟩ => hno x x₀ hxP hx₀P hxc hx₀c, fun h => h ▸ ⟨hx₀P, hx₀c⟩⟩
      rw [hsub, direction_affineSpan, vectorSpan_singleton, finrank_bot] at hdim
      omega
    refine ⟨a₀, b₀, a₁, b₁, ?_, ?_, hP_eq⟩
    · obtain ⟨x, y, hxP, hyP, hx_dot, hy_dot, hxy⟩ := two_pts u₁ a' (by simpa using hdim₁) hne₁
      rw [← hspan1, Submodule.mem_span_singleton] at hu₁L
      obtain ⟨c, hc⟩ := hu₁L
      have hcnz : c ≠ 0 := fun h => hu₁nz (by rw [← hc, h, zero_smul])
      have hdot1 : dot f₁ x = dot f₁ y := by
        have h1 : dot (c • f₁) x = c * dot f₁ x := by simp [dot, Fin.sum_univ_two]; ring
        have h2 : dot (c • f₁) y = c * dot f₁ y := by simp [dot, Fin.sum_univ_two]; ring
        rw [hc] at h1 h2
        exact mul_left_cancel₀ hcnz (h1.symm.trans (hx_dot.trans hy_dot.symm |>.trans h2))
      have hΦne : (Φ x) 0 ≠ (Φ y) 0 := by
        intro h0
        apply hxy
        apply Φ.injective
        ext j; fin_cases j
        · exact h0
        · simpa [hΦ] using hdot1
      have hxB : Φ x ∈ Box2 a₀ b₀ a₁ b₁ := hP_eq ▸ ⟨x, hxP, rfl⟩
      have hyB : Φ y ∈ Box2 a₀ b₀ a₁ b₁ := hP_eq ▸ ⟨y, hyP, rfl⟩
      have hx0 := hxB 0 (Set.mem_univ _); have hy0 := hyB 0 (Set.mem_univ _)
      simp only [Matrix.cons_val_zero, Set.mem_Icc] at hx0 hy0
      rcases lt_or_gt_of_ne hΦne with h | h <;> linarith
    · obtain ⟨x, y, hxP, hyP, hx_dot, hy_dot, hxy⟩ := two_pts u₀ a (by simpa using hdim₀) hne₀
      rw [← hspan0, Submodule.mem_span_singleton] at hu₀L
      obtain ⟨c, hc⟩ := hu₀L
      have hcnz : c ≠ 0 := fun h => hu₀nz (by rw [← hc, h, zero_smul])
      have hdot0 : dot f₀ x = dot f₀ y := by
        have h1 : dot (c • f₀) x = c * dot f₀ x := by simp [dot, Fin.sum_univ_two]; ring
        have h2 : dot (c • f₀) y = c * dot f₀ y := by simp [dot, Fin.sum_univ_two]; ring
        rw [hc] at h1 h2
        exact mul_left_cancel₀ hcnz (h1.symm.trans (hx_dot.trans hy_dot.symm |>.trans h2))
      have hΦne : (Φ x) 1 ≠ (Φ y) 1 := by
        intro h1
        apply hxy
        apply Φ.injective
        ext j; fin_cases j
        · simpa [hΦ] using hdot0
        · exact h1
      have hxB : Φ x ∈ Box2 a₀ b₀ a₁ b₁ := hP_eq ▸ ⟨x, hxP, rfl⟩
      have hyB : Φ y ∈ Box2 a₀ b₀ a₁ b₁ := hP_eq ▸ ⟨y, hyP, rfl⟩
      have hx1 := hxB 1 (Set.mem_univ _); have hy1 := hyB 1 (Set.mem_univ _)
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Set.mem_Icc] at hx1 hy1
      rcases lt_or_gt_of_ne hΦne with h | h <;> linarith

/-! ### Part 4: Assembling n = 1 and n = 2 cases -/

def HasBox2 (Φ : Space 2 ≃ₗ[ℝ] Space 2) (A : Set (Space 2)) (u v : ℝ) : Prop :=
  (A = ∅ ∧ u = 0 ∧ v = 0) ∨
    (∃ a₀ b₀ a₁ b₁ : ℝ, a₀ ≤ b₀ ∧ a₁ ≤ b₁ ∧ b₀ - a₀ = u ∧ b₁ - a₁ = v ∧ Φ '' A = Box2 a₀ b₀ a₁ b₁)

lemma HasBox2.nonneg {Φ : Space 2 ≃ₗ[ℝ] Space 2} {A : Set (Space 2)} {u v : ℝ}
    (h : HasBox2 Φ A u v) : 0 ≤ u ∧ 0 ≤ v := by
  rcases h with ⟨_, rfl, rfl⟩ | ⟨a₀, b₀, a₁, b₁, h0, h1, rfl, rfl, _⟩
  · exact ⟨le_rfl, le_rfl⟩
  · exact ⟨sub_nonneg.mpr h0, sub_nonneg.mpr h1⟩

lemma HasBox2.neg {Φ : Space 2 ≃ₗ[ℝ] Space 2} {A : Set (Space 2)} {u v : ℝ}
    (h : HasBox2 Φ A u v) : HasBox2 Φ ((fun x => -x) '' A) u v := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨a₀, b₀, a₁, b₁, h0, h1, rfl, rfl, hbox⟩
  · left; simp
  · right
    refine ⟨-b₀, -a₀, -b₁, -a₁, by linarith, by linarith, by ring, by ring, ?_⟩
    have him : Φ '' ((fun x => -x) '' A) = (fun y => -y) '' (Φ '' A) := by
      ext y; simp only [Set.mem_image]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨Φ x, ⟨x, hx, rfl⟩, (map_neg Φ x).symm⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨-x, ⟨x, hx, rfl⟩, map_neg Φ x⟩
    rw [him, hbox, neg_Box2]

open Classical in
lemma scalarProduct_dim2_one (A : Set (Space 2)) :
    scalarProduct [(0, A)] = if A.Nonempty then 1 else 0 := by
  by_cases hA : A.Nonempty
  · rw [if_pos hA]
    have hsp := scalarProduct_one_poly (n := 2) (d₀ := 0) (by decide) A (Polynomial.C 1) (by simp) fun s _ _ => by
      dsimp only [relativeTranslationVolume]
      have hset : {z : Fin ([] : List (Set (Space 2))).length → Space 2 |
          ∃ x ∈ (fun x : Space 2 => (s : ℝ) • x) '' A,
            ∀ i, x - z i ∈ ([] : List (Set (Space 2))).get i} = Set.univ := by
        ext z; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        obtain ⟨x, hx⟩ := hA
        exact ⟨(s : ℝ) • x, ⟨x, hx, rfl⟩, fun i => Fin.elim0 i⟩
      rw [hset, volume_pi, Measure.pi_univ]
      simp
    simpa using hsp
  · rw [if_neg hA]
    rw [Set.not_nonempty_iff_eq_empty] at hA
    subst hA
    have hsp := scalarProduct_one_poly (n := 2) (d₀ := 0) (by decide) ∅ 0 (by simp) fun s _ _ => by
      simp [relativeTranslationVolume]
    simpa using hsp

open Classical in
lemma scalarProduct_dim1_one (A : Set (Space 1)) :
    scalarProduct [(0, A)] = if A.Nonempty then 1 else 0 := by
  by_cases hA : A.Nonempty
  · rw [if_pos hA]
    have hsp := scalarProduct_one_poly (n := 1) (d₀ := 0) (by decide) A (Polynomial.C 1) (by simp) fun s _ _ => by
      dsimp only [relativeTranslationVolume]
      have hset : {z : Fin ([] : List (Set (Space 1))).length → Space 1 |
          ∃ x ∈ (fun x : Space 1 => (s : ℝ) • x) '' A,
            ∀ i, x - z i ∈ ([] : List (Set (Space 1))).get i} = Set.univ := by
        ext z; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        obtain ⟨x, hx⟩ := hA
        exact ⟨(s : ℝ) • x, ⟨x, hx, rfl⟩, fun i => Fin.elim0 i⟩
      rw [hset, volume_pi, Measure.pi_univ]
      simp
    simpa using hsp
  · rw [if_neg hA]
    rw [Set.not_nonempty_iff_eq_empty] at hA
    subst hA
    have hsp := scalarProduct_one_poly (n := 1) (d₀ := 0) (by decide) ∅ 0 (by simp) fun s _ _ => by
      simp [relativeTranslationVolume]
    simpa using hsp

lemma scalarProduct_dim2_two (Φ : Space 2 ≃ₗ[ℝ] Space 2) (c₂ : ℝ)
    (hc₂ : ∀ B₀ B₁ : Set (Space 2),
      relativeTranslationVolume [B₀, B₁] = c₂ * relativeTranslationVolume [Φ '' B₀, Φ '' B₁])
    {A₀ A₁ : Set (Space 2)} {u₀ v₀ u₁ v₁ : ℝ}
    (h₀ : HasBox2 Φ A₀ u₀ v₀) (h₁ : HasBox2 Φ A₁ u₁ v₁) :
    scalarProduct [(1, A₀), (1, A₁)] = c₂ * (u₀ * v₁ + v₀ * u₁) := by
  rcases h₀ with ⟨rfl, rfl, rfl⟩ | ⟨a₀, b₀, c₀, d₀, ha₀, hc₀, rfl, rfl, hbox₀⟩
  · simp only [zero_mul, mul_zero, add_zero]
    simpa using scalarProduct_two_sum (n := 2) (d₀ := 1) (d₁ := 1) (by decide) (by decide) ∅ A₁
      (Finset.univ : Finset (Fin 1)) (fun _ => 0) (fun _ => 0) (fun _ _ => by simp)
      (fun _ _ => by simp) fun s₀ s₁ _ _ _ _ => by simp [relativeTranslationVolume]
  rcases h₁ with ⟨rfl, rfl, rfl⟩ | ⟨a₁, b₁, c₁, d₁, ha₁, hc₁, rfl, rfl, hbox₁⟩
  · simp only [mul_zero, add_zero]
    simpa using scalarProduct_two_sum (n := 2) (d₀ := 1) (d₁ := 1) (by decide) (by decide) A₀ ∅
      (Finset.univ : Finset (Fin 1)) (fun _ => 0) (fun _ => 0) (fun _ _ => by simp)
      (fun _ _ => by simp) fun s₀ s₁ _ _ _ _ => by simp [relativeTranslationVolume_empty_two]
  let P' : Fin 4 → Polynomial ℝ
    | 0 => Polynomial.C (c₂ * (b₀ - a₀)) * Polynomial.X ^ 2
    | 1 => Polynomial.C (c₂ * (b₀ - a₀)) * Polynomial.X
    | 2 => Polynomial.C (c₂ * (d₀ - c₀)) * Polynomial.X
    | 3 => Polynomial.C (c₂ * (b₁ - a₁))
  let Q' : Fin 4 → Polynomial ℝ
    | 0 => Polynomial.C (d₀ - c₀)
    | 1 => Polynomial.C (d₁ - c₁) * Polynomial.X
    | 2 => Polynomial.C (b₁ - a₁) * Polynomial.X
    | 3 => Polynomial.C (d₁ - c₁) * Polynomial.X ^ 2
  have hP' : ∀ i ∈ (Finset.univ : Finset (Fin 4)), (P' i).natDegree ≤ 2 := by
    intro i _
    fin_cases i
    · exact Polynomial.natDegree_C_mul_le _ _ |>.trans (by simp)
    · exact Polynomial.natDegree_C_mul_le _ _ |>.trans (by simp)
    · exact Polynomial.natDegree_C_mul_le _ _ |>.trans (by simp)
    · dsimp only [P']; exact (Polynomial.natDegree_C (a := c₂ * (b₁ - a₁))).le.trans (by omega)
  have hQ' : ∀ i ∈ (Finset.univ : Finset (Fin 4)), (Q' i).natDegree ≤ 2 := by
    intro i _
    fin_cases i
    · dsimp only [Q']; exact (Polynomial.natDegree_C (a := d₀ - c₀)).le.trans (by omega)
    · exact Polynomial.natDegree_C_mul_le _ _ |>.trans (by simp)
    · exact Polynomial.natDegree_C_mul_le _ _ |>.trans (by simp)
    · exact Polynomial.natDegree_C_mul_le _ _ |>.trans (by simp)
  have hsp := scalarProduct_two_sum (n := 2) (d₀ := 1) (d₁ := 1) (by decide) (by decide) A₀ A₁
    (Finset.univ : Finset (Fin 4)) P' Q' hP' hQ' fun s₀ s₁ hs₀ _ hs₁ _ => ?_
  · rw [hsp, Fin.sum_univ_four]
    dsimp only [P', Q']
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
    ring
  · rw [hc₂]
    have him (s : ℕ) (A : Set (Space 2)) :
        Φ '' ((fun x : Space 2 => (s : ℝ) • x) '' A) = (fun y : Space 2 => (s : ℝ) • y) '' (Φ '' A) := by
      ext y; simp only [Set.mem_image]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨Φ x, ⟨x, hx, rfl⟩, (map_smul Φ (s : ℝ) x).symm⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨(s : ℝ) • x, ⟨x, hx, rfl⟩, map_smul Φ (s : ℝ) x⟩
    rw [him s₀ A₀, him s₁ A₁, hbox₀, hbox₁, smul_Box2 hs₀, smul_Box2 hs₁]
    have hs₀0 : (0 : ℝ) ≤ s₀ := Nat.cast_nonneg _
    have hs₁0 : (0 : ℝ) ≤ s₁ := Nat.cast_nonneg _
    rw [vol_Box2_two (mul_le_mul_of_nonneg_left ha₀ hs₀0) (mul_le_mul_of_nonneg_left hc₀ hs₀0)
      (mul_le_mul_of_nonneg_left ha₁ hs₁0) (mul_le_mul_of_nonneg_left hc₁ hs₁0)]
    rw [Fin.sum_univ_four]
    dsimp only [P', Q']
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow]
    ring

lemma scalarProduct_dim2_three (Φ : Space 2 ≃ₗ[ℝ] Space 2) (c₃ : ℝ)
    (hc₃ : ∀ B₀ B₁ B₂ : Set (Space 2),
      relativeTranslationVolume [B₀, B₁, B₂] = c₃ * relativeTranslationVolume [Φ '' B₀, Φ '' B₁, Φ '' B₂])
    {A₀ A₁ A₂ : Set (Space 2)} {u₀ v₀ u₁ v₁ u₂ v₂ : ℝ}
    (h₀ : HasBox2 Φ A₀ u₀ v₀) (h₁ : HasBox2 Φ A₁ u₁ v₁) (h₂ : HasBox2 Φ A₂ u₂ v₂) :
    scalarProduct [(1, A₀), (1, A₁), (2, A₂)] = c₃ * (u₀ * v₁ + v₀ * u₁) * (u₂ * v₂) := by
  rcases h₀ with ⟨rfl, rfl, rfl⟩ | ⟨a₀, b₀, c₀, d₀, ha₀, hc₀, rfl, rfl, hbox₀⟩
  · simp only [zero_mul, mul_zero, add_zero]
    simpa using scalarProduct_three_sum (n := 2) (d₀ := 1) (d₁ := 1) (d₂ := 2) (by decide) (by decide) (by decide)
      ∅ A₁ A₂ (Finset.univ : Finset (Fin 1)) (fun _ => 0) (fun _ => 0) (fun _ => 0)
      (fun _ _ => by simp) (fun _ _ => by simp) (fun _ _ => by simp) fun s₀ s₁ s₂ _ _ _ _ _ _ => by
      simp [relativeTranslationVolume]
  rcases h₁ with ⟨rfl, rfl, rfl⟩ | ⟨a₁, b₁, c₁, d₁, ha₁, hc₁, rfl, rfl, hbox₁⟩
  · simp only [mul_zero, zero_mul, add_zero]
    simpa using scalarProduct_three_sum (n := 2) (d₀ := 1) (d₁ := 1) (d₂ := 2) (by decide) (by decide) (by decide)
      A₀ ∅ A₂ (Finset.univ : Finset (Fin 1)) (fun _ => 0) (fun _ => 0) (fun _ => 0)
      (fun _ _ => by simp) (fun _ _ => by simp) (fun _ _ => by simp) fun s₀ s₁ s₂ _ _ _ _ _ _ => by
      simp [relativeTranslationVolume_empty_three_mid]
  rcases h₂ with ⟨rfl, rfl, rfl⟩ | ⟨a₂, b₂, c₂, d₂, ha₂, hc₂, rfl, rfl, hbox₂⟩
  · simp only [mul_zero]
    simpa using scalarProduct_three_sum (n := 2) (d₀ := 1) (d₁ := 1) (d₂ := 2) (by decide) (by decide) (by decide)
      A₀ A₁ ∅ (Finset.univ : Finset (Fin 1)) (fun _ => 0) (fun _ => 0) (fun _ => 0)
      (fun _ _ => by simp) (fun _ _ => by simp) (fun _ _ => by simp) fun s₀ s₁ s₂ _ _ _ _ _ _ => by
      simp [relativeTranslationVolume_empty_three_last]
  let fU₀ : Fin 3 → Polynomial ℝ
    | 0 => Polynomial.C (b₀ - a₀) * Polynomial.X
    | 1 => Polynomial.C (b₀ - a₀) * Polynomial.X
    | 2 => 1
  let fU₁ : Fin 3 → Polynomial ℝ
    | 0 => Polynomial.C (b₁ - a₁) * Polynomial.X
    | 1 => 1
    | 2 => Polynomial.C (b₁ - a₁) * Polynomial.X
  let fU₂ : Fin 3 → Polynomial ℝ
    | 0 => 1
    | 1 => Polynomial.C (b₂ - a₂) * Polynomial.X
    | 2 => Polynomial.C (b₂ - a₂) * Polynomial.X
  let fV₀ : Fin 3 → Polynomial ℝ
    | 0 => Polynomial.C (d₀ - c₀) * Polynomial.X
    | 1 => Polynomial.C (d₀ - c₀) * Polynomial.X
    | 2 => 1
  let fV₁ : Fin 3 → Polynomial ℝ
    | 0 => Polynomial.C (d₁ - c₁) * Polynomial.X
    | 1 => 1
    | 2 => Polynomial.C (d₁ - c₁) * Polynomial.X
  let fV₂ : Fin 3 → Polynomial ℝ
    | 0 => 1
    | 1 => Polynomial.C (d₂ - c₂) * Polynomial.X
    | 2 => Polynomial.C (d₂ - c₂) * Polynomial.X
  let P : Fin 3 × Fin 3 → Polynomial ℝ := fun p => Polynomial.C c₃ * (fU₀ p.1 * fV₀ p.2)
  let Q : Fin 3 × Fin 3 → Polynomial ℝ := fun p => fU₁ p.1 * fV₁ p.2
  let R : Fin 3 × Fin 3 → Polynomial ℝ := fun p => fU₂ p.1 * fV₂ p.2
  have hdeg1 : ∀ (f : Fin 3 → Polynomial ℝ), (∀ i, (f i).natDegree ≤ 1) →
      ∀ (g : Fin 3 → Polynomial ℝ), (∀ i, (g i).natDegree ≤ 1) →
      ∀ i j, (f i * g j).natDegree ≤ 2 := by
    intro f hf g hg i j
    have h1 := hf i; have h2 := hg j
    exact Polynomial.natDegree_mul_le.trans (by omega)
  have hfU₀ : ∀ i, (fU₀ i).natDegree ≤ 1 := fun i => by
    fin_cases i
    · exact Polynomial.natDegree_C_mul_le _ _ |>.trans (by simp)
    · exact Polynomial.natDegree_C_mul_le _ _ |>.trans (by simp)
    · simp [fU₀]
  have hfU₁ : ∀ i, (fU₁ i).natDegree ≤ 1 := fun i => by
    fin_cases i
    · exact Polynomial.natDegree_C_mul_le _ _ |>.trans (by simp)
    · simp [fU₁]
    · exact Polynomial.natDegree_C_mul_le _ _ |>.trans (by simp)
  have hfU₂ : ∀ i, (fU₂ i).natDegree ≤ 1 := fun i => by
    fin_cases i
    · simp [fU₂]
    · exact Polynomial.natDegree_C_mul_le _ _ |>.trans (by simp)
    · exact Polynomial.natDegree_C_mul_le _ _ |>.trans (by simp)
  have hfV₀ : ∀ i, (fV₀ i).natDegree ≤ 1 := fun i => by
    fin_cases i
    · exact Polynomial.natDegree_C_mul_le _ _ |>.trans (by simp)
    · exact Polynomial.natDegree_C_mul_le _ _ |>.trans (by simp)
    · simp [fV₀]
  have hfV₁ : ∀ i, (fV₁ i).natDegree ≤ 1 := fun i => by
    fin_cases i
    · exact Polynomial.natDegree_C_mul_le _ _ |>.trans (by simp)
    · simp [fV₁]
    · exact Polynomial.natDegree_C_mul_le _ _ |>.trans (by simp)
  have hfV₂ : ∀ i, (fV₂ i).natDegree ≤ 1 := fun i => by
    fin_cases i
    · simp [fV₂]
    · exact Polynomial.natDegree_C_mul_le _ _ |>.trans (by simp)
    · exact Polynomial.natDegree_C_mul_le _ _ |>.trans (by simp)
  have hP : ∀ p ∈ (Finset.univ : Finset (Fin 3 × Fin 3)), (P p).natDegree ≤ 2 := fun p _ =>
    Polynomial.natDegree_C_mul_le _ _ |>.trans (hdeg1 fU₀ hfU₀ fV₀ hfV₀ p.1 p.2)
  have hQ : ∀ p ∈ (Finset.univ : Finset (Fin 3 × Fin 3)), (Q p).natDegree ≤ 2 := fun p _ =>
    hdeg1 fU₁ hfU₁ fV₁ hfV₁ p.1 p.2
  have hR : ∀ p ∈ (Finset.univ : Finset (Fin 3 × Fin 3)), (R p).natDegree ≤ 2 := fun p _ =>
    hdeg1 fU₂ hfU₂ fV₂ hfV₂ p.1 p.2
  have hCX (x y : ℝ) : (Polynomial.C x * Polynomial.X * (Polynomial.C y * Polynomial.X)) =
      Polynomial.C (x * y) * Polynomial.X ^ 2 := by
    rw [Polynomial.C_mul]; ring
  have hsp := scalarProduct_three_sum (n := 2) (d₀ := 1) (d₁ := 1) (d₂ := 2) (by decide) (by decide) (by decide)
    A₀ A₁ A₂ (Finset.univ : Finset (Fin 3 × Fin 3)) P Q R hP hQ hR fun s₀ s₁ s₂ hs₀ _ hs₁ _ hs₂ _ => ?_
  · rw [hsp, Fintype.sum_prod_type]
    dsimp only [P, Q, R]
    rw [Fin.sum_univ_three]
    simp only [Fin.sum_univ_three]
    dsimp only [fU₀, fU₁, fU₂, fV₀, fV₁, fV₂]
    simp only [mul_one, one_mul, hCX, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_one]
    norm_num
    ring
  · rw [hc₃]
    have him (s : ℕ) (A : Set (Space 2)) :
        Φ '' ((fun x : Space 2 => (s : ℝ) • x) '' A) = (fun y : Space 2 => (s : ℝ) • y) '' (Φ '' A) := by
      ext y; simp only [Set.mem_image]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨Φ x, ⟨x, hx, rfl⟩, (map_smul Φ (s : ℝ) x).symm⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨(s : ℝ) • x, ⟨x, hx, rfl⟩, map_smul Φ (s : ℝ) x⟩
    rw [him s₀ A₀, him s₁ A₁, him s₂ A₂, hbox₀, hbox₁, hbox₂, smul_Box2 hs₀, smul_Box2 hs₁, smul_Box2 hs₂]
    have hs₀0 : (0 : ℝ) ≤ s₀ := Nat.cast_nonneg _
    have hs₁0 : (0 : ℝ) ≤ s₁ := Nat.cast_nonneg _
    have hs₂0 : (0 : ℝ) ≤ s₂ := Nat.cast_nonneg _
    rw [vol_Box2_three (mul_le_mul_of_nonneg_left ha₀ hs₀0) (mul_le_mul_of_nonneg_left hc₀ hs₀0)
      (mul_le_mul_of_nonneg_left ha₁ hs₁0) (mul_le_mul_of_nonneg_left hc₁ hs₁0)
      (mul_le_mul_of_nonneg_left ha₂ hs₂0) (mul_le_mul_of_nonneg_left hc₂ hs₂0)]
    rw [Fintype.sum_prod_type]
    dsimp only [P, Q, R]
    rw [Fin.sum_univ_three]
    simp only [Fin.sum_univ_three]
    dsimp only [fU₀, fU₁, fU₂, fV₀, fV₁, fV₂]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
    ring

lemma scalarProduct_dim2_arbitrary_Q (Φ : Space 2 ≃ₗ[ℝ] Space 2) (c₂ : ℝ)
    (hc₂ : ∀ B₀ B₁ : Set (Space 2),
      relativeTranslationVolume [B₀, B₁] = c₂ * relativeTranslationVolume [Φ '' B₀, Φ '' B₁])
    (Q : Polytope 2) :
    ∃ w₀ w₁ : ℝ, ∀ {A₀ : Set (Space 2)} {u₀ v₀ : ℝ}, HasBox2 Φ A₀ u₀ v₀ →
      scalarProduct [(1, A₀), (1, Q.val)] = c₂ * (u₀ * w₁ + v₀ * w₀) := by
  obtain ⟨sq, hsq⟩ := Q.property
  by_cases hqne : sq.Nonempty
  · let toPair : Space 2 → ℝ × ℝ := fun x => (x 0, x 1)
    let K : Set (ℝ × ℝ) := toPair '' (Φ '' ((fun x => -x) '' Q.val))
    have hKc : IsCompact K := by
      have hQc : IsCompact Q.val := by
        rw [← hsq]
        exact Set.Finite.isCompact_convexHull (𝕜 := ℝ) sq.finite_toSet
      have h1 : IsCompact ((fun x => -x) '' Q.val) := hQc.image continuous_neg
      have h2 : IsCompact (Φ '' ((fun x => -x) '' Q.val)) :=
        h1.image Φ.toLinearMap.continuous_of_finiteDimensional
      exact h2.image (by fun_prop : Continuous toPair)
    have hKx : Convex ℝ K := by
      have hQx : Convex ℝ Q.val := hsq ▸ convex_convexHull ℝ _
      have h1 : Convex ℝ ((fun x => -x) '' Q.val) := by
        simpa [LinearMap.id_apply] using hQx.linear_image (-LinearMap.id (R := ℝ) (M := Space 2))
      have h2 : Convex ℝ (Φ '' ((fun x => -x) '' Q.val)) := h1.linear_image Φ.toLinearMap
      let L2 : Space 2 →ₗ[ℝ] (ℝ × ℝ) :=
        { toFun := toPair
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      exact h2.linear_image L2
    have hKne : K.Nonempty := by
      obtain ⟨x, hx⟩ := hqne
      have hxQ : x ∈ Q.val := hsq ▸ subset_convexHull ℝ _ hx
      exact ⟨_, ⟨_, ⟨_, ⟨x, hxQ, rfl⟩, rfl⟩, rfl⟩⟩
    obtain ⟨xmin, xmax, ymin, ymax, _, _, hvol_K⟩ := volume_add_Box2 K hKc hKx hKne
    refine ⟨xmax - xmin, ymax - ymin, fun {A₀} {u₀} {v₀} h₀ => ?_⟩
    rcases h₀ with ⟨rfl, rfl, rfl⟩ | ⟨a₀, b₀, c₀, d₀, ha₀, hc₀, rfl, rfl, hbox₀⟩
    · simp only [zero_mul, add_zero, mul_zero]
      simpa using scalarProduct_two_sum (n := 2) (d₀ := 1) (d₁ := 1) (by decide) (by decide) ∅ Q.val
        (Finset.univ : Finset (Fin 1)) (fun _ => 0) (fun _ => 0) (fun _ _ => by simp)
        (fun _ _ => by simp) fun s₀ s₁ _ _ _ _ => by simp [relativeTranslationVolume]
    let P' : Fin 4 → Polynomial ℝ
      | 0 => Polynomial.C (c₂ * ((b₀ - a₀) * (d₀ - c₀))) * Polynomial.X ^ 2
      | 1 => Polynomial.C (c₂ * (b₀ - a₀)) * Polynomial.X
      | 2 => Polynomial.C (c₂ * (d₀ - c₀)) * Polynomial.X
      | 3 => Polynomial.C (c₂ * (volume K).toReal)
    let Q' : Fin 4 → Polynomial ℝ
      | 0 => 1
      | 1 => Polynomial.C (ymax - ymin) * Polynomial.X
      | 2 => Polynomial.C (xmax - xmin) * Polynomial.X
      | 3 => Polynomial.X ^ 2
    have hP' : ∀ i ∈ (Finset.univ : Finset (Fin 4)), (P' i).natDegree ≤ 2 := by
      intro i _; fin_cases i
      · exact Polynomial.natDegree_C_mul_le _ _ |>.trans (by simp)
      · exact Polynomial.natDegree_C_mul_le _ _ |>.trans (by simp)
      · exact Polynomial.natDegree_C_mul_le _ _ |>.trans (by simp)
      · dsimp only [P']; exact (Polynomial.natDegree_C (a := c₂ * (volume K).toReal)).le.trans (by omega)
    have hQ' : ∀ i ∈ (Finset.univ : Finset (Fin 4)), (Q' i).natDegree ≤ 2 := by
      intro i _; fin_cases i
      · simp [Q']
      · exact Polynomial.natDegree_C_mul_le _ _ |>.trans (by simp)
      · exact Polynomial.natDegree_C_mul_le _ _ |>.trans (by simp)
      · simp [Q']
    have hsp := scalarProduct_two_sum (n := 2) (d₀ := 1) (d₁ := 1) (by decide) (by decide) A₀ Q.val
      (Finset.univ : Finset (Fin 4)) P' Q' hP' hQ' fun s₀ s₁ hs₀ _ hs₁ _ => ?_
    · rw [hsp, Fin.sum_univ_four]
      dsimp only [P', Q']
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X,
        Polynomial.coeff_one, Polynomial.coeff_C]
      norm_num
      ring
    · rw [hc₂]
      have him (s : ℕ) (A : Set (Space 2)) :
          Φ '' ((fun x : Space 2 => (s : ℝ) • x) '' A) = (fun y : Space 2 => (s : ℝ) • y) '' (Φ '' A) := by
        ext y; simp only [Set.mem_image]
        constructor
        · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨Φ x, ⟨x, hx, rfl⟩, (map_smul Φ (s : ℝ) x).symm⟩
        · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨(s : ℝ) • x, ⟨x, hx, rfl⟩, map_smul Φ (s : ℝ) x⟩
      rw [him s₀ A₀, hbox₀, smul_Box2 hs₀]
      have hs₀0 : (0 : ℝ) ≤ s₀ := Nat.cast_nonneg _
      have hs₁0 : (0 : ℝ) < s₁ := Nat.cast_pos.mpr (by omega)
      dsimp only [relativeTranslationVolume]
      let T : (Fin 1 → Space 2) → (ℝ × ℝ) := fun z =>
        ((s₁ : ℝ)⁻¹ * (z 0 0 - (s₀ : ℝ) * a₀), (s₁ : ℝ)⁻¹ * (z 0 1 - (s₀ : ℝ) * c₀))
      let Sset : Set (ℝ × ℝ) := {p : ℝ × ℝ | ∃ k ∈ K,
        p.1 - k.1 ∈ Set.Icc 0 ((s₀ : ℝ) * (b₀ - a₀) / (s₁ : ℝ)) ∧
        p.2 - k.2 ∈ Set.Icc 0 ((s₀ : ℝ) * (d₀ - c₀) / (s₁ : ℝ))}
      have hpre : {z : Fin [Φ '' ((fun x => (s₁ : ℝ) • x) '' Q.val)].length → Space 2 |
          ∃ x ∈ Box2 ((s₀ : ℝ) * a₀) ((s₀ : ℝ) * b₀) ((s₀ : ℝ) * c₀) ((s₀ : ℝ) * d₀),
            ∀ i, x - z i ∈ ([Φ '' ((fun x => (s₁ : ℝ) • x) '' Q.val)] : List (Set (Space 2))).get i} =
          T ⁻¹' Sset := by
        ext z
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, T, Sset, Box2, Set.mem_pi, Set.mem_univ,
          forall_const, List.get_eq_getElem, Set.mem_Icc, K, Set.mem_image, toPair]
        constructor
        · rintro ⟨x, hx, hz⟩
          have hx0 := hx 0; have hx1 := hx 1
          simp at hx0 hx1
          obtain ⟨q, ⟨q', hq', rfl⟩, hq_eq⟩ := hz 0
          refine ⟨(Φ (-q') 0, Φ (-q') 1), ⟨Φ (-q'), ⟨-q', ⟨q', hq', rfl⟩, rfl⟩, rfl⟩, ?_, ?_⟩
          · have h0 := congrFun hq_eq 0
            simp only [Pi.sub_apply, map_smul, Pi.smul_apply, smul_eq_mul] at h0
            have hneg0 : Φ (-q') 0 = -Φ q' 0 := by rw [map_neg]; rfl
            rw [hneg0]
            have hdiff : (s₁ : ℝ)⁻¹ * (z 0 0 - (s₀ : ℝ) * a₀) - -Φ q' 0 =
                (s₁ : ℝ)⁻¹ * (x 0 - (s₀ : ℝ) * a₀) := by
              field_simp [hs₁0.ne']; linarith
            rw [hdiff]
            exact ⟨mul_nonneg (inv_nonneg.mpr hs₁0.le) (by linarith),
              by rw [div_eq_mul_inv, mul_comm ((s₀ : ℝ) * _)]; exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hs₁0.le)⟩
          · have h1 := congrFun hq_eq 1
            simp only [Pi.sub_apply, map_smul, Pi.smul_apply, smul_eq_mul] at h1
            have hneg1 : Φ (-q') 1 = -Φ q' 1 := by rw [map_neg]; rfl
            rw [hneg1]
            have hdiff : (s₁ : ℝ)⁻¹ * (z 0 1 - (s₀ : ℝ) * c₀) - -Φ q' 1 =
                (s₁ : ℝ)⁻¹ * (x 1 - (s₀ : ℝ) * c₀) := by
              field_simp [hs₁0.ne']; linarith
            rw [hdiff]
            exact ⟨mul_nonneg (inv_nonneg.mpr hs₁0.le) (by linarith),
              by rw [div_eq_mul_inv, mul_comm ((s₀ : ℝ) * _)]; exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hs₁0.le)⟩
        · rintro ⟨k, ⟨_, ⟨_, ⟨q', hq', rfl⟩, rfl⟩, rfl⟩, hk1, hk2⟩
          have hneg0 : Φ (-q') 0 = -Φ q' 0 := by rw [map_neg]; rfl
          have hneg1 : Φ (-q') 1 = -Φ q' 1 := by rw [map_neg]; rfl
          dsimp only at hk1 hk2
          rw [hneg0] at hk1; rw [hneg1] at hk2
          let x : Space 2 := fun j => if j = 0 then z 0 0 + (s₁ : ℝ) * Φ q' 0 else z 0 1 + (s₁ : ℝ) * Φ q' 1
          refine ⟨x, fun j => ?_, fun i => ?_⟩
          · fin_cases j
            · change z 0 0 + (s₁ : ℝ) * Φ q' 0 ∈ Set.Icc ((s₀ : ℝ) * a₀) ((s₀ : ℝ) * b₀)
              have h1 := mul_le_mul_of_nonneg_left hk1.1 hs₁0.le
              have h2 := mul_le_mul_of_nonneg_left hk1.2 hs₁0.le
              rw [mul_zero] at h1
              have h1' : (s₁ : ℝ) * ((s₁ : ℝ)⁻¹ * (z 0 0 - (s₀ : ℝ) * a₀) - -Φ q' 0) =
                  z 0 0 + (s₁ : ℝ) * Φ q' 0 - (s₀ : ℝ) * a₀ := by field_simp [hs₁0.ne']; ring
              have h2' : (s₁ : ℝ) * ((s₀ : ℝ) * (b₀ - a₀) / (s₁ : ℝ)) = (s₀ : ℝ) * (b₀ - a₀) := by field_simp [hs₁0.ne']
              rw [h1'] at h1 h2; rw [h2'] at h2
              exact ⟨by linarith, by linarith⟩
            · change z 0 1 + (s₁ : ℝ) * Φ q' 1 ∈ Set.Icc ((s₀ : ℝ) * c₀) ((s₀ : ℝ) * d₀)
              have h1 := mul_le_mul_of_nonneg_left hk2.1 hs₁0.le
              have h2 := mul_le_mul_of_nonneg_left hk2.2 hs₁0.le
              rw [mul_zero] at h1
              have h1' : (s₁ : ℝ) * ((s₁ : ℝ)⁻¹ * (z 0 1 - (s₀ : ℝ) * c₀) - -Φ q' 1) =
                  z 0 1 + (s₁ : ℝ) * Φ q' 1 - (s₀ : ℝ) * c₀ := by field_simp [hs₁0.ne']; ring
              have h2' : (s₁ : ℝ) * ((s₀ : ℝ) * (d₀ - c₀) / (s₁ : ℝ)) = (s₀ : ℝ) * (d₀ - c₀) := by field_simp [hs₁0.ne']
              rw [h1'] at h1 h2; rw [h2'] at h2
              exact ⟨by linarith, by linarith⟩
          · fin_cases i
            refine ⟨(s₁ : ℝ) • q', ⟨q', hq', rfl⟩, ?_⟩
            ext j; fin_cases j <;> simp [x, map_smul]
      let shift : Fin 1 → Space 2 := fun _ => ![(s₀ : ℝ) * a₀, (s₀ : ℝ) * c₀]
      let e1 : (Fin 1 → Space 2) ≃ᵐ Space 2 := MeasurableEquiv.funUnique (Fin 1) (Space 2)
      let e2 : Space 2 ≃ᵐ ℝ × ℝ := MeasurableEquiv.piFinTwo (fun _ => ℝ)
      let sc : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := ((s₁ : ℝ)⁻¹) • ContinuousLinearMap.id ℝ (ℝ × ℝ)
      have hT_comp : T = sc ∘ (e2 ∘ e1) ∘ (fun z : Fin 1 → Space 2 => z + (-shift)) := by
        ext z
        · simp [T, sc, e1, e2, shift, sub_eq_add_neg]
        · simp [T, sc, e1, e2, shift, sub_eq_add_neg]
      have hm1 : MeasurePreserving (fun z : Fin 1 → Space 2 => z + (-shift)) volume volume :=
        measurePreserving_add_right volume (-shift)
      have hm2 : MeasurePreserving (e2 ∘ e1) (volume : Measure (Fin 1 → Space 2)) volume :=
        (volume_preserving_piFinTwo (fun _ => ℝ)).comp (volume_preserving_funUnique (Fin 1) (Space 2))
      have hm12 := hm2.comp hm1
      have hSset_meas : MeasurableSet Sset := by
        have heq : Sset = (fun q : (ℝ × ℝ) × (ℝ × ℝ) => (q.1.1 + q.2.1, q.1.2 + q.2.2)) ''
            (K ×ˢ (Set.Icc 0 ((s₀ : ℝ) * (b₀ - a₀) / (s₁ : ℝ)) ×ˢ
              Set.Icc 0 ((s₀ : ℝ) * (d₀ - c₀) / (s₁ : ℝ)))) := by
          ext ⟨p1, p2⟩
          simp only [Sset, Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod]
          constructor
          · rintro ⟨k, hk, h1, h2⟩
            exact ⟨(k, (p1 - k.1, p2 - k.2)), ⟨hk, h1, h2⟩, Prod.ext (by ring) (by ring)⟩
          · rintro ⟨⟨⟨k1, k2⟩, ⟨t1, t2⟩⟩, ⟨hk, ht1, ht2⟩, heq⟩
            have h1 : k1 + t1 = p1 := congrArg Prod.fst heq
            have h2 : k2 + t2 = p2 := congrArg Prod.snd heq
            exact ⟨(k1, k2), hk, ⟨by dsimp; linarith [ht1.1], by dsimp; linarith [ht1.2]⟩,
              ⟨by dsimp; linarith [ht2.1], by dsimp; linarith [ht2.2]⟩⟩
        rw [heq]
        exact ((hKc.prod (isCompact_Icc.prod isCompact_Icc)).image (by fun_prop)).isClosed.measurableSet
      have hsc_det : LinearMap.det (sc : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) = ((s₁ : ℝ)⁻¹) ^ 2 := by
        have hmat : (sc : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) = ((s₁ : ℝ)⁻¹) • LinearMap.id := rfl
        rw [hmat, LinearMap.det_smul]
        simp
      have hsc_ne : LinearMap.det (sc : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) ≠ 0 := by
        rw [hsc_det]; exact pow_ne_zero 2 (inv_ne_zero hs₁0.ne')
      have hsc_pre : volume (sc ⁻¹' Sset) = ENNReal.ofReal ((s₁ : ℝ) ^ 2) * volume Sset := by
        have := Measure.addHaar_preimage_continuousLinearMap (volume : Measure (ℝ × ℝ)) hsc_ne Sset
        rw [hsc_det] at this
        have hinv : |(((s₁ : ℝ)⁻¹) ^ 2)⁻¹| = (s₁ : ℝ) ^ 2 := by
          rw [inv_pow, inv_inv, abs_of_nonneg (sq_nonneg _)]
        rwa [hinv] at this
      have hvol_T : volume (T ⁻¹' Sset) = ENNReal.ofReal ((s₁ : ℝ) ^ 2) * volume Sset := by
        rw [hT_comp, Set.preimage_comp, Set.preimage_comp]
        have hm12' := hm12.measure_preimage (sc.continuous.measurable hSset_meas).nullMeasurableSet
        erw [hm12']
        exact hsc_pre
      rw [hpre, hvol_T, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)]
      have hbox_val := hvol_K ((s₀ : ℝ) * (b₀ - a₀) / (s₁ : ℝ)) ((s₀ : ℝ) * (d₀ - c₀) / (s₁ : ℝ))
        (div_nonneg (mul_nonneg hs₀0 (sub_nonneg.mpr ha₀)) hs₁0.le)
        (div_nonneg (mul_nonneg hs₀0 (sub_nonneg.mpr hc₀)) hs₁0.le)
      change c₂ * ((s₁ : ℝ) ^ 2 * (volume Sset).toReal) = _
      rw [hbox_val]
      rw [Fin.sum_univ_four]
      dsimp only [P', Q']
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow,
        Polynomial.eval_one]
      field_simp [hs₁0.ne']
  · rw [Finset.not_nonempty_iff_eq_empty] at hqne
    have hQe : Q.val = ∅ := by rw [← hsq, hqne]; simp
    refine ⟨0, 0, fun {A₀} {u₀} {v₀} _ => ?_⟩
    simp only [add_zero, mul_zero]
    simpa using scalarProduct_two_sum (n := 2) (d₀ := 1) (d₁ := 1) (by decide) (by decide) A₀ Q.val
      (Finset.univ : Finset (Fin 1)) (fun _ => 0) (fun _ => 0) (fun _ _ => by simp)
      (fun _ _ => by simp) fun s₀ s₁ _ _ _ _ => by simp [hQe, relativeTranslationVolume_empty_two]

lemma list_map_sum_lin {α : Type*} (L : List α) (f g : α → ℝ) (c₁ c₂ : ℝ) :
    (L.map (fun a => c₁ * f a + c₂ * g a)).sum =
      c₁ * (L.map f).sum + c₂ * (L.map g).sum := by
  induction L with
  | nil => simp
  | cons hd tl ih => simp only [List.map_cons, List.sum_cons, ih]; ring

lemma list_map_sum_mul_const {α : Type*} (L : List α) (f : α → ℝ) (c : ℝ) :
    (L.map (fun a => c * f a)).sum = c * (L.map f).sum := by
  induction L with
  | nil => simp
  | cons hd tl ih => simp only [List.map_cons, List.sum_cons, ih]; ring

lemma list_map_sum_mul_right {α : Type*} (L : List α) (f : α → ℝ) (c : ℝ) :
    (L.map (fun a => f a * c)).sum = (L.map f).sum * c := by
  have heq : L.map (fun a => f a * c) = L.map (fun a => c * f a) :=
    List.map_congr_left fun _ _ => mul_comm _ _
  rw [heq, list_map_sum_mul_const, mul_comm]

lemma list_map_sum_double {α : Type*} (L : List α) (f : α → ℝ) (c : ℝ) :
    (L.map (fun a => (L.map (fun b => f a * f b * c)).sum)).sum =
      c * ((L.map f).sum * (L.map f).sum) := by
  have h1 : ∀ r : ℝ, (L.map (fun b => r * f b * c)).sum = (r * c) * (L.map f).sum := by
    intro r
    have heq : L.map (fun b => r * f b * c) = L.map (fun b => (r * c) * f b) :=
      List.map_congr_left fun _ _ => by ring
    rw [heq, list_map_sum_mul_const]
  simp_rw [h1]
  have heq2 : L.map (fun a => (f a * c) * (L.map f).sum) =
      L.map (fun a => (c * (L.map f).sum) * f a) :=
    List.map_congr_left fun _ _ => by ring
  rw [heq2, list_map_sum_mul_const]
  ring

noncomputable def unitIntervalPolytope1 : Polytope 1 :=
  ⟨Box1 0 1, {![0], ![1]}, by
    apply Set.Subset.antisymm
    · refine convexHull_min ?_ (convex_pi fun _ _ => convex_Icc 0 1)
      intro x hx
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · intro i _; fin_cases i; norm_num
      · intro i _; fin_cases i; norm_num
    · intro y hy
      have hy0 := hy 0 (Set.mem_univ _)
      simp only [Set.mem_Icc] at hy0
      have hcomb : (1 - y 0) • (![0] : Space 1) + y 0 • (![1] : Space 1) = y := by
        ext i; fin_cases i; simp
      rw [← hcomb]
      exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ (by simp))
        (subset_convexHull ℝ _ (by simp)) (by linarith) hy0.1 (by linarith)⟩

lemma main_n1 (E : Lines 1) (_hE : spanningLines E) (hEcard : E.card = 1)
    (k : ℕ) (hk : k ≤ 1 / 2) (C₀ : Polytope 1) (_hC₀ : coneRepresentative E C₀)
    (C : Fin (1 - 2 * k) → Polytope 1) (hC : ∀ i, coneRepresentative E (C i)) :
    (∀ x : Combination 1 k, allowedCombination E x →
      vanishesAfter x (List.ofFn C) → vanishesAfter x []) ∧
    (∀ x : Combination 1 k, allowedCombination E x →
      vanishesAfter x (C₀ :: List.ofFn C) →
      0 ≤ hodgeValue x (List.ofFn C) ∧
        (hodgeValue x (List.ofFn C) = 0 ↔ vanishesAfter x [])) := by
  classical
  have hk0 : k = 0 := by omega
  subst hk0
  have hC0_ne : (C 0).val.Nonempty := by
    obtain ⟨L, hLE⟩ := Finset.card_pos.mp (by omega : 0 < E.card)
    obtain ⟨u, _, _, a, _, hne, _⟩ := (hC 0).2.2 L hLE
    obtain ⟨p, hp, _⟩ := hne
    exact ⟨p, hp⟩
  obtain ⟨a₁, b₁, ha₁b₁, hC0_box⟩ : ∃ a b : ℝ, a ≤ b ∧ (C 0).val = Box1 a b := by
    rcases polytope_dim1_box (C 0) with he | h
    · exfalso; obtain ⟨p, hp⟩ := hC0_ne; rw [he] at hp; exact hp
    · exact h
  have hsp_C_unit : scalarProduct [(0, (C 0).val), (1, unitIntervalPolytope1.val)] = 1 := by
    let P : Fin 2 → Polynomial ℝ := ![Polynomial.C (b₁ - a₁) * Polynomial.X, 1]
    let Q : Fin 2 → Polynomial ℝ := ![1, Polynomial.C 1 * Polynomial.X]
    have hP : ∀ i ∈ (Finset.univ : Finset (Fin 2)), (P i).natDegree ≤ 1 := fun i _ => by
      fin_cases i
      · exact Polynomial.natDegree_C_mul_le _ _ |>.trans (by simp)
      · simp [P]
    have hQ : ∀ i ∈ (Finset.univ : Finset (Fin 2)), (Q i).natDegree ≤ 1 := fun i _ => by
      fin_cases i
      · simp [Q]
      · exact Polynomial.natDegree_C_mul_le _ _ |>.trans (by simp)
    have hsp := scalarProduct_two_sum (n := 1) (d₀ := 0) (d₁ := 1) (by decide) (by decide)
      (C 0).val unitIntervalPolytope1.val (Finset.univ : Finset (Fin 2)) P Q hP hQ
      fun s₀ s₁ hs₀ _ hs₁ _ => ?_
    · rw [hsp, Fin.sum_univ_two]
      simp [P, Q]
    · dsimp only [unitIntervalPolytope1]
      rw [hC0_box, smul_Box1 hs₀, smul_Box1 hs₁]
      rw [vol_Box1_two (mul_le_mul_of_nonneg_left ha₁b₁ (Nat.cast_nonneg _))
        (mul_le_mul_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1) (Nat.cast_nonneg _))]
      simp only [Fin.sum_univ_two, P, Q, Matrix.cons_val_zero, Matrix.cons_val_one,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
      ring
  have hvan_iff (x : Combination 1 0) :
      vanishesAfter x [] ↔ (x.map Prod.fst).sum = 0 := by
    dsimp only [vanishesAfter]
    simp only [List.length_nil, Nat.add_zero, Nat.zero_le, ↓reduceIte, List.ofFn_zero,
      List.append_nil, generatorFactors, List.map_nil, List.nil_append]
    have hsp (Q : Polytope 1) :
        (x.map (fun a => a.1 * scalarProduct [(0, Q.val)])).sum =
          (x.map Prod.fst).sum * (if Q.val.Nonempty then (1 : ℝ) else 0) := by
      rw [scalarProduct_dim1_one]
      exact list_map_sum_mul_right x Prod.fst _
    constructor
    · intro hQ
      have h1 := hQ unitIntervalPolytope1
      rw [hsp] at h1
      have hne : unitIntervalPolytope1.val.Nonempty :=
        ⟨![0], fun _ _ => by simp⟩
      simpa [hne] using h1
    · intro h0 Q
      rw [hsp, h0, zero_mul]
  constructor
  · intro x _ hvan
    rw [hvan_iff]
    dsimp only [vanishesAfter] at hvan
    simp only [List.length_ofFn, Nat.zero_add, le_refl, ↓reduceIte, List.ofFn_zero,
      List.nil_append, generatorFactors] at hvan
    have h1 := hvan unitIntervalPolytope1
    have hC_list : List.ofFn C = [C 0] := by simp [List.ofFn_succ]
    rw [hC_list] at h1
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      hsp_C_unit, mul_one] at h1
    simpa [List.map_map, Function.comp_def] using h1
  · intro x _ _
    dsimp only [hodgeValue]
    have hC_list : List.ofFn C = [C 0] := by simp [List.ofFn_succ]
    rw [hC_list]
    simp only [List.ofFn_zero, reflectedFactors, generatorFactors, List.map_nil, List.map_cons,
      List.nil_append, pow_zero, one_mul, Nat.sub_self]
    have h1 : scalarProduct [(0, (C 0).val)] = 1 := by
      rw [scalarProduct_dim1_one, if_pos hC0_ne]
    simp only [h1]
    have hsum_eq : (x.map (fun a => (x.map (fun b => a.1 * b.1 * 1)).sum)).sum =
        1 * ((x.map Prod.fst).sum * (x.map Prod.fst).sum) :=
      list_map_sum_double x Prod.fst 1
    rw [hsum_eq, one_mul, hvan_iff]
    exact ⟨mul_self_nonneg _, by simp [mul_self_eq_zero]⟩

lemma main_n2_k0 (E : Lines 2) (hE : spanningLines E) (hEcard : E.card = 2)
    (C₀ : Polytope 2) (hC₀ : coneRepresentative E C₀)
    (C : Fin (2 - 2 * 0) → Polytope 2) (hC : ∀ i, coneRepresentative E (C i)) :
    (∀ x : Combination 2 0, allowedCombination E x →
      vanishesAfter x (List.ofFn C) → vanishesAfter x []) ∧
    (∀ x : Combination 2 0, allowedCombination E x →
      vanishesAfter x (C₀ :: List.ofFn C) →
      0 ≤ hodgeValue x (List.ofFn C) ∧
        (hodgeValue x (List.ofFn C) = 0 ↔ vanishesAfter x [])) := by
  classical
  obtain ⟨L₀, L₁, f₀, f₁, _, hEeq, hL₀, hL₁, hf₀L, hf₀nz, hf₁L, hf₁nz, hli, Φ, hΦ⟩ :=
    exists_coord_equiv_of_spanningLines hE hEcard
  obtain ⟨c₂, hc₂_pos, hc₂⟩ := relativeTranslationVolume_linearEquiv_two Φ
  obtain ⟨c₃, hc₃_pos, hc₃⟩ := relativeTranslationVolume_linearEquiv_three Φ
  have hCone : ∀ P : Polytope 2, coneRepresentative E P →
      ∃ u v : ℝ, 0 < u ∧ 0 < v ∧ HasBox2 Φ P.val u v := by
    intro P hP
    rw [hEeq] at hP
    obtain ⟨a₀, b₀, a₁, b₁, ha, hc, hbox⟩ :=
      coneRepresentative_dim2_pos L₀ L₁ f₀ f₁ hL₀ hL₁ hf₀L hf₀nz hf₁L hf₁nz hli Φ hΦ P hP
    exact ⟨b₀ - a₀, b₁ - a₁, sub_pos.mpr ha, sub_pos.mpr hc,
      Or.inr ⟨a₀, b₀, a₁, b₁, ha.le, hc.le, rfl, rfl, hbox⟩⟩
  obtain ⟨u₀, v₀, hu₀, hv₀, hbox₀⟩ := hCone C₀ hC₀
  obtain ⟨u₁, v₁, hu₁, hv₁, hbox₁⟩ := hCone (C 0) (hC 0)
  obtain ⟨u₂, v₂, hu₂, hv₂, hbox₂⟩ := hCone (C 1) (hC 1)
  have hC_list : List.ofFn C = [C 0, C 1] := by simp [List.ofFn_succ]
  have hsp3 : scalarProduct [(1, (C 0).val), (1, (C 1).val), (2, C₀.val)] =
      c₃ * (u₁ * v₂ + v₁ * u₂) * (u₀ * v₀) :=
    scalarProduct_dim2_three Φ c₃ hc₃ hbox₁ hbox₂ hbox₀
  have hsp2 : scalarProduct [(1, (C 0).val), (1, (C 1).val)] = c₂ * (u₁ * v₂ + v₁ * u₂) :=
    scalarProduct_dim2_two Φ c₂ hc₂ hbox₁ hbox₂
  have hpos3 : 0 < c₃ * (u₁ * v₂ + v₁ * u₂) * (u₀ * v₀) := by positivity
  have hpos2 : 0 < c₂ * (u₁ * v₂ + v₁ * u₂) := by positivity
  have hvan_iff (x : Combination 2 0) :
      vanishesAfter x [] ↔ (x.map Prod.fst).sum = 0 := by
    dsimp only [vanishesAfter]
    simp only [List.length_nil, Nat.add_zero, Nat.zero_le, ↓reduceIte, List.ofFn_zero,
      List.append_nil, generatorFactors, List.map_nil, List.nil_append]
    have hsp (Q : Polytope 2) :
        (x.map (fun a => a.1 * scalarProduct [(0, Q.val)])).sum =
          (x.map Prod.fst).sum * (if Q.val.Nonempty then (1 : ℝ) else 0) := by
      rw [scalarProduct_dim2_one]
      exact list_map_sum_mul_right x Prod.fst _
    constructor
    · intro hQ
      have h1 := hQ C₀
      rw [hsp] at h1
      have hC₀_ne : C₀.val.Nonempty := by
        rcases hbox₀ with ⟨_, h, _⟩ | ⟨a₀, b₀, a₁, b₁, ha₀b₀, ha₁b₁, _, _, hbox⟩
        · linarith
        · have hmem : (![a₀, a₁] : Space 2) ∈ Box2 a₀ b₀ a₁ b₁ := by
            intro j _; fin_cases j <;> simp [Set.mem_Icc, ha₀b₀, ha₁b₁]
          rw [← hbox] at hmem
          obtain ⟨p, hp, _⟩ := hmem
          exact ⟨p, hp⟩
      simpa [hC₀_ne] using h1
    · intro h0 Q
      rw [hsp, h0, zero_mul]
  constructor
  · intro x _ hvan
    rw [hvan_iff]
    dsimp only [vanishesAfter] at hvan
    rw [hC_list] at hvan
    simp only [List.length_cons, List.length_nil, Nat.zero_add, le_refl, ↓reduceIte,
      List.ofFn_zero, List.nil_append, generatorFactors, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append] at hvan
    have h1 := hvan C₀
    simp only [hsp3] at h1
    rw [list_map_sum_mul_right x Prod.fst _] at h1
    exact (mul_eq_zero.mp h1).resolve_right hpos3.ne'
  · intro x _ _
    dsimp only [hodgeValue]
    rw [hC_list]
    simp only [List.ofFn_zero, reflectedFactors, generatorFactors, List.map_nil, List.map_cons,
      List.nil_append, pow_zero, one_mul, hsp2]
    rw [list_map_sum_double x Prod.fst _, hvan_iff]
    refine ⟨mul_nonneg hpos2.le (mul_self_nonneg _), ?_⟩
    rw [mul_eq_zero, or_iff_right hpos2.ne', mul_self_eq_zero]

lemma main_n2_k1 (E : Lines 2) (hE : spanningLines E) (hEcard : E.card = 2)
    (C₀ : Polytope 2) (hC₀ : coneRepresentative E C₀)
    (C : Fin (2 - 2 * 1) → Polytope 2) :
    (∀ x : Combination 2 1, allowedCombination E x →
      vanishesAfter x (List.ofFn C) → vanishesAfter x []) ∧
    (∀ x : Combination 2 1, allowedCombination E x →
      vanishesAfter x (C₀ :: List.ofFn C) →
      0 ≤ hodgeValue x (List.ofFn C) ∧
        (hodgeValue x (List.ofFn C) = 0 ↔ vanishesAfter x [])) := by
  classical
  have hC_nil : List.ofFn C = [] := by simp
  rw [hC_nil]
  refine ⟨fun _ _ h => h, fun x hx hvan => ?_⟩
  obtain ⟨L₀, L₁, f₀, f₁, _, hEeq, hL₀, hL₁, hf₀L, hf₀nz, hf₁L, hf₁nz, hli, Φ, hΦ⟩ :=
    exists_coord_equiv_of_spanningLines hE hEcard
  obtain ⟨c₂, hc₂_pos, hc₂⟩ := relativeTranslationVolume_linearEquiv_two Φ
  obtain ⟨c₃, hc₃_pos, hc₃⟩ := relativeTranslationVolume_linearEquiv_three Φ
  have hC₀' : coneRepresentative {L₀, L₁} C₀ := hEeq ▸ hC₀
  obtain ⟨a₀, b₀, a₁, b₁, ha₀, ha₁, hC₀_box⟩ :=
    coneRepresentative_dim2_pos L₀ L₁ f₀ f₁ hL₀ hL₁ hf₀L hf₀nz hf₁L hf₁nz hli Φ hΦ C₀ hC₀'
  let u₀ := b₀ - a₀
  let v₀ := b₁ - a₁
  have hu₀ : 0 < u₀ := sub_pos.mpr ha₀
  have hv₀ : 0 < v₀ := sub_pos.mpr ha₁
  have hbox₀ : HasBox2 Φ C₀.val u₀ v₀ := Or.inr ⟨a₀, b₀, a₁, b₁, ha₀.le, ha₁.le, rfl, rfl, hC₀_box⟩
  let hasBox (P : Polytope 2) (hP : supportedBy E P) : ∃ uv : ℝ × ℝ, HasBox2 Φ P.val uv.1 uv.2 := by
    rw [hEeq] at hP
    rcases polytope_dim2_box L₀ L₁ f₀ f₁ hL₀ hL₁ hf₀L hf₀nz hf₁L hf₁nz hli Φ hΦ P hP with
      he | ⟨x₀, y₀, x₁, y₁, hx0, hx1, hbx⟩
    · exact ⟨(0, 0), Or.inl ⟨he, rfl, rfl⟩⟩
    · exact ⟨(y₀ - x₀, y₁ - x₁), Or.inr ⟨x₀, y₀, x₁, y₁, hx0, hx1, rfl, rfl, hbx⟩⟩
  let uOf (P : Polytope 2) : ℝ :=
    if h : supportedBy E P then (Classical.choose (hasBox P h)).1 else 0
  let vOf (P : Polytope 2) : ℝ :=
    if h : supportedBy E P then (Classical.choose (hasBox P h)).2 else 0
  have hbox_mem (a : ℝ × (Fin 1 → Polytope 2)) (ha : a ∈ x) :
      HasBox2 Φ (a.2 0).val (uOf (a.2 0)) (vOf (a.2 0)) := by
    have hsup : supportedBy E (a.2 0) := hx a ha 0
    simp only [uOf, vOf, dif_pos hsup]
    exact Classical.choose_spec (hasBox (a.2 0) hsup)
  let U : ℝ := (x.map (fun a => a.1 * uOf (a.2 0))).sum
  let V : ℝ := (x.map (fun a => a.1 * vOf (a.2 0))).sum
  -- From vanishesAfter x [C₀], deduce U * v₀ + V * u₀ = 0!
  have hUV : U * v₀ + V * u₀ = 0 := by
    dsimp only [vanishesAfter] at hvan
    simp only [List.length_singleton, Nat.reduceAdd, le_refl, ↓reduceIte] at hvan
    have hQ := hvan C₀
    have hcongr : (x.map (fun a => a.1 * scalarProduct (generatorFactors (List.ofFn a.2 ++ [C₀]) ++ [(2, C₀.val)]))) =
        x.map (fun a => (c₃ * (u₀ * v₀) * v₀) * (a.1 * uOf (a.2 0)) +
          (c₃ * (u₀ * v₀) * u₀) * (a.1 * vOf (a.2 0))) := by
      refine List.map_congr_left fun a ha => ?_
      have hlist : generatorFactors (List.ofFn a.2 ++ [C₀]) ++ [(2, C₀.val)] =
          [(1, (a.2 0).val), (1, C₀.val), (2, C₀.val)] := by
        simp [generatorFactors, List.ofFn_succ]
      rw [hlist, scalarProduct_dim2_three Φ c₃ hc₃ (hbox_mem a ha) hbox₀ hbox₀]
      ring
    rw [hcongr, list_map_sum_lin] at hQ
    have hfac : (c₃ * (u₀ * v₀) * v₀) * U + (c₃ * (u₀ * v₀) * u₀) * V =
        (c₃ * (u₀ * v₀)) * (U * v₀ + V * u₀) := by ring
    change (c₃ * (u₀ * v₀) * v₀) * U + (c₃ * (u₀ * v₀) * u₀) * V = 0 at hQ
    rw [hfac] at hQ
    have hpos : 0 < c₃ * (u₀ * v₀) := by positivity
    exact (mul_eq_zero.mp hQ).resolve_left hpos.ne'
  -- Compute hodgeValue x [] = - (2 * c₂ * U * V)
  have hhodge : hodgeValue x [] = - (2 * c₂ * U * V) := by
    dsimp only [hodgeValue]
    have hpair : ∀ a ∈ x, ∀ b ∈ x,
        (-1 : ℝ) ^ 1 * a.1 * b.1 * scalarProduct (reflectedFactors (List.ofFn a.2) ++ generatorFactors (List.ofFn b.2 ++ [])) =
          (- c₂ * (a.1 * uOf (a.2 0))) * (b.1 * vOf (b.2 0)) +
            (- c₂ * (a.1 * vOf (a.2 0))) * (b.1 * uOf (b.2 0)) := by
      intro a ha b hb
      have hlist : reflectedFactors (List.ofFn a.2) ++ generatorFactors (List.ofFn b.2 ++ []) =
          [(1, (fun z => -z) '' (a.2 0).val), (1, (b.2 0).val)] := by
        simp [reflectedFactors, generatorFactors, List.ofFn_succ]
      rw [hlist, scalarProduct_dim2_two Φ c₂ hc₂ (hbox_mem a ha).neg (hbox_mem b hb)]
      ring
    have h1 : ∀ a ∈ x,
        (x.map (fun b => (-1 : ℝ) ^ 1 * a.1 * b.1 *
          scalarProduct (reflectedFactors (List.ofFn a.2) ++ generatorFactors (List.ofFn b.2 ++ [])))).sum =
          (-c₂ * V) * (a.1 * uOf (a.2 0)) + (-c₂ * U) * (a.1 * vOf (a.2 0)) := by
      intro a ha
      have heq : (x.map (fun b => (-1 : ℝ) ^ 1 * a.1 * b.1 *
          scalarProduct (reflectedFactors (List.ofFn a.2) ++ generatorFactors (List.ofFn b.2 ++ [])))) =
          x.map (fun b => (- c₂ * (a.1 * uOf (a.2 0))) * (b.1 * vOf (b.2 0)) +
            (- c₂ * (a.1 * vOf (a.2 0))) * (b.1 * uOf (b.2 0))) :=
        List.map_congr_left fun b hb => hpair a ha b hb
      rw [heq, list_map_sum_lin]
      change (-c₂ * (a.1 * uOf (a.2 0))) * V + (-c₂ * (a.1 * vOf (a.2 0))) * U = _
      ring
    have h2 : (x.map (fun a => (x.map (fun b => (-1 : ℝ) ^ 1 * a.1 * b.1 *
        scalarProduct (reflectedFactors (List.ofFn a.2) ++ generatorFactors (List.ofFn b.2 ++ [])))).sum)).sum =
        (x.map (fun a => (-c₂ * V) * (a.1 * uOf (a.2 0)) + (-c₂ * U) * (a.1 * vOf (a.2 0)))).sum := by
      congr 1; exact List.map_congr_left h1
    rw [h2, list_map_sum_lin]
    change (-c₂ * V) * U + (-c₂ * U) * V = -(2 * c₂ * U * V)
    ring
  have hhodge_sq : hodgeValue x [] = 2 * c₂ * (v₀ / u₀) * U ^ 2 := by
    rw [hhodge]
    have hV : V = -(v₀ / u₀) * U := by
      have : V * u₀ = -(U * v₀) := by linarith
      field_simp [hu₀.ne']
      linarith
    rw [hV]
    ring
  refine ⟨?_, ?_⟩
  · rw [hhodge_sq]
    have : 0 ≤ 2 * c₂ * (v₀ / u₀) := by positivity
    exact mul_nonneg this (sq_nonneg U)
  · constructor
    · intro h0
      rw [hhodge_sq] at h0
      have hpos : 0 < 2 * c₂ * (v₀ / u₀) := by positivity
      have hU0 : U = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp h0).resolve_left hpos.ne')
      have hV0 : V = 0 := by
        have hVu : V * u₀ = 0 := by rw [hU0, zero_mul, zero_add] at hUV; exact hUV
        exact (mul_eq_zero.mp hVu).resolve_right hu₀.ne'
      dsimp only [vanishesAfter]
      simp only [List.length_nil, Nat.add_zero, List.append_nil]
      rw [if_pos (by decide)]
      intro Q
      obtain ⟨w₀, w₁, hQ⟩ := scalarProduct_dim2_arbitrary_Q Φ c₂ hc₂ Q
      have hcongr : (x.map (fun a => a.1 * scalarProduct (generatorFactors (List.ofFn a.2) ++ [(1, Q.val)]))) =
          x.map (fun a => (c₂ * w₁) * (a.1 * uOf (a.2 0)) + (c₂ * w₀) * (a.1 * vOf (a.2 0))) := by
        refine List.map_congr_left fun a ha => ?_
        have hlist : generatorFactors (List.ofFn a.2) ++ [(1, Q.val)] =
            [(1, (a.2 0).val), (1, Q.val)] := by
          simp [generatorFactors, List.ofFn_succ]
        rw [hlist, hQ (hbox_mem a ha)]
        ring
      rw [hcongr, list_map_sum_lin]
      change (c₂ * w₁) * U + (c₂ * w₀) * V = 0
      rw [hU0, hV0]
      ring
    · intro hvan0
      dsimp only [vanishesAfter] at hvan0
      simp only [List.length_nil, Nat.add_zero, List.append_nil] at hvan0
      rw [if_pos (by decide)] at hvan0
      let s₁ : Finset (Space 2) := {Φ.symm ![0, 0], Φ.symm ![1, 0]}
      let Q₁ : Polytope 2 := ⟨convexHull ℝ (s₁ : Set (Space 2)), s₁, rfl⟩
      have hQ₁_box : HasBox2 Φ Q₁.val 1 0 := by
        refine Or.inr ⟨0, 1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
        have hhull : Φ '' Q₁.val = convexHull ℝ ({![0, 0], ![1, 0]} : Set (Space 2)) := by
          dsimp only [Q₁]
          change Φ.toLinearMap '' convexHull ℝ (s₁ : Set (Space 2)) = _
          rw [LinearMap.image_convexHull]
          congr 1
          ext y
          simp only [s₁, Finset.coe_insert, Finset.coe_singleton, Set.mem_image,
            Set.mem_insert_iff, Set.mem_singleton_iff, LinearEquiv.coe_coe]
          constructor
          · rintro ⟨x, rfl | rfl, rfl⟩
            · left; simp
            · right; simp
          · rintro (rfl | rfl)
            · exact ⟨Φ.symm ![0, 0], Or.inl rfl, by simp⟩
            · exact ⟨Φ.symm ![1, 0], Or.inr rfl, by simp⟩
        rw [hhull]
        apply Set.Subset.antisymm
        · refine convexHull_min ?_ (convex_pi fun j _ => by fin_cases j <;> exact convex_Icc _ _)
          intro y hy
          rcases hy with rfl | hy
          · intro j _; fin_cases j <;> simp
          · rw [Set.mem_singleton_iff] at hy; subst hy; intro j _; fin_cases j <;> simp
        · intro y hy
          have hy0 := hy 0 (Set.mem_univ _)
          have hy1 := hy 1 (Set.mem_univ _)
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Set.mem_Icc] at hy0 hy1
          have hy1_eq : y 1 = 0 := by linarith
          have hcomb : (1 - y 0) • (![0, 0] : Space 2) + y 0 • (![1, 0] : Space 2) = y := by
            ext j; fin_cases j <;> simp [hy1_eq]
          rw [← hcomb]
          exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ (by simp))
            (subset_convexHull ℝ _ (by simp)) (by linarith) hy0.1 (by linarith)
      have hQ₁ := hvan0 Q₁
      have hcongr : (x.map (fun a => a.1 * scalarProduct (generatorFactors (List.ofFn a.2) ++ [(1, Q₁.val)]))) =
          x.map (fun a => c₂ * (a.1 * vOf (a.2 0))) := by
        refine List.map_congr_left fun a ha => ?_
        have hlist : generatorFactors (List.ofFn a.2) ++ [(1, Q₁.val)] =
            [(1, (a.2 0).val), (1, Q₁.val)] := by
          simp [generatorFactors, List.ofFn_succ]
        rw [hlist, scalarProduct_dim2_two Φ c₂ hc₂ (hbox_mem a ha) hQ₁_box]
        ring
      rw [hcongr, list_map_sum_mul_const] at hQ₁
      have hV0 : V = 0 := (mul_eq_zero.mp hQ₁).resolve_left hc₂_pos.ne'
      rw [hhodge, hV0]
      ring

end OMA.H1_arxiv_2504_16678_R1

theorem OMA.lowDim1 : OMA.R_arxiv_2504_16678_R1.H1 := by
  intro n hn1 hn2 E hE hEcard k hk C₀ hC₀ C hC
  have hn12 : n = 1 ∨ n = 2 := by omega
  rcases hn12 with rfl | rfl
  · exact OMA.H1_arxiv_2504_16678_R1.main_n1 E hE hEcard k hk C₀ hC₀ C hC
  · have hk01 : k = 0 ∨ k = 1 := by omega
    rcases hk01 with rfl | rfl
    · exact OMA.H1_arxiv_2504_16678_R1.main_n2_k0 E hE hEcard C₀ hC₀ C hC
    · exact OMA.H1_arxiv_2504_16678_R1.main_n2_k1 E hE hEcard C₀ hC₀ C
end
section
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/914cb9192c3220063f33e4a0e52f381fafdd0c37/proofs/arxiv-2504.16678.R1.H2.lean

-- SPDX-License-Identifier: Apache-2.0
-- Credit: @mrcoven94

/-!
# The planar case of Wannerer's Conjecture 1.8

Source: https://arxiv.org/abs/2504.16678

For each corner of the bounding rectangle, choose signs $s,v$ and maximize
$v y + t s x$ over the body for $t > 0$. Write $D(t)$ for the horizontal
distance of a maximizing point from the side in direction $s$.
Integrating first over horizontal position gives the missing corner area
$\frac12 \int_0^\infty D(t)^2\,dt$.

Width, height and the four distance functions therefore give a quadratic
formula for area. Maximizers add under Minkowski addition, and the form
is nonpositive on the hyperplane of zero width. Working with compact convex
sets throughout lets us apply the same formula to the intersection slices
in the three-factor product.
-/

open MeasureTheory Filter Set Topology OMA.S_arxiv_2504_16678
noncomputable section
namespace PlanarArea

/-! ## An integral for constrained minima -/

section

abbrev V := Space 2
abbrev ray := volume.restrict (Ioi (0 : ℝ))

/-- Integrating the slope of a minimum of affine functions recovers
the cost of imposing the constraint that the slope be zero. -/
lemma penalty {K : Set V} (hc : IsCompact K) (hne : K.Nonempty)
    (a d : V → ℝ) (ha : Continuous a) (hd : Continuous d)
    (ha0 : ∀ p ∈ K, 0 ≤ a p) (hd0 : ∀ p ∈ K, 0 ≤ d p)
    (hz : ∃ p ∈ K, a p = 0)
    (m : ℝ) (hm : ∃ p ∈ K, d p = 0 ∧ a p = m)
    (hmin : ∀ p ∈ K, d p = 0 → m ≤ a p)
    (f : ℝ → ℝ) (hf : ∀ t, 0 ≤ t → ∃ p ∈ K, d p = f t ∧
      ∀ q ∈ K, a p + t * d p ≤ a q + t * d q) :
    Integrable f ray ∧ (∫ t, f t ∂ray) = m := by
  choose p hp h using fun t : ℝ => hc.exists_isMinOn hne
    (f := fun q => a q + t * d q) (by fun_prop)
  let F := fun t => a (p t) + t * d (p t)
  have ub (t : ℝ) (q) (hq : q ∈ K) : F t ≤ a q + t * d q := h t hq
  obtain ⟨r, hr, hmax⟩ := hc.exists_isMaxOn hne hd.continuousOn
  have aux (t u : ℝ) : F t - F u ≤ d r * |t - u| := by
    have h₁ := mul_le_mul_of_nonneg_right (le_abs_self (t-u)) (hd0 _ (hp u))
    have h₂ := mul_le_mul_of_nonneg_left (show d (p u) ≤ d r from hmax (hp u))
      (abs_nonneg (t-u))
    have hh := ub t _ (hp u)
    unfold F at *
    linarith
  have hl : LipschitzWith ⟨d r, hd0 r hr⟩ F := by
    apply LipschitzWith.of_dist_le_mul
    intro t u
    rw [Real.dist_eq, Real.dist_eq, abs_sub_le_iff]
    exact ⟨aux t u, by rw [abs_sub_comm]; exact aux u t⟩
  obtain ⟨z, hzK, hz⟩ := hz
  have F0 : F 0 = 0 := le_antisymm (by simpa [hz] using ub 0 z hzK)
    (by simpa [F] using ha0 _ (hp 0))
  have eq (b : ℝ) (hb : 0 ≤ b) :
      IntegrableOn f (Ioc 0 b) ∧ (∫ t in Ioc 0 b, f t) = F b := by
    have hAC := (hl.lipschitzOnWith (s := uIcc 0 b)).absolutelyContinuousOnInterval
    have he : f =ᵐ[volume.restrict (Ioc 0 b)] deriv F := by
      filter_upwards [ae_restrict_of_ae hAC.ae_differentiableAt,
        ae_restrict_mem measurableSet_Ioc] with t ht ht'
      obtain ⟨q, hq, hdf, hqmin⟩ := hf t ht'.1.le
      have et : F t = a q + t * d q := le_antisymm (ub t q hq) (hqmin _ (hp t))
      have hloc : IsLocalMax (fun u => F u - u * d q) t := by
        apply Eventually.of_forall
        intro u
        change F u - u * d q ≤ F t - t * d q
        linarith [ub u q hq]
      have hder := (ht (by rw [uIcc_of_le hb]; exact Ioc_subset_Icc_self ht')).hasDerivAt
      have := hloc.hasDerivAt_eq_zero (hder.sub ((hasDerivAt_id' t).mul_const (d q)))
      linarith
    constructor
    · exact (hAC.intervalIntegrable_deriv.1).congr he.symm
    · rw [integral_congr_ae he, ← intervalIntegral.integral_of_le hb,
        hAC.integral_deriv_eq_sub, F0, sub_zero]
  have hlim : Tendsto F atTop (𝓝 m) := by
    obtain ⟨q, hq, hdq, haq⟩ := hm
    apply tendsto_order.mpr
    constructor
    · intro b hb
      let S := K ∩ {x | a x ≤ b}
      by_cases hs : S.Nonempty
      · obtain ⟨y, hy, hymin⟩ := (hc.inter_right (isClosed_le ha continuous_const)).exists_isMinOn
          hs hd.continuousOn
        have hy' : 0 < d y := (hd0 _ hy.1).lt_of_ne fun e =>
          hb.not_ge ((hmin y hy.1 e.symm).trans hy.2)
        filter_upwards [eventually_gt_atTop (b / d y), eventually_ge_atTop 0] with t ht ht0
        by_contra! hn
        have hpt : p t ∈ S := ⟨hp t, (le_add_of_nonneg_right
          (mul_nonneg ht0 (hd0 _ (hp t)))).trans hn⟩
        have := mul_le_mul_of_nonneg_left (show d y ≤ d (p t) from hymin hpt) ht0
        unfold F at hn
        linarith [(div_lt_iff₀ hy').mp ht, ha0 _ (hp t)]
      · filter_upwards [eventually_ge_atTop 0] with t ht
        exact lt_of_not_ge fun hn => hs ⟨p t, hp t, (le_add_of_nonneg_right
          (mul_nonneg ht (hd0 _ (hp t)))).trans hn⟩
    · intro b hb
      exact Eventually.of_forall fun t => lt_of_le_of_lt (by simpa [hdq, haq] using ub t q hq) hb
  have hcov : AECover ray atTop (fun b : ℝ => Ioc 0 b) := by
    refine ⟨?_, fun _ => measurableSet_Ioc⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    filter_upwards [eventually_ge_atTop t] with b hb using ⟨ht, hb⟩
  have hr' (b : ℝ) : ray.restrict (Ioc 0 b) = volume.restrict (Ioc 0 b) :=
    Measure.restrict_restrict_of_subset Ioc_subset_Ioi_self
  have hfi (b : ℝ) : IntegrableOn f (Ioc 0 b) ray := by
    rw [IntegrableOn, hr']
    rcases le_total 0 b with hb|hb
    · exact (eq b hb).1
    · simp [Ioc_eq_empty_of_le hb]
  have hn : ∀ᵐ t ∂ray, 0 ≤ f t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    obtain ⟨q, hq, he, -⟩ := hf t (le_of_lt ht)
    exact he ▸ hd0 q hq
  have ht : Tendsto (fun b => ∫ t in Ioc 0 b, f t ∂ray) atTop (𝓝 m) := by
    apply hlim.congr'
    filter_upwards [eventually_ge_atTop 0] with b hb
    rw [hr', (eq b hb).2]
  have hi := hcov.integrable_of_integral_tendsto_of_nonneg_ae m hfi hn ht
  exact ⟨hi, hcov.integral_eq_of_tendsto m hi ht⟩

end

/-! ## Supporting points and one-sided cuts -/

section

structure Body (K : Set V) : Prop where
  cp : IsCompact K
  cv : Convex ℝ K
  ne : K.Nonempty

def peak (K : Set V) (f : V → ℝ) := sSup (f '' K)

variable {K : Set V}

lemma attain (hc : IsCompact K) (hne : K.Nonempty) {f : V → ℝ} (hf : Continuous f) :
    (∃ p ∈ K, f p = peak K f) ∧ ∀ q ∈ K, f q ≤ peak K f := by
  obtain ⟨p, hp, h⟩ := hc.exists_isMaxOn hne hf.continuousOn
  have he : peak K f = f p := IsGreatest.csSup_eq ⟨mem_image_of_mem _ hp, by
    rintro _ ⟨q, hq, rfl⟩
    exact h hq⟩
  rw [he]
  exact ⟨⟨p, hp, rfl⟩, fun _ hq => h hq⟩

def edge (K : Set V) (s : ℝ) := peak K (fun p => s * p 0)
def roof (K : Set V) (v : ℝ) := peak K (fun p => v * p 1)
def width (K : Set V) := edge K 1 + edge K (-1)
def height (K : Set V) := roof K 1 + roof K (-1)
def base (K : Set V) := Icc (-edge K (-1)) (edge K 1)

lemma Body.ex (b : Body K) (s : ℝ) :
    (∃ p ∈ K, s * p 0 = edge K s) ∧ ∀ q ∈ K, s * q 0 ≤ edge K s :=
  attain b.cp b.ne (f := fun p => s * p 0) (by fun_prop)

lemma Body.ey (b : Body K) (v : ℝ) :
    (∃ p ∈ K, v * p 1 = roof K v) ∧ ∀ q ∈ K, v * q 1 ≤ roof K v :=
  attain b.cp b.ne (f := fun p => v * p 1) (by fun_prop)

lemma Body.mem (b : Body K) {p : V} (hp : p ∈ K) : p 0 ∈ base K :=
  ⟨by linarith [(b.ex (-1)).2 p hp], by linarith [(b.ex 1).2 p hp]⟩

lemma Body.bounds (b : Body K) : -edge K (-1) ≤ edge K 1 :=
  let ⟨_, hp⟩ := b.ne
  (b.mem hp).1.trans (b.mem hp).2

lemma Body.slice (b : Body K) {x : ℝ} (hx : x ∈ base K) :
    ∃ p ∈ K, p 0 = x := by
  obtain ⟨p, hp, he⟩ := (b.ex (-1)).1
  obtain ⟨q, hq, hf⟩ := (b.ex 1).1
  exact b.cv.isPreconnected.intermediate_value hp hq (continuous_apply 0).continuousOn
    (show x ∈ Icc (p 0) (q 0) from ⟨by linarith [hx.1], by linarith [hx.2]⟩)

/-- A maximizing point for each slope, with no tie-breaking requirement. -/
def Supports (K : Set V) (s v : ℝ) (X : ℝ → ℝ) :=
  ∀ t : ℝ, ∃ p ∈ K, p 0 = X t ∧
    ∀ q ∈ K, v * q 1 + t * (s * q 0) ≤ v * p 1 + t * (s * p 0)

lemma Body.trace (b : Body K) (s v : ℝ) : ∃ X, Supports K s v X := by
  choose p hp h using fun t : ℝ => b.cp.exists_isMaxOn b.ne
    (f := fun p => v * p 1 + t * (s * p 0)) (by fun_prop)
  exact ⟨fun t => p t 0, fun t => ⟨p t, hp t, rfl, fun _ hq => h t hq⟩⟩

lemma Supports.mono {s v : ℝ} {X : ℝ → ℝ} (h : Supports K s v X) :
    Monotone (fun t => s * X t) := by
  intro t u ht
  rcases ht.eq_or_lt with rfl|hlt
  · exact le_rfl
  obtain ⟨p, hp, he, hm⟩ := h t
  obtain ⟨q, hq, hf, hn⟩ := h u
  change s * X t ≤ s * X u
  rw [← he, ← hf]
  by_contra! hc
  linarith [hm q hq, hn p hp, mul_pos (sub_pos.mpr hlt) (sub_pos.mpr hc)]

lemma bridge (b : Body K) {p q : V} (hp : p ∈ K) (hq : q ∈ K)
    {s x : ℝ} (h : s * p 0 ≤ x) (h' : x ≤ s * q 0)
    (v t z : ℝ) (h₁ : z ≤ v * p 1 + t * (s * p 0))
    (h₂ : z ≤ v * q 1 + t * (s * q 0)) :
    ∃ r ∈ K, s * r 0 = x ∧ z ≤ v * r 1 + t * x := by
  obtain ⟨r, hr, he⟩ := (convex_segment (𝕜 := ℝ) p q).isPreconnected.intermediate_value
    (left_mem_segment ℝ p q) (right_mem_segment ℝ p q)
    (f := fun r => s * r 0) (by fun_prop) (show x ∈ Icc _ _ from ⟨h, h'⟩)
  refine ⟨r, b.cv.segment_subset hp hq hr, he, ?_⟩
  rw [← he]
  obtain ⟨a, c, ha, hc, hac, rfl⟩ := hr
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left h₁ ha, mul_le_mul_of_nonneg_left h₂ hc,
    congrArg (· * z) hac]

def cut (K : Set V) (s v x : ℝ) :=
  peak (K ∩ {p | s * x ≤ s * p 0}) (fun p => v * p 1)

lemma Body.side (b : Body K) {x : ℝ} (hx : x ∈ base K) (s v : ℝ) :
    (∃ p ∈ K, s * x ≤ s * p 0 ∧ v * p 1 = cut K s v x) ∧
    ∀ p ∈ K, s * x ≤ s * p 0 → v * p 1 ≤ cut K s v x := by
  obtain ⟨p, hp, he⟩ := b.slice hx
  obtain ⟨⟨q, hq, hf⟩, hm⟩ := attain (b.cp.inter_right
    (show IsClosed {r : V | s * x ≤ s * r 0} from isClosed_le continuous_const (by fun_prop)))
    ⟨p, hp, by simp [he]⟩ (f := fun p => v * p 1) (by fun_prop)
  exact ⟨⟨q, hq.1, hq.2, hf⟩, fun _ h h' => hm _ ⟨h, h'⟩⟩

def hinge (s : ℝ) (X : ℝ → ℝ) (x t : ℝ) := max (s * x - s * X t) 0

lemma side_integral (b : Body K) {s v x : ℝ} {X : ℝ → ℝ} (h : Supports K s v X)
    (hx : x ∈ base K) :
    Integrable (hinge s X x) ray ∧ (∫ t, hinge s X x t ∂ray) = roof K v - cut K s v x := by
  obtain ⟨⟨p, hp, hpx, he⟩, hub⟩ := b.side hx s v
  obtain ⟨z, hz, hze⟩ := (b.ey v).1
  refine penalty b.cp b.ne (fun q => roof K v - v * q 1)
    (fun q => max (s * x - s * q 0) 0) (by fun_prop) (by fun_prop)
    (fun q hq => sub_nonneg.mpr ((b.ey v).2 q hq)) (fun _ _ => le_max_right _ _)
    ⟨z, hz, sub_eq_zero.mpr hze.symm⟩ _ ⟨p, hp, max_eq_right (sub_nonpos.mpr hpx), by rw [he]⟩
    (fun q hq hd => sub_le_sub_left (hub q hq (sub_nonpos.mp
      ((le_max_left _ _).trans hd.le))) _) _ ?_
  intro t ht
  obtain ⟨r, hr, hrx, hm⟩ := h t
  unfold hinge
  rw [← hrx]
  rcases le_total (s * r 0) (s * x) with hle|hle
  · refine ⟨r, hr, rfl, fun q hq => ?_⟩
    rw [max_eq_left (sub_nonneg.mpr hle)]
    linarith [hm q hq, mul_le_mul_of_nonneg_left (le_max_left (s*x-s*q 0) 0) ht]
  · refine ⟨p, hp, by rw [max_eq_right (sub_nonpos.mpr hpx), max_eq_right (sub_nonpos.mpr hle)],
      fun q hq => ?_⟩
    rw [max_eq_right (sub_nonpos.mpr hpx), he]
    rcases le_total (s * x) (s * q 0) with hq'|hq'
    · rw [max_eq_right (sub_nonpos.mpr hq')]
      linarith [hub q hq hq']
    · obtain ⟨w, hw, hwx, hwv⟩ := bridge b hq hr hq' hle v t _ le_rfl (hm q hq)
      rw [max_eq_left (sub_nonneg.mpr hq')]
      linarith [hub w hw hwx.ge]

end

/-! ## The area missing from one corner -/

section

variable {K : Set V}

lemma triangle_integral {a b c s : ℝ} (hc : c ∈ Icc a b) (hs : s = 1 ∨ s = -1) :
    (∫ x in Icc a b, max (s*x - s*c) 0) =
      (if s = 1 then b - c else c - a)^2 / 2 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (hc.1.trans hc.2),
    ← intervalIntegral.integral_add_adjacent_intervals (b := c)
      (by exact Continuous.intervalIntegrable (by fun_prop) _ _)
      (by exact Continuous.intervalIntegrable (by fun_prop) _ _)]
  have h (l u : ℝ) : (∫ x in l..u, s*x - s*c) = s*((u^2-l^2)/2) - (u-l)*(s*c) := by
    rw [intervalIntegral.integral_sub (by exact Continuous.intervalIntegrable (by fun_prop) _ _)
      intervalIntegrable_const, intervalIntegral.integral_const_mul, integral_id,
      intervalIntegral.integral_const, smul_eq_mul]
  rcases hs with rfl|rfl
  · rw [intervalIntegral.integral_congr (g := fun _ => 0) (by
          intro x hx
          rw [uIcc_of_le hc.1] at hx
          exact max_eq_right (by linarith [hx.2])),
        intervalIntegral.integral_congr (g := fun x => 1*x-1*c) (a := c) (by
          intro x hx
          rw [uIcc_of_le hc.2] at hx
          exact max_eq_left (by linarith [hx.1])), h, if_pos rfl, intervalIntegral.integral_zero]
    ring
  · rw [intervalIntegral.integral_congr (g := fun x => -1*x- -1*c) (by
          intro x hx
          rw [uIcc_of_le hc.1] at hx
          exact max_eq_left (by linarith [hx.2])),
        intervalIntegral.integral_congr (g := fun _ => 0) (a := c) (by
          intro x hx
          rw [uIcc_of_le hc.2] at hx
          exact max_eq_right (by linarith [hx.1])), h, if_neg (by norm_num),
        intervalIntegral.integral_zero]
    ring

abbrev Hilb := Lp ℝ 2 ray
def loss (K : Set V) (s v x : ℝ) := roof K v - cut K s v x

/-- Swap slope and horizontal position to express the missing area at one
corner of the bounding box as half of a squared norm. -/
lemma corner (b : Body K) {s v : ℝ} {X : ℝ → ℝ} (h : Supports K s v X)
    (hs : s = 1 ∨ s = -1) (hv : v = 1 ∨ v = -1) :
    IntegrableOn (loss K s v) (base K) ∧
    ∃ D : Hilb, (∀ᵐ t ∂ray, D t = edge K s - s * X t) ∧
      (∫ x in base K, loss K s v x) = inner ℝ D D / 2 := by
  let μ := volume.restrict (base K)
  let f := Function.uncurry (hinge s X)
  have fm : StronglyMeasurable f := by
    exact (((measurable_const.mul measurable_fst).sub
      (h.mono.measurable.comp measurable_snd)).max measurable_const).stronglyMeasurable
  have hn (x t) : 0 ≤ f (x, t) := le_max_right _ _
  have hme : ∀ᵐ x ∂μ, x ∈ base K := ae_restrict_mem measurableSet_Icc
  have hi : Integrable f (μ.prod ray) := by
    apply (integrable_prod_iff fm.aestronglyMeasurable).mpr
    constructor
    · filter_upwards [hme] with x hx using (side_integral b h hx).1
    · have hconst : Integrable (fun _ : ℝ => height K) μ :=
        integrableOn_const (by unfold base; exact isCompact_Icc.measure_ne_top)
      refine hconst.mono' fm.norm.integral_prod_right'.aestronglyMeasurable ?_
      filter_upwards [hme] with x hx
      simp_rw [Real.norm_of_nonneg (hn x _)]
      rw [Real.norm_of_nonneg (integral_nonneg (hn x))]
      change (∫ t, hinge s X x t ∂ray) ≤ height K
      rw [(side_integral b h hx).2]
      obtain ⟨⟨p, hp, _, he⟩, _⟩ := b.side hx s v
      unfold height
      rcases hv with rfl|rfl
      · linarith [(b.ey (-1)).2 p hp]
      · linarith [(b.ey 1).2 p hp]
  have e : (fun x => ∫ t, f (x, t) ∂ray) =ᵐ[μ] loss K s v := by
    filter_upwards [hme] with x hx using (side_integral b h hx).2
  let d := fun t => edge K s - s * X t
  have eh (t) : (∫ x, f (x, t) ∂μ) = d t ^ 2 / 2 := by
    obtain ⟨p, hp, he, _⟩ := h t
    have hx : X t ∈ base K := he ▸ b.mem hp
    change (∫ x in base K, max (s*x-s*X t) 0) = (edge K s - s * X t)^2/2
    rw [base, triangle_integral hx hs]
    rcases hs with rfl|rfl <;> norm_num
    ring
  have hd : MemLp d 2 ray := by
    apply (memLp_two_iff_integrable_sq (measurable_const.sub h.mono.measurable).aestronglyMeasurable).mpr
    apply (hi.integral_prod_right.mul_const 2).congr
    exact Eventually.of_forall fun t => by dsimp only; rw [eh]; change d t ^ 2 / 2 * 2 = d t ^ 2; ring
  refine ⟨hi.integral_prod_left.congr e, hd.toLp d, hd.coeFn_toLp, ?_⟩
  change (∫ x, loss K s v x ∂μ) = _
  rw [integral_congr_ae e.symm]
  change (∫ x, ∫ t, hinge s X x t ∂ray ∂μ) = _
  rw [integral_integral_swap (f := hinge s X) hi]
  have heq : (fun t => ∫ x, hinge s X x t ∂μ) = fun t => d t ^ 2 / 2 := funext eh
  rw [heq, integral_div, L2.inner_def]
  congr 1
  apply integral_congr_ae
  filter_upwards [hd.coeFn_toLp] with t ht
  simp [ht, pow_two]

end

/-! ## Vertical sections and area -/

section

lemma fibers {α : Type} [MeasureSpace α] [TopologicalSpace α] [BorelSpace α]
    [SecondCountableTopology α] [T2Space α] [SigmaFinite (volume : Measure α)]
    [IsLocallyFiniteMeasure (volume : Measure (α × α))]
    {S : Set (α × α)} (hc : IsCompact S) :
    Integrable (fun x => volume.real (Prod.mk x ⁻¹' S)) ∧
    (∫ x, volume.real (Prod.mk x ⁻¹' S)) = volume.real (MeasurableEquiv.finTwoArrow ⁻¹' S) := by
  have h : Integrable (S.indicator (1 : α × α → ℝ)) (volume.prod volume) :=
    (integrableOn_const hc.measure_ne_top).integrable_indicator hc.measurableSet
  have e : (fun x => volume.real (Prod.mk x ⁻¹' S)) =
      (fun x => ∫ y, S.indicator (1 : α × α → ℝ) (x, y)) := by
    funext x
    rw [← integral_indicator_one (s := Prod.mk x ⁻¹' S) (hc.measurableSet.preimage (measurable_const.prodMk measurable_id))]
    apply integral_congr_ae
    exact Eventually.of_forall fun y => by simp [Set.indicator]; split_ifs <;> first | rfl | contradiction
  rw [e, (volume_preserving_finTwoArrow α).measureReal_preimage hc.measurableSet.nullMeasurableSet]
  exact ⟨h.integral_prod_left, (integral_prod _ h).symm.trans (integral_indicator_one hc.measurableSet)⟩

variable {K : Set V}
def level (K : Set V) (v x : ℝ) := roof K v - loss K 1 v x - loss K (-1) v x

lemma Body.vert (b : Body K) {x : ℝ} (hx : x ∈ base K) (v : ℝ) :
    (∃ p ∈ K, p 0 = x ∧ v * p 1 = level K v x) ∧
    ∀ p ∈ K, p 0 = x → v * p 1 ≤ level K v x := by
  obtain ⟨⟨p, hp, hpx, hep⟩, lp⟩ := b.side hx (-1) v
  obtain ⟨⟨q, hq, hqx, heq⟩, lq⟩ := b.side hx 1 v
  have eq : max (v*p 1) (v*q 1) = roof K v := by
    obtain ⟨z, hz, hez⟩ := (b.ey v).1
    refine le_antisymm (max_le ((b.ey v).2 p hp) ((b.ey v).2 q hq)) ?_
    rcases le_total (z 0) x with h|h
    · exact le_max_of_le_left (by linarith [lp z hz (by linarith)])
    · exact le_max_of_le_right (by linarith [lq z hz (by linarith)])
  have el : level K v x = min (v*p 1) (v*q 1) := by
    unfold level loss
    linarith [min_add_max (v*p 1) (v*q 1)]
  rw [el]
  have aux (r : V) (hr : r ∈ K) (er : r 0 = x) : v * r 1 ≤ min (v*p 1) (v*q 1) :=
    le_min ((lp r hr (by rw [er])).trans_eq hep.symm)
      ((lq r hr (by rw [er])).trans_eq heq.symm)
  obtain ⟨r, hr, er, le⟩ := bridge b hp hq (s := 1) (x := x) (by linarith) (by linarith) v 0
    (min (v*p 1) (v*q 1)) (by simp) (by simp)
  have he : r 0 = x := by linarith
  exact ⟨⟨r, hr, he, le_antisymm (aux _ hr he) (by linarith)⟩, aux⟩

abbrev area (K : Set V) := volume.real K

lemma sliced (b : Body K) :
    area K = ∫ x in base K, level K 1 x + level K (-1) x := by
  let S := (fun p : V => (p 0, p 1)) '' K
  have hc : IsCompact S := b.cp.image (by fun_prop)
  have em (x y : ℝ) : (x, y) ∈ S ↔ ∃ p ∈ K, p 0 = x ∧ p 1 = y := by simp [S]
  have e : MeasurableEquiv.finTwoArrow ⁻¹' S = K := by
    ext p
    change (p 0, p 1) ∈ S ↔ _
    rw [em]
    constructor
    · rintro ⟨q, hq, e₁, e₂⟩
      rwa [show p = q by funext i; fin_cases i <;> simp [e₁, e₂]]
    · exact fun h => ⟨p, h, rfl, rfl⟩
  have hf := (fibers hc).2
  rw [e] at hf
  rw [area, ← hf, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := base K) (by
    intro x hx
    have he : Prod.mk x ⁻¹' S = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro y hy
      obtain ⟨p, hp, hpx, _⟩ := (em x y).mp hy
      exact hx (hpx ▸ b.mem hp)
    rw [he, measureReal_empty])]
  apply setIntegral_congr_fun measurableSet_Icc
  intro x hx
  obtain ⟨⟨p, hp, ep, yp⟩, lp⟩ := b.vert hx (-1)
  obtain ⟨⟨q, hq, eq, yq⟩, lq⟩ := b.vert hx 1
  have hs : Prod.mk x ⁻¹' S = Icc (p 1) (q 1) := by
    ext y
    change (x, y) ∈ S ↔ _
    rw [em]
    constructor
    · rintro ⟨z, hz, hx', rfl⟩
      exact ⟨by linarith [lp _ hz hx'], by linarith [lq _ hz hx']⟩
    · intro hy
      obtain ⟨r, hr, er⟩ := (convex_segment (𝕜 := ℝ) p q).isPreconnected.intermediate_value
        (left_mem_segment ℝ p q) (right_mem_segment ℝ p q)
        (continuous_apply 1).continuousOn hy
      refine ⟨r, b.cv.segment_subset hp hq hr, ?_, er⟩
      obtain ⟨a, c, _, _, hac, rfl⟩ := hr
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ep, eq, ← add_mul, hac, one_mul]
  dsimp only
  rw [hs, Real.volume_real_Icc, max_eq_left (by linarith [lp _ hq eq])]
  linarith

end

/-! ## Coordinates for the mixed-area form -/

section

abbrev J := Bool × Bool
def sg (i : Bool) : ℝ := if i then 1 else -1
lemma sign_ok (i : Bool) : sg i = 1 ∨ sg i = -1 := by cases i <;> simp [sg]

abbrev Coord := ℝ × ℝ × (J → Hilb)
def form (u v : Coord) :=
  u.1 * v.2.1 + u.2.1 * v.1 - ∑ i, inner ℝ (u.2.2 i) (v.2.2 i)

def Models (K : Set V) (u : Coord) :=
  u.1 = width K ∧ u.2.1 = height K ∧
    ∀ i : J, ∃ X, Supports K (sg i.1) (sg i.2) X ∧
      ∀ᵐ t ∂ray, u.2.2 i t = edge K (sg i.1) - sg i.1 * X t

variable {K : Set V}

lemma Body.model (b : Body K) : ∃ u, Models K u := by
  have h (i : J) : ∃ D : Hilb, ∃ X, Supports K (sg i.1) (sg i.2) X ∧
      ∀ᵐ t ∂ray, D t = edge K (sg i.1) - sg i.1 * X t := by
    obtain ⟨X, hX⟩ := b.trace (sg i.1) (sg i.2)
    obtain ⟨D, hD, _⟩ := (corner b hX (sign_ok _) (sign_ok _)).2
    exact ⟨D, X, hX, hD⟩
  choose D hd using h
  exact ⟨(width K, height K, D), rfl, rfl, hd⟩

open scoped Classical in
def coords (K : Set V) : Coord := if h : Body K then h.model.choose else 0

lemma Body.models (b : Body K) : Models K (coords K) := by
  rw [coords, dif_pos b]
  exact b.model.choose_spec

lemma area_form (b : Body K) {u} (hu : Models K u) : form u u = 2 * area K := by
  have side (i : J) :
      IntegrableOn (loss K (sg i.1) (sg i.2)) (base K) ∧
      (∫ x in base K, loss K (sg i.1) (sg i.2) x) = inner ℝ (u.2.2 i) (u.2.2 i) / 2 := by
    obtain ⟨X, hX, he⟩ := hu.2.2 i
    obtain ⟨hi, D, hD, hd⟩ := corner b hX (sign_ok _) (sign_ok _)
    rw [show u.2.2 i = D from Lp.ext (by filter_upwards [he, hD] with t ht ht' using ht.trans ht'.symm)]
    exact ⟨hi, hd⟩
  have row (j : Bool) : IntegrableOn (level K (sg j)) (base K) ∧
      (∫ x in base K, level K (sg j) x) = width K * roof K (sg j) -
      inner ℝ (u.2.2 (true, j)) (u.2.2 (true, j)) / 2 -
      inner ℝ (u.2.2 (false, j)) (u.2.2 (false, j)) / 2 := by
    have hc : IntegrableOn (fun _ => roof K (sg j)) (base K) :=
      integrableOn_const isCompact_Icc.measure_ne_top
    obtain ⟨h₁, e₁⟩ := side (true, j)
    obtain ⟨h₂, e₂⟩ := side (false, j)
    change (∫ x in base K, loss K 1 (sg j) x) = _ at e₁
    change (∫ x in base K, loss K (-1) (sg j) x) = _ at e₂
    change IntegrableOn (loss K 1 (sg j)) _ at h₁
    change IntegrableOn (loss K (-1) (sg j)) _ at h₂
    refine ⟨(hc.sub h₁).sub h₂, ?_⟩
    unfold level
    rw [integral_sub (f := fun x => roof K (sg j) - loss K 1 (sg j) x) (hc.sub h₁) h₂, integral_sub hc h₁, e₁, e₂, setIntegral_const,
      base, Real.volume_real_Icc, max_eq_left (sub_nonneg.mpr b.bounds), smul_eq_mul, width]
    ring
  obtain ⟨ht, et⟩ := row true
  obtain ⟨hf, ef⟩ := row false
  change (∫ x in base K, level K 1 x) = _ at et
  change (∫ x in base K, level K (-1) x) = _ at ef
  change IntegrableOn (level K 1) _ at ht
  change IntegrableOn (level K (-1)) _ at hf
  rw [sliced b, integral_add ht hf, et, ef, form, hu.1, hu.2.1, height, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, sg, if_true, Bool.false_eq_true, if_false]
  ring

lemma sym (x y : Coord) : form x y = form y x := by
  unfold form
  rw [show (∑ i, inner ℝ (x.2.2 i) (y.2.2 i)) = ∑ i, inner ℝ (y.2.2 i) (x.2.2 i)
      from Finset.sum_congr rfl fun _ _ => real_inner_comm _ _]
  ring

@[simp] lemma fzero (x : Coord) : form 0 x = 0 := by simp [form]

lemma fadd (x y z : Coord) : form (x + y) z = form x z + form y z := by
  simp only [form, Prod.fst_add, Prod.snd_add, Pi.add_apply, inner_add_left, Finset.sum_add_distrib]
  ring

lemma fscale (a : ℝ) (x y : Coord) : form (a • x) y = a * form x y := by
  simp only [form, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
    real_inner_smul_left, ← Finset.mul_sum]
  ring

end

/-! ## Minkowski combinations and reflection -/

section

open scoped Pointwise

variable {K L : Set V} {a c : ℝ}

lemma Body.flip (h : Body K) : Body (-K) := ⟨h.cp.neg, h.cv.neg, h.ne.neg⟩

lemma Body.scale (h : Body K) (a : ℝ) : Body (a • K) :=
  ⟨h.cp.smul a, h.cv.smul a, h.ne.smul_set⟩

lemma Body.plus (h : Body K) (g : Body L) : Body (K + L) :=
  ⟨h.cp.add g.cp, h.cv.add g.cv, h.ne.add g.ne⟩

lemma peak_mix (h : Body K) (g : Body L) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (s : ℝ) (j : Fin 2) :
    peak (a • K + c • L) (fun p => s * p j) =
    a * peak K (fun p => s * p j) + c * peak L (fun p => s * p j) := by
  let f : V → ℝ := fun p => s * p j
  have hf : Continuous f := by unfold f; fun_prop
  obtain ⟨⟨p, hp, ep⟩, lp⟩ := attain h.cp h.ne hf
  obtain ⟨⟨q, hq, eq⟩, lq⟩ := attain g.cp g.ne hf
  have b := (h.scale a).plus (g.scale c)
  obtain ⟨⟨r, hr, er⟩, lr⟩ := attain b.cp b.ne hf
  have add (x y : V) : f (a • x + c • y) = a * f x + c * f y := by
    simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  change peak _ f = a * peak K f + c * peak L f
  apply le_antisymm
  · rw [← er]
    obtain ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩ := hr
    rw [add]
    exact add_le_add (mul_le_mul_of_nonneg_left (lp x hx) ha)
      (mul_le_mul_of_nonneg_left (lq y hy) hc)
  · rw [← ep, ← eq, ← add]
    exact lr _ ⟨_, ⟨_, hp, rfl⟩, _, ⟨_, hq, rfl⟩, rfl⟩

lemma mix (h : Body K) (g : Body L) (ha : 0 ≤ a) (hc : 0 ≤ c) :
    Models (a • K + c • L) (a • coords K + c • coords L) := by
  have e (s) : edge (a • K + c • L) s = a * edge K s + c * edge L s :=
    peak_mix h g ha hc s 0
  have r (v) : roof (a • K + c • L) v = a * roof K v + c * roof L v :=
    peak_mix h g ha hc v 1
  refine ⟨?_, ?_, ?_⟩
  · change a * (coords K).1 + c * (coords L).1 = _
    rw [h.models.1, g.models.1, width, width, width, e, e]
    ring
  · change a * (coords K).2.1 + c * (coords L).2.1 = _
    rw [h.models.2.1, g.models.2.1, height, height, height, r, r]
    ring
  intro i
  obtain ⟨X, hX, ex⟩ := h.models.2.2 i
  obtain ⟨Y, hY, ey⟩ := g.models.2.2 i
  refine ⟨fun t => a * X t + c * Y t, ?_, ?_⟩
  · intro t
    obtain ⟨p, hp, ep, lp⟩ := hX t
    obtain ⟨q, hq, eq, lq⟩ := hY t
    refine ⟨a • p + c • q, ⟨_, ⟨_, hp, rfl⟩, _, ⟨_, hq, rfl⟩, rfl⟩, by simp [ep, eq], ?_⟩
    rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_left (lp x hx) ha, mul_le_mul_of_nonneg_left (lq y hy) hc]
  · let U := (coords K).2.2 i
    let W := (coords L).2.2 i
    filter_upwards [ex, ey, Lp.coeFn_add (a • U) (c • W), Lp.coeFn_smul a U,
      Lp.coeFn_smul c W] with t hx hy hadd hU hW
    change U t = _ at hx
    change W t = _ at hy
    change (a • U + c • W : Hilb) t = _
    rw [hadd, Pi.add_apply, hU, hW, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      hx, hy, e]
    ring

lemma expand (a c : ℝ) (x y : Coord) :
    form (a • x + c • y) (a • x + c • y) =
    a^2 * form x x + 2*a*c * form x y + c^2 * form y y := by
  rw [fadd, fscale, fscale, sym x, sym y (a • x + c • y), fadd, fadd, fscale, fscale,
    fscale, fscale, sym y x]
  ring

lemma mixed_area (h : Body K) (g : Body L) (ha : 0 ≤ a) (hc : 0 ≤ c) :
    area (a • K + c • L) = a^2 * area K + a*c * form (coords K) (coords L) + c^2 * area L := by
  have eq := area_form ((h.scale a).plus (g.scale c)) (mix h g ha hc)
  rw [expand, area_form h h.models, area_form g g.models] at eq
  linarith

lemma area_neg (h : IsCompact K) : area (-K) = area K :=
  (Measure.measurePreserving_neg volume).measureReal_preimage h.measurableSet.nullMeasurableSet

lemma form_neg (h : Body K) (g : Body L) :
    form (coords (-K)) (coords (-L)) = form (coords K) (coords L) := by
  have hn : -K + -L = -(K + L) := by
    ext z
    rw [Set.mem_neg, Set.mem_add, Set.mem_add]
    constructor
    · rintro ⟨x, hx, y, hy, rfl⟩
      exact ⟨-x, hx, -y, hy, by abel⟩
    · rintro ⟨x, hx, y, hy, hz⟩
      exact ⟨-x, by simpa using hx, -y, by simpa using hy, by rw [← neg_add, hz, neg_neg]⟩
  have e := mixed_area h.flip g.flip zero_le_one zero_le_one
  have f := mixed_area h g zero_le_one zero_le_one
  rw [one_smul, one_smul, hn, area_neg (h.plus g).cp, area_neg h.cp, area_neg g.cp] at e
  rw [one_smul, one_smul] at f
  linarith

end

/-! ## The three interpolation samples -/

section

open scoped Pointwise
abbrev T := Fin 3
def sample (i : T) : ℝ := ((i.val+1 : ℕ) : ℝ)
lemma sample_pos (i : T) : 0 < sample i := by unfold sample; positivity
def wt (d : ℕ) (i : T) := projectionWeight 2 d (i.val+1)

lemma weights (i : T) :
    wt 0 i = ![3, -3, 1] i ∧ wt 1 i = ![-5/2, 4, -3/2] i ∧ wt 2 i = ![1/2, -1, 1/2] i := by
  have e₁ : (Finset.Icc 1 (2+1)).erase 1 = ({2, 3} : Finset ℕ) := by decide
  have e₂ : (Finset.Icc 1 (2+1)).erase 2 = ({1, 3} : Finset ℕ) := by decide
  have e₃ : (Finset.Icc 1 (2+1)).erase 3 = ({1, 2} : Finset ℕ) := by decide
  have aux (a b c d : ℝ) :
      let p := (Polynomial.X - Polynomial.C a) * Polynomial.C b *
        ((Polynomial.X - Polynomial.C c) * Polynomial.C d)
      p.coeff 0 = a*b*c*d ∧ p.coeff 1 = -(a+c)*b*d ∧ p.coeff 2 = b*d := by
    dsimp only
    rw [← mul_assoc]
    refine ⟨by simp, ?_, ?_⟩
    · rw [Polynomial.coeff_mul_C, Polynomial.coeff_mul_X_sub_C (a := 0)]
      simp [Polynomial.coeff_mul_C, Polynomial.coeff_sub]
      left
      ring
    · rw [Polynomial.coeff_mul_C, Polynomial.coeff_mul_X_sub_C (a := 1)]
      simp [Polynomial.coeff_mul_C, Polynomial.coeff_sub, Polynomial.coeff_X]
  fin_cases i <;>
    simp only [wt, projectionWeight, Fin.reduceFinMk, Nat.reduceAdd,
      e₁, e₂, e₃, Finset.prod_insert (by decide : 2 ∉ ({3} : Finset ℕ)),
      Finset.prod_insert (by decide : 1 ∉ ({3} : Finset ℕ)),
      Finset.prod_insert (by decide : 1 ∉ ({2} : Finset ℕ)), Finset.prod_singleton,
      (aux _ _ _ _).1, (aux _ _ _ _).2.1, (aux _ _ _ _).2.2] <;> norm_num [Matrix.cons_val_two]

lemma extract (A B C : ℝ) :
    (∑ i : T, wt 2 i * (A + sample i * B + (sample i)^2 * C)) = C := by
  simp only [Fin.sum_univ_three, (weights _).2.2]
  norm_num [sample, Matrix.cons_val_two]
  ring

def probe (l : List (Factor 2)) (F : List (Set V) → ℝ) :=
  ∑ t : Fin l.length → T,
    (∏ i : Fin l.length, wt (l.get i).1 (t i)) *
      F (List.ofFn fun i => sample (t i) • (l.get i).2)

lemma step (d : ℕ) (K : Set V) (l : List (Factor 2)) (F : List (Set V) → ℝ) :
    probe ((d, K)::l) F =
    ∑ i : T, wt d i * probe l (fun r => F ((sample i • K)::r)) := by
  unfold probe
  erw [← (Fin.consEquiv (fun _ : Fin (l.length+1) => T)).sum_comp, Fintype.sum_prod_type]
  simp only [List.length_cons, Fin.consEquiv_apply, Fin.prod_univ_succ, List.ofFn_succ,
    Fin.cons_zero, Fin.cons_succ, List.get_cons_zero, Finset.mul_sum, mul_assoc]
  rfl

lemma stop (F : List (Set V) → ℝ) : probe [] F = F [] := by simp [probe]

open scoped Classical in
lemma scalar_one (Q : Set V) :
    scalarProduct [(0, Q)] = if Q.Nonempty then 1 else 0 := by
  classical
  change probe [(0, Q)] relativeTranslationVolume = _
  rw [step]
  have aux (i : T) : relativeTranslationVolume [sample i • Q] =
      if Q.Nonempty then 1 else 0 := by
    rw [relativeTranslationVolume]
    split_ifs with h
    · have e : {z : Fin ([] : List (Set V)).length → V |
          ∃ x ∈ sample i • Q, ∀ j, x - z j ∈ ([] : List (Set V)).get j} = univ := by
        ext z
        simp
        exact h.smul_set
      rw [e]
      simp [volume_pi]
    · rw [not_nonempty_iff_eq_empty.mp h]
      simp
  simp only [stop, aux, Fin.sum_univ_three, (weights _).1]
  split_ifs <;> norm_num [Matrix.cons_val_two]

end

/-! ## Volumes of relative translations -/

section

open scoped Pointwise
def Nice (K : Set V) := IsCompact K ∧ Convex ℝ K

lemma nice (P : Polytope 2) : Nice P.val := by
  obtain ⟨s, hs⟩ := P.property
  rw [← hs]
  exact ⟨s.finite_toSet.isCompact_convexHull ℝ, convex_convexHull _ _⟩

variable {K L Q : Set V}
lemma Nice.neg (h : Nice K) : Nice (-K) := ⟨h.1.neg, h.2.neg⟩
lemma Nice.scale (h : Nice K) (a : ℝ) : Nice (a • K) := ⟨h.1.smul a, h.2.smul a⟩
lemma coord_empty : coords ∅ = 0 := by
  rw [coords, dif_neg (fun h => Set.not_nonempty_empty h.ne)]

lemma diff_eq (K L : Set V) : K - L = K + -L := by
  ext z
  rw [Set.mem_sub, Set.mem_add]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨x, hx, -y, by simpa using hy, (sub_eq_add_neg _ _).symm⟩
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨x, hx, -y, hy, by simp⟩

lemma diff_mem (z : V) : z ∈ K - L ↔ ∃ x ∈ K, x - z ∈ L := by
  rw [Set.mem_sub]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨x, hx, by simpa using hy⟩
  · rintro ⟨x, hx, hy⟩
    exact ⟨x, hx, x-z, hy, by abel⟩

lemma compact_sub (h : Nice K) (g : Nice L) : IsCompact (K-L) := by
  rw [diff_eq]
  exact h.1.add g.1.neg

lemma two (h : Nice K) (g : Nice L) :
    relativeTranslationVolume [K, L] = area (K-L) := by
  rw [relativeTranslationVolume]
  have e : {z : Fin ([L] : List (Set V)).length → V |
      ∃ x ∈ K, ∀ i, x - z i ∈ ([L] : List (Set V)).get i} =
      MeasurableEquiv.funUnique (Fin 1) V ⁻¹' (K-L) := by
    ext z
    rw [mem_preimage, diff_mem]
    change (∃ x ∈ K, ∀ i : Fin 1, x - z i ∈ ([L] : List (Set V)).get i) ↔ _
    simp only [Fin.forall_fin_one]
    rfl
  rw [e]
  exact (volume_preserving_funUnique (Fin 1) V).measureReal_preimage
    (compact_sub h g).measurableSet.nullMeasurableSet

lemma scalar_two (h : Nice K) (g : Nice L) :
    scalarProduct [(1, K), (1, L)] = form (coords K) (coords (-L)) := by
  change probe [(1, K), (1, L)] relativeTranslationVolume = _
  simp only [step, stop, two (h.scale _) (g.scale _)]
  rcases K.eq_empty_or_nonempty with rfl|hk
  · simp [area, coord_empty]
  rcases L.eq_empty_or_nonempty with rfl|hl
  · simp [area, coord_empty, sym (coords K) 0]
  have b : Body K := ⟨h.1, h.2, hk⟩
  have d : Body L := ⟨g.1, g.2, hl⟩
  have aux (i j : T) :
      area (sample i • K - sample j • L) =
        sample i ^ 2 * area K + sample i * sample j * form (coords K) (coords (-L)) +
        sample j ^ 2 * area (-L) := by
    rw [diff_eq, ← Set.smul_set_neg]
    exact mixed_area b d.flip (sample_pos _).le (sample_pos _).le
  simp only [aux, Fin.sum_univ_three, (weights _).2.1]
  norm_num [sample, Matrix.cons_val_two]
  ring

lemma scalar_reflect (h : Nice K) (g : Nice L) :
    scalarProduct [(1, -K), (1, L)] = form (coords K) (coords L) := by
  rw [scalar_two h.neg g]
  rcases K.eq_empty_or_nonempty with rfl|hk
  · simp [coord_empty]
  rcases L.eq_empty_or_nonempty with rfl|hl
  · simp [coord_empty, sym _ 0]
  exact form_neg ⟨h.1, h.2, hk⟩ ⟨g.1, g.2, hl⟩

def sectionAt (K L : Set V) (z : V) := K ∩ {x | x - z ∈ L}

lemma sections (h : Nice K) (g : Nice L) (z : V) : Nice (sectionAt K L z) := by
  refine ⟨h.1.inter_right (g.1.isClosed.preimage (continuous_id.sub continuous_const)),
    h.2.inter ?_⟩
  intro x hx y hy a c ha hc he
  change a • x + c • y - z ∈ L
  rw [show a • x + c • y - z = a • (x-z) + c • (y-z) by
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, he, one_smul]]
  exact g.2 hx hy ha hc he

lemma three (h : Nice K) (g : Nice L) (q : Nice Q) :
    Integrable (fun z => area (sectionAt K L z - Q)) ∧
    (∫ z, area (sectionAt K L z - Q)) = relativeTranslationVolume [K, L, Q] := by
  let S := (fun p : V × V × V => (p.1 - p.2.1, p.1 - p.2.2)) '' (K ×ˢ L ×ˢ Q)
  have hc : IsCompact S := (h.1.prod (g.1.prod q.1)).image (by fun_prop)
  have e (z w) : (z, w) ∈ S ↔ ∃ x ∈ K, x-z ∈ L ∧ x-w ∈ Q := by
    constructor
    · rintro ⟨⟨x, y, u⟩, ⟨hx, hy, hu⟩, he⟩
      change (x-y, x-u) = (z, w) at he
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact ⟨x, hx, by simpa using hy, by simpa using hu⟩
    · rintro ⟨x, hx, hy, hu⟩
      exact ⟨(x, x-z, x-w), ⟨hx, hy, hu⟩, by simp⟩
  have es (z) : Prod.mk z ⁻¹' S = sectionAt K L z - Q := by
    ext w
    rw [mem_preimage, e, diff_mem]
    simp only [sectionAt, mem_inter_iff, mem_ofPred_eq, and_assoc]
  have hs := fibers hc
  simp_rw [es] at hs
  refine ⟨hs.1, hs.2.trans ?_⟩
  rw [relativeTranslationVolume]
  apply congrArg (fun A : Set (Fin 2 → V) => volume.real A)
  ext z
  change (z 0, z 1) ∈ S ↔ ∃ x ∈ K, ∀ i : Fin 2, x - z i ∈ ([L, Q] : List (Set V)).get i
  rw [e]
  simp [Fin.forall_fin_two]

end

/-! ## Projection in the third variable -/

section

open scoped Pointwise
variable {K L Q : Set V}

lemma projected_slice (h : Nice K) (g : Nice L) (q : Body Q) (z : V) :
    (∑ i : T, wt 2 i * area (sectionAt K L z - sample i • Q)) =
    (K-L).indicator (fun _ => area Q) z := by
  by_cases hz : z ∈ K - L
  · rw [indicator_of_mem hz]
    obtain ⟨x, hx, hy⟩ := (diff_mem _).mp hz
    have b : Body (sectionAt K L z) :=
      ⟨(sections h g z).1, (sections h g z).2, x, hx, hy⟩
    have e (i : T) : area (sectionAt K L z - sample i • Q) =
        area (sectionAt K L z) + sample i * form (coords (sectionAt K L z)) (coords (-Q)) +
          sample i ^ 2 * area Q := by
      have he := mixed_area b q.flip zero_le_one (sample_pos i).le
      rw [one_smul, Set.smul_set_neg, area_neg q.cp] at he
      rw [diff_eq, he]
      ring
    simp only [e, extract]
  · rw [indicator_of_notMem hz]
    have he : sectionAt K L z = ∅ := Set.eq_empty_of_forall_notMem fun x hx =>
      hz ((diff_mem _).mpr ⟨x, hx.1, hx.2⟩)
    simp [he, area]

lemma projected_three (h : Nice K) (g : Nice L) (q : Body Q) :
    (∑ i : T, wt 2 i * relativeTranslationVolume [K, L, sample i • Q]) =
    relativeTranslationVolume [K, L] * area Q := by
  let f := fun (i : T) z => wt 2 i * area (sectionAt K L z - sample i • Q)
  have hf (i : T) := three h g (Nice.scale (K := Q) ⟨q.cp, q.cv⟩ (sample i))
  have he (i : T) : wt 2 i * relativeTranslationVolume [K, L, sample i • Q] =
      ∫ z, f i z := by rw [← (hf i).2, ← integral_const_mul]
  simp_rw [he]
  rw [← integral_finsetSum _ (fun i _ => (hf i).1.const_mul (wt 2 i)), two h g]
  have eq : (fun z => ∑ i, f i z) = (K-L).indicator (fun _ => area Q) :=
    funext (projected_slice h g q)
  rw [eq, integral_indicator_const _ (compact_sub h g).measurableSet, smul_eq_mul]

lemma scalar_three (h : Nice K) (g : Nice L) (q : Body Q) :
    scalarProduct [(1, K), (1, L), (2, Q)] = form (coords K) (coords (-L)) * area Q := by
  rw [← scalar_two h g]
  change probe [(1, K), (1, L), (2, Q)] relativeTranslationVolume =
    probe [(1, K), (1, L)] relativeTranslationVolume * area Q
  simp only [step, stop, projected_three (h.scale _) (g.scale _) q, Finset.sum_mul, mul_assoc]

end

/-! ## Full dimension of the cone representatives -/

section

open scoped Pointwise
lemma annihilate {S : Set V} {u : V} {a : ℝ} (he : ∀ p ∈ S, dot u p = a)
    {w : V} (hw : w ∈ vectorSpan ℝ S) : u ⬝ᵥ w = 0 := by
  unfold vectorSpan at hw
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨p, hp, q, hq, rfl⟩ := Set.mem_vsub.mp hx
    change u ⬝ᵥ (p-q) = 0
    rw [dotProduct_sub]
    exact sub_eq_zero.mpr ((he p hp).trans (he q hq).symm)
  | zero => simp
  | add _ _ _ _ h g => rw [dotProduct_add, h, g, add_zero]
  | smul _ _ _ h => rw [dotProduct_smul, h, smul_zero]

lemma cone_pos {E : Lines 2} (hs : spanningLines E) (hn : 2 < E.card)
    {P : Polytope 2} (h : coneRepresentative E P) :
    Body P.val ∧ 0 < area P.val := by
  obtain ⟨L, hL⟩ := Finset.card_pos.mp (show 0 < E.card by omega)
  obtain ⟨u, _, _, a, _, ⟨p, hp, _⟩, hd⟩ := h.2.2 L hL
  have b : Body P.val := ⟨(nice P).1, (nice P).2, p, hp⟩
  have full : vectorSpan ℝ P.val = ⊤ := by
    by_contra hne
    have lt := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hne)
    rw [finrank_top, Module.finrank_fin_fun] at lt
    have small : Module.finrank ℝ (vectorSpan ℝ P.val) ≤ 1 := by omega
    rw [direction_affineSpan] at hd
    have hnot : vectorSpan ℝ P.val ≠ ⊥ := by
      intro he
      have le := vectorSpan_mono ℝ (show {x ∈ P.val | dot u x = a} ⊆ P.val from
        fun _ hx => hx.1)
      rw [he] at le
      rw [bot_unique le] at hd
      simp at hd
    obtain ⟨w, hw, hwn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hnot
    have perp (M) (hM : M ∈ E) (x : V) (hx : x ∈ M) : x ⬝ᵥ w = 0 := by
      obtain ⟨v, hv, hvn, c, _, _, hdim⟩ := h.2.2 M hM
      rw [direction_affineSpan] at hdim
      have he : vectorSpan ℝ {y ∈ P.val | dot v y = c} = vectorSpan ℝ P.val :=
        Submodule.eq_of_le_of_finrank_le (vectorSpan_mono ℝ fun _ hy => hy.1)
          (by rw [hdim]; exact small)
      have hvw : v ⬝ᵥ w = 0 :=
        annihilate (S := {y ∈ P.val | dot v y = c}) (a := c)
          (fun _ hy => hy.2) (by rw [he]; exact hw)
      have hspan : Submodule.span ℝ {v} = M :=
        Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem v M).mpr hv)
          (by rw [hs.1 M hM, finrank_span_singleton hvn])
      rw [← hspan, Submodule.mem_span_singleton] at hx
      obtain ⟨r, rfl⟩ := hx
      rw [smul_dotProduct, hvw, smul_zero]
    apply hwn
    apply dotProduct_self_eq_zero.mp
    have hmem : w ∈ Submodule.span ℝ {x : V | ∃ M ∈ E, x ∈ M} := by
      rw [hs.2]; trivial
    suffices ∀ x ∈ Submodule.span ℝ {x : V | ∃ M ∈ E, x ∈ M}, x ⬝ᵥ w = 0 from this w hmem
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy => obtain ⟨M, hM, hy⟩ := hy; exact perp M hM y hy
    | zero => simp
    | add _ _ _ _ h g => rw [add_dotProduct, h, g, add_zero]
    | smul _ _ _ h => rw [smul_dotProduct, h, smul_zero]
  have hi : (interior P.val).Nonempty := by
    rw [b.cv.interior_nonempty_iff_affineSpan_eq_top,
      ← AffineSubspace.direction_eq_top_iff_of_nonempty
        (show (↑(affineSpan ℝ P.val) : Set V).Nonempty from ⟨p, subset_affineSpan ℝ _ hp⟩),
      direction_affineSpan, full]
  exact ⟨b, ENNReal.toReal_pos ((isOpen_interior.measure_pos volume hi).trans_le
    (measure_mono interior_subset)).ne' b.cp.measure_ne_top⟩

lemma reflection (P : Polytope 2) : ∃ Q : Polytope 2, Q.val = -P.val := by
  obtain ⟨s, hs⟩ := P.property
  refine ⟨⟨-P.val, (s.finite_toSet.neg).toFinset, ?_⟩, rfl⟩
  rw [Set.Finite.coe_toFinset, convexHull_neg, hs]

end

/-! ## The sign on a primitive subspace -/

section

open scoped Pointwise

lemma zero_width {x : Coord} (hx : x.1 = 0) : form x x ≤ 0 := by
  have h : 0 ≤ ∑ i, inner ℝ (x.2.2 i) (x.2.2 i) :=
    Finset.sum_nonneg fun _ _ => real_inner_self_nonneg
  simpa [form, hx] using h

lemma width_pos {K : Set V} (b : Body K) (h : 0 < area K) :
    0 < (coords K).1 := by
  have hn : 0 ≤ (coords K).1 := by
    rw [b.models.1, width]
    linarith [b.bounds]
  exact hn.lt_of_ne fun he => by
    have := zero_width he.symm
    rw [area_form b b.models] at this
    linarith

lemma index_one (x y : Coord) :
    y.1^2 * form x x + 2*y.1*(-x.1) * form x y + (-x.1)^2 * form y y ≤ 0 := by
  rw [← expand]
  apply zero_width
  simp [mul_comm]

lemma positive_pair {K L : Set V} (b : Body K) (d : Body L)
    (hk : 0 < area K) (hl : 0 < area L) :
    0 < form (coords K) (coords L) := by
  have h := index_one (coords K) (coords L)
  rw [area_form b b.models, area_form d d.models] at h
  have hx := width_pos b hk
  have hy := width_pos d hl
  by_contra! hn
  have hm := mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos
    (show 0 ≤ 2 * (coords L).1 by positivity) (neg_nonpos.mpr hx.le)) hn
  exact (not_lt.mpr h) (add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg (by positivity) hm) (by positivity))

/-- On the orthogonal complement of a positive vector, the form is
negative definite. The horizontal width gives the index bound. -/
lemma primitive {x y : Coord} (hy : 0 < form y y) (h : form x y = 0) :
    form x x ≤ 0 ∧ (form x x = 0 → x = 0) := by
  have hn : y.1 ≠ 0 := fun e => hy.not_ge (zero_width e)
  have hi := index_one x y
  rw [h, mul_zero, add_zero] at hi
  constructor
  · exact nonpos_of_mul_nonpos_right
      (le_trans (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) hy.le)) hi) (sq_pos_of_ne_zero hn)
  intro hz
  rw [hz, mul_zero, zero_add] at hi
  have hx : x.1 = 0 := by
    by_contra hne
    exact (mul_pos (sq_pos_of_ne_zero (neg_ne_zero.mpr hne)) hy).not_ge hi
  have he : (∑ i, inner ℝ (x.2.2 i) (x.2.2 i)) = 0 := by simpa [form, hx] using hz
  have hd : x.2.2 = 0 := by
    funext i
    have hi' := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => real_inner_self_nonneg)).mp
      he i (Finset.mem_univ _)
    exact inner_self_eq_zero.mp hi'
  have hh : x.2.1 = 0 := by simpa [form, hx, hd, hn] using h
  exact Prod.ext hx (Prod.ext hh hd)

end

/-! ## Evaluation on finite combinations -/

section

open scoped Pointwise

lemma degree_zero (A B : Polytope 2)
    (ha : Body A.val) (hb : Body B.val) (pa : 0 < area A.val) (pb : 0 < area B.val)
    (x : Combination 2 0) :
    (vanishesAfter x [A, B] → vanishesAfter x []) ∧
    0 ≤ hodgeValue x [A, B] ∧ (hodgeValue x [A, B] = 0 ↔ vanishesAfter x []) := by
  let s := (x.map Prod.fst).sum
  let m := form (coords A.val) (coords (-B.val))
  have hm : 0 < m := positive_pair ha hb.flip pa (by rw [area_neg hb.cp]; exact pb)
  have ev : vanishesAfter x [] ↔ s = 0 := by
    change (∀ Q : Polytope 2, (x.map fun a => a.1 * scalarProduct [(0, Q.val)]).sum = 0) ↔ _
    constructor
    · intro h
      have he := h A
      rw [List.sum_map_mul_right x Prod.fst, scalar_one, if_pos ha.ne, mul_one] at he
      exact he
    · intro he Q
      rw [List.sum_map_mul_right x Prod.fst]
      exact mul_eq_zero_of_left he _
  have eh : hodgeValue x [A, B] = s ^ 2 * m := by
    change (x.map fun a => (x.map fun b => (-1 : ℝ)^0 * a.1 * b.1 *
      scalarProduct [(1, A.val), (1, B.val)]).sum).sum = _
    simp only [pow_zero, one_mul, scalar_two (nice A) (nice B)]
    have row (r : ℝ) : (x.map fun b => r * b.1 * m).sum = r * s * m := by
      rw [List.sum_map_mul_right x (fun b => r * b.1), List.sum_map_mul_left x Prod.fst]
    change (x.map fun a => (x.map fun b => a.1 * b.1 * m).sum).sum = _
    simp_rw [row]
    rw [List.sum_map_mul_right x (fun a => a.1 * s), List.sum_map_mul_right x Prod.fst, pow_two]
  rw [ev, eh]
  refine ⟨?_, mul_nonneg (sq_nonneg _) hm.le, by simp [hm.ne']⟩
  intro h
  change ∀ Q : Polytope 2,
    (x.map fun a => a.1 * scalarProduct [(1, A.val), (1, B.val), (2, Q.val)]).sum = 0 at h
  have e := h A
  rw [List.sum_map_mul_right x Prod.fst, scalar_three (nice A) (nice B) ha] at e
  exact (mul_eq_zero.mp e).resolve_right (mul_pos hm pa).ne'

abbrev Entry := ℝ × (Fin 1 → Polytope 2)
def total (x : Combination 2 1) := (x.map fun a => a.1 • coords (a.2 0).val).sum

lemma total_pair (x : Combination 2 1) (u : Coord) :
    (x.map fun a => a.1 * form (coords (a.2 0).val) u).sum = form (total x) u := by
  induction x with
  | nil => simp [total]
  | cons a l ih =>
    simp only [total, List.map_cons, List.sum_cons, fadd, fscale] at *
    rw [ih]

lemma hodge_one (x : Combination 2 1) : hodgeValue x [] = -form (total x) (total x) := by
  have row (a : Entry) :
      (x.map fun b => (-1 : ℝ)^1 * a.1 * b.1 *
        scalarProduct [(1, -(a.2 0).val), (1, (b.2 0).val)]).sum =
        -1 * (a.1 * form (coords (a.2 0).val) (total x)) := by
    rw [sym (coords (a.2 0).val), ← total_pair, ← mul_assoc,
      ← List.sum_map_mul_left x (fun b => b.1 * form (coords (b.2 0).val) (coords (a.2 0).val))]
    apply congrArg List.sum
    apply List.map_congr_left
    intro b _
    rw [scalar_reflect (nice _) (nice _), sym]
    ring
  change (x.map fun a => (x.map fun b => (-1 : ℝ)^1 * a.1 * b.1 *
    scalarProduct [(1, (fun p : V => -p) '' (a.2 0).val), (1, (b.2 0).val)]).sum).sum = _
  simp only [image_neg_eq_neg, row]
  rw [List.sum_map_mul_left x (fun a => a.1 * form (coords (a.2 0).val) (total x)),
    total_pair, neg_one_mul]

lemma vanish_one (x : Combination 2 1) :
    vanishesAfter x [] ↔ ∀ Q : Polytope 2, form (total x) (coords (-Q.val)) = 0 := by
  change (∀ Q : Polytope 2, (x.map fun a => a.1 *
    scalarProduct [(1, (a.2 0).val), (1, Q.val)]).sum = 0) ↔ _
  apply forall_congr'
  intro Q
  rw [← total_pair]
  simp only [scalar_two (nice _) (nice _)]

lemma degree_one (C : Polytope 2) (b : Body C.val) (hp : 0 < area C.val)
    (x : Combination 2 1) (h : vanishesAfter x [C]) :
    0 ≤ hodgeValue x [] ∧ (hodgeValue x [] = 0 ↔ vanishesAfter x []) := by
  change ∀ Q : Polytope 2, (x.map fun a => a.1 *
    scalarProduct [(1, (a.2 0).val), (1, C.val), (2, Q.val)]).sum = 0 at h
  have e := h C
  simp only [scalar_three (nice _) (nice C) b, ← mul_assoc] at e
  rw [List.sum_map_mul_right x (fun a => a.1 * form (coords (a.2 0).val) (coords (-C.val))),
    total_pair] at e
  have hy : 0 < form (coords (-C.val)) (coords (-C.val)) := by
    rw [area_form b.flip b.flip.models, area_neg b.cp]
    positivity
  obtain ⟨hle, hz⟩ := primitive hy ((mul_eq_zero.mp e).resolve_right hp.ne')
  rw [hodge_one, vanish_one, neg_eq_zero]
  refine ⟨neg_nonneg.mpr hle, fun he Q => by rw [hz he, fzero], ?_⟩
  intro hv
  rw [← total_pair]
  apply List.sum_eq_zero
  intro t ht
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp ht
  obtain ⟨Q, hQ⟩ := reflection (a.2 0)
  have he := hv Q
  rw [hQ, neg_neg, sym] at he
  rw [he, mul_zero]

end

end PlanarArea

end

open PlanarArea

/-- Hard Lefschetz and Hodge–Riemann for spanning planar arrangements with at least three lines. -/
theorem OMA.lowDim2 : OMA.R_arxiv_2504_16678_R1.H2 := by
  intro E hE hn k hk C₀ h₀ C hC
  interval_cases k
  · obtain ⟨ha,pa⟩ := cone_pos hE hn (hC 0)
    obtain ⟨hb,pb⟩ := cone_pos hE hn (hC 1)
    have h := degree_zero (C 0) (C 1) ha hb pa pb
    rw [show List.ofFn C = [C 0,C 1] from rfl]
    exact ⟨fun x _ => (h x).1, fun x _ _ => (h x).2⟩
  · obtain ⟨b,hp⟩ := cone_pos hE hn h₀
    rw [show List.ofFn C = [] from rfl]
    exact ⟨fun _ _ h => h, fun x _ => degree_one C₀ b hp x⟩
end

open OMA.S_arxiv_2504_16678 OMA.R_arxiv_2504_16678_R1
noncomputable section
namespace Wannerer

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/914cb9192c3220063f33e4a0e52f381fafdd0c37/statements/arxiv-2504.16678.lean (statement)
def AllDimensions : Prop := ∀ (n : ℕ), 0 < n → ∀ (E : Lines n), spanningLines E →
    ∀ (k : ℕ), k ≤ n / 2 → ∀ (C₀ : Polytope n), coneRepresentative E C₀ →
    ∀ (C : Fin (n-2*k) → Polytope n), (∀ i, coneRepresentative E (C i)) →
    (∀ x : Combination n k, allowedCombination E x →
      vanishesAfter x (List.ofFn C) → vanishesAfter x []) ∧
    (∀ x : Combination n k, allowedCombination E x →
      vanishesAfter x (C₀ :: List.ofFn C) →
      0 ≤ hodgeValue x (List.ofFn C) ∧
        (hodgeValue x (List.ofFn C) = 0 ↔ vanishesAfter x []))

/-- The implication uses only the two established low-dimensional cases. -/
theorem h3_iff_all : H3 ↔ AllDimensions := by
  constructor
  · intro h n hn E hE
    by_cases hdim : 3 ≤ n
    · exact h n hdim E hE
    have hc := dim_le_card_of_spanningLines hE
    by_cases hmin : E.card = n
    · exact OMA.lowDim1 n hn (by omega) E hE hmin
    have hne : n ≠ 1 := by
      rintro rfl
      exact hmin (card_eq_one_of_spanningLines_dim_one hE)
    obtain rfl : n = 2 := by omega
    exact OMA.lowDim2 E hE (by omega)
  · intro h n hn
    exact h n (by omega)

variable {n k : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]

/-- Vector-valued interpolation of a dilation polynomial. -/
lemma extract {d : ℕ} (hd : d ≤ n) (p : Fin (n+1) → A) :
    (∑ t : Fin (n+1), projectionWeight n d (t.val + 1) •
       ∑ j : Fin (n+1), (((t.val+1 : ℕ) : ℝ)^j.val) • p j) = p ⟨d, by omega⟩ := by
  classical
  have h (j : Fin (n+1)) :
      (∑ t : Fin (n+1), projectionWeight n d (t.val+1) *
        ((t.val+1 : ℕ) : ℝ)^j.val) = if d = j.val then 1 else 0 := by
    simpa only [Polynomial.eval_X_pow, Polynomial.coeff_X_pow] using
      OMA.H1_arxiv_2504_16678_R1.sum_projectionWeight_eval hd
        ((Polynomial.X : Polynomial ℝ)^j.val) (by rw [Polynomial.natDegree_X_pow]; omega)
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, h]
  rw [Finset.sum_eq_single (⟨d, by omega⟩ : Fin (n+1))]
  · simp
  · intro j _ hj
    have hne : d ≠ j.val := fun e => hj (Fin.ext e.symm)
    simp [hne]
  · simp

def Good (s : Set (Space n)) : Prop := ∃ P : Polytope n, P.val = s

lemma good_poly (P : Polytope n) : Good P.val := ⟨P,rfl⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/914cb9192c3220063f33e4a0e52f381fafdd0c37/proofs/arxiv-2504.16678.R1.H2.lean (PlanarArea.reflection)
open scoped Pointwise in
lemma good_neg (P : Polytope n) : Good ((fun x : Space n => -x) '' P.val) := by
  obtain ⟨s, hs⟩ := P.property
  rw [Set.image_neg_eq_neg]
  refine ⟨⟨-P.val, (s.finite_toSet.neg).toFinset, ?_⟩, rfl⟩
  rw [Set.Finite.coe_toFinset, convexHull_neg, hs]

def dil (s : ℕ) (B : Set (Space n)) :=
  (fun x : Space n => (s : ℝ) • x) '' B

/-- Input identities for the ambient algebra. The Lefschetz and sign
assertions are absent from these assumptions. -/
structure Data (n : ℕ) (A : Type*) [CommRing A] [Algebra ℝ A] where
  cls : Set (Space n) → A
  part : Factor n → A
  χ : A →ₗ[ℝ] ℝ
  σ : A →ₐ[ℝ] A
  grade : ℕ → Submodule ℝ A
  one_mem : 1 ∈ grade 0
  mul_mem : ∀ {a b : A} {i j : ℕ}, a ∈ grade i → b ∈ grade j → a*b ∈ grade (i+j)
  generator_mem : ∀ P : Polytope n, part (n-1,P.val) ∈ grade 1
  truncate : ∀ r, n < r → grade r = ⊥
  spanning : ∀ (r : ℕ), r ≤ n →
    grade (n-r) ≤ Submodule.span ℝ (Set.range fun Q : Polytope n => part (r,Q.val))
  top : ∀ y ∈ grade n, χ y = 0 → y = 0
  duality : ∀ (r : ℕ), r ≤ n → ∀ y ∈ grade r, y ≠ 0 →
    ∃ z ∈ grade (n-r), y * z ≠ 0
  reflection : ∀ P : Polytope n,
    σ (part (n-1,P.val)) = -part (n-1,(fun x : Space n => -x) '' P.val)
  dilation : ∀ B, Good B → ∀ t : Fin (n+1),
    cls (dil (t.val+1) B) = ∑ j : Fin (n+1), (((t.val+1 : ℕ) : ℝ)^j.val) • part (j.val,B)
  euler : ∀ (m : ℕ), 0 < m → ∀ (B : Fin m → Set (Space n)), (∀ i, Good (B i)) →
    ∀ t : Fin m → Fin (n+1),
    relativeTranslationVolume (List.ofFn fun i => dil ((t i).val+1) (B i)) =
      χ (∏ i, cls (dil ((t i).val+1) (B i)))

namespace Data
variable (D : Data n A)

lemma separate (r : ℕ) (hr : r ≤ n) (y : A) (hy : y ∈ D.grade r)
    (h : ∀ Q : Polytope n, D.χ (y * D.part (r,Q.val)) = 0) : y = 0 := by
  by_contra hne
  obtain ⟨z,hz,hnz⟩ := D.duality r hr y hy hne
  have hm := D.mul_mem hy hz
  rw [Nat.add_sub_of_le hr] at hm
  apply hnz
  apply D.top _ hm
  have hs := D.spanning r hr hz
  clear hz hm hnz
  induction hs using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨Q,rfl⟩ := hv
    exact h Q
  | zero => simp
  | add a b _ _ ha hb => rw [mul_add, map_add, ha, hb, zero_add]
  | smul c a _ ha => rw [Algebra.mul_smul_comm, map_smul, ha, smul_zero]

lemma recover (f : Factor n) (hd : f.1 ≤ n) (hg : Good f.2) :
    D.part f = ∑ t : Fin (n+1), projectionWeight n f.1 (t.val+1) •
      D.cls (dil (t.val+1) f.2) := by
  simp_rw [D.dilation f.2 hg]
  exact (extract hd (fun j => D.part (j.val,f.2))).symm

def Valid (fs : List (Factor n)) : Prop := ∀ f ∈ fs, f.1 ≤ n ∧ Good f.2

lemma scalar_eq (fs : List (Factor n)) (hne : fs ≠ []) (hv : Valid fs) :
    scalarProduct fs = D.χ (fs.map D.part).prod := by
  classical
  have h (i : Fin fs.length) := hv _ (List.get_mem fs i)
  have he : (fs.map D.part).prod = ∏ i : Fin fs.length, D.part (fs.get i) := by
    conv => lhs; rw [← List.ofFn_get fs, List.map_ofFn, List.prod_ofFn]
    rfl
  rw [he]
  simp_rw [fun i => D.recover (fs.get i) (h i).1 (h i).2]
  rw [Fintype.prod_sum, map_sum]
  unfold scalarProduct
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.prod_smul, map_smul, smul_eq_mul]
  exact congrArg (_ * ·) (D.euler fs.length (List.length_pos_iff.mpr hne)
    (fun i => (fs.get i).2) (fun i => (h i).2) t)

lemma valid_append {f g : List (Factor n)} (h : Valid f) (j : Valid g) : Valid (f ++ g) := by
  intro t ht
  exact (List.mem_append.mp ht).elim (h t) (j t)

lemma valid_gen (ps : List (Polytope n)) : Valid (generatorFactors ps) := by
  intro t ht
  obtain ⟨P,_,rfl⟩ := List.mem_map.mp ht
  exact ⟨Nat.sub_le ..,good_poly P⟩

lemma valid_ref (ps : List (Polytope n)) : Valid (reflectedFactors ps) := by
  intro t ht
  obtain ⟨P,_,rfl⟩ := List.mem_map.mp ht
  exact ⟨Nat.sub_le ..,good_neg P⟩

def word (ps : List (Polytope n)) := ((generatorFactors ps).map D.part).prod

def element (x : Combination n k) :=
  (x.map fun a => a.1 • D.word (List.ofFn a.2)).sum

lemma word_append (ps qs : List (Polytope n)) :
    D.word (ps ++ qs) = D.word ps * D.word qs := by
  simp [word,generatorFactors]

lemma word_mem (ps : List (Polytope n)) : D.word ps ∈ D.grade ps.length := by
  induction ps with
  | nil => exact D.one_mem
  | cons P ps ih =>
    rw [List.length_cons, Nat.add_comm]
    exact D.mul_mem (D.generator_mem P) ih

lemma element_mem (x : Combination n k) : D.element x ∈ D.grade k := by
  induction x with
  | nil => exact Submodule.zero_mem _
  | cons a x ih =>
    have h := D.word_mem (List.ofFn a.2)
    rw [List.length_ofFn] at h
    exact Submodule.add_mem _ (Submodule.smul_mem _ a.1 h) ih

lemma scalar_test (ps : List (Polytope n)) (r : ℕ) (hr : r ≤ n) (Q : Polytope n) :
    scalarProduct (generatorFactors ps ++ [(r,Q.val)]) =
      D.χ (D.word ps * D.part (r,Q.val)) := by
  have h : Valid [(r,Q.val)] := by
    intro t ht
    obtain rfl := List.mem_singleton.mp ht
    exact ⟨hr, good_poly Q⟩
  rw [D.scalar_eq _ (by simp) (valid_append (valid_gen ps) h)]
  simp [word]

lemma test_sum (x : Combination n k) (tail : List (Polytope n))
    (r : ℕ) (hr : r ≤ n) (Q : Polytope n) :
    (x.map (fun a => a.1 * scalarProduct
      (generatorFactors (List.ofFn a.2 ++ tail) ++ [(r,Q.val)]))).sum =
      D.χ (D.element x * D.word tail * D.part (r,Q.val)) := by
  induction x with
  | nil => simp [element]
  | cons a x ih =>
    rw [List.map_cons, List.sum_cons, ih, D.scalar_test _ r hr, D.word_append]
    change _ = D.χ ((a.1 • D.word (List.ofFn a.2) + D.element x) * _ * _)
    rw [add_mul, add_mul, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, map_add, map_smul]
    rfl

lemma vanish_iff (x : Combination n k) (tail : List (Polytope n)) :
    vanishesAfter x tail ↔ D.element x * D.word tail = 0 := by
  have hm := D.mul_mem (D.element_mem x) (D.word_mem tail)
  unfold vanishesAfter
  dsimp only
  split
  next hr =>
    simp_rw [D.test_sum x tail _ hr]
    exact ⟨D.separate _ hr _ hm, fun h Q => by rw [h,zero_mul,map_zero]⟩
  next hr =>
    rw [D.truncate _ (by omega), Submodule.mem_bot] at hm
    exact iff_of_true trivial hm

lemma vanish_nil (x : Combination n k) : vanishesAfter x [] ↔ D.element x = 0 := by
  rw [D.vanish_iff, show D.word [] = 1 from rfl, mul_one]

lemma reflect_word (ps : List (Polytope n)) :
    D.σ (D.word ps) = (-1 : ℝ)^ps.length • ((reflectedFactors ps).map D.part).prod := by
  induction ps with
  | nil => simp [word, generatorFactors, reflectedFactors]
  | cons P ps ih =>
    change D.σ (D.part (n-1,P.val) * D.word ps) = _
    rw [map_mul, D.reflection, ih]
    simp only [List.length_cons, pow_succ, mul_smul, neg_one_smul,
      reflectedFactors, List.map_cons, List.prod_cons, neg_mul,
      Algebra.mul_smul_comm, smul_neg]

lemma pair (a b : ℝ × (Fin k → Polytope n)) (tail : List (Polytope n))
    (h : 0 < k + tail.length) :
    (-1 : ℝ)^k * a.1 * b.1 * scalarProduct
      (reflectedFactors (List.ofFn a.2) ++ generatorFactors (List.ofFn b.2 ++ tail)) =
    D.χ (D.σ (a.1 • D.word (List.ofFn a.2)) *
      (b.1 • D.word (List.ofFn b.2)) * D.word tail) := by
  have hne : reflectedFactors (List.ofFn a.2) ++
      generatorFactors (List.ofFn b.2 ++ tail) ≠ [] := by
    apply List.ne_nil_of_length_pos
    simp only [reflectedFactors,generatorFactors,List.length_append,List.length_map,
      List.length_ofFn]
    omega
  rw [D.scalar_eq _ hne (valid_append (valid_ref _) (valid_gen _)), List.map_append,
    List.prod_append, map_smul, D.reflect_word, List.length_ofFn]
  change _ * D.χ (_ * D.word (_ ++ tail)) = _
  rw [D.word_append, ← mul_assoc (G := A)]
  simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, map_smul, smul_eq_mul]
  ring

lemma hodge_eq (x : Combination n k) (tail : List (Polytope n))
    (h : 0 < k + tail.length) :
    hodgeValue x tail = D.χ (D.σ (D.element x) * D.element x * D.word tail) := by
  unfold hodgeValue
  simp_rw [fun a b => D.pair a b tail h]
  let v := fun a : ℝ × (Fin k → Polytope n) => a.1 • D.word (List.ofFn a.2)
  have row (u : A) : (x.map fun b => D.χ (u * v b * D.word tail)).sum =
      D.χ (u * D.element x * D.word tail) := by
    unfold element
    rw [← List.sum_map_mul_left, ← List.sum_map_mul_right, map_list_sum, List.map_map]
    rfl
  change (x.map fun a => (x.map fun b => D.χ (D.σ (v a) * v b * D.word tail)).sum).sum = _
  simp_rw [show ∀ a, (x.map fun b =>
    D.χ (D.σ (v a) * v b * D.word tail)).sum =
        D.χ (D.σ (v a) * D.element x * D.word tail) from fun a => row (D.σ (v a))]
  have eq : D.σ (D.element x) = (x.map (fun a => D.σ (v a))).sum := by
    unfold element
    rw [map_list_sum, List.map_map]
    rfl
  rw [eq, ← List.sum_map_mul_right, ← List.sum_map_mul_right, map_list_sum, List.map_map]
  rfl

/-- The span of products of supported generators in degree k. -/
def piece (E : Lines n) (k : ℕ) : Submodule ℝ A :=
  Submodule.span ℝ {z | ∃ p : Fin k → Polytope n, (∀ i, supportedBy E (p i)) ∧
    D.word (List.ofFn p) = z}

lemma represent {E : Lines n} {y : A} (hy : y ∈ D.piece E k) :
    ∃ x : Combination n k, allowedCombination E x ∧ D.element x = y := by
  induction hy using Submodule.span_induction with
  | mem y h =>
    obtain ⟨p,hp,rfl⟩ := h
    refine ⟨[(1,p)], ?_, by simp [element]⟩
    intro a ha
    obtain rfl := List.mem_singleton.mp ha
    exact hp
  | zero => exact ⟨[], by simp [allowedCombination], rfl⟩
  | add y z _ _ ih jh =>
    obtain ⟨x,hx,rfl⟩ := ih
    obtain ⟨w,hw,rfl⟩ := jh
    refine ⟨x ++ w, ?_, by simp [element]⟩
    intro a ha
    exact (List.mem_append.mp ha).elim (hx a) (hw a)
  | smul c y hym ih =>
    obtain ⟨x,hx,rfl⟩ := ih
    refine ⟨x.map (fun a => (c*a.1,a.2)), ?_, ?_⟩
    · intro a ha
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
      exact hx b hb
    · clear hx hym
      induction x with
      | nil => simp [element]
      | cons a x ih =>
        simp only [element, List.map_cons, List.sum_cons, smul_add, mul_smul] at ih ⊢
        rw [ih]

/-- The algebraic content of Conjecture 1.8, conditional on H3 and
the ambient identities listed in Data. -/
theorem conjecture_of_h3 (h : H3) (hn : 0 < n)
    (E : Lines n) (hE : spanningLines E) (k : ℕ) (hk : k ≤ n / 2)
    (C₀ : Polytope n) (h₀ : coneRepresentative E C₀)
    (C : Fin (n - 2*k) → Polytope n) (hC : ∀ i, coneRepresentative E (C i)) :
    Set.InjOn (fun x => x * D.word (List.ofFn C)) (D.piece E k : Set A) ∧
    (∀ x ∈ D.piece E k, x * D.part (n-1,C₀.val) * D.word (List.ofFn C) = 0 →
      0 ≤ D.χ (D.σ x * x * D.word (List.ofFn C)) ∧
        (D.χ (D.σ x * x * D.word (List.ofFn C)) = 0 ↔ x = 0)) := by
  obtain ⟨hl,hr⟩ := h3_iff_all.mp h n hn E hE k hk C₀ h₀ C hC
  constructor
  · intro u hu v hv he
    obtain ⟨x,hx,hxu⟩ := D.represent ((D.piece E k).sub_mem hu hv)
    have hmul : vanishesAfter x (List.ofFn C) := by
      rw [D.vanish_iff, hxu, sub_mul, sub_eq_zero]
      exact he
    have hz := (D.vanish_nil x).mp (hl x hx hmul)
    exact sub_eq_zero.mp (hxu.symm.trans hz)
  · intro u hu he
    obtain ⟨x,hx,rfl⟩ := D.represent hu
    have hp : vanishesAfter x (C₀ :: List.ofFn C) := by
      rw [D.vanish_iff]
      change D.element x * (D.part (n-1,C₀.val) * D.word (List.ofFn C)) = 0
      rwa [← mul_assoc]
    have hpos : 0 < k + (List.ofFn C).length := by
      rw [List.length_ofFn]
      omega
    have H := hr x hx hp
    rwa [D.hodge_eq x _ hpos, D.vanish_nil] at H

end Data
end Wannerer
end

#print axioms Wannerer.h3_iff_all
#print axioms Wannerer.Data.conjecture_of_h3
