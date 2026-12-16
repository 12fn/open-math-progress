# arxiv-2504.16678.R1.H3

[Left to Solve](https://lefttosolve.com/p/arxiv-2504.16678.R1.H3)

Status · **abandoned**

## Attempts

### Attempt 1

- Date in UTC · 2026-12-14T12:55:11Z
- Time spent · 8 min
- Outcome · released (known_barrier)

**Approach.** Prove that H3 implies Wannerer’s full injective hard Lefschetz and Hodge–Riemann conjecture for the intersection polytope algebra (arXiv:2504.16678v3, Conjecture 1.8). Combine the proved low-dimensional cases, interpolate the dilation components, apply ambient Poincaré duality, and identify the primitive form by Euler–Verdier reflection.

**Where it broke.** H3 contains all the open degrees of Conjecture 1.8. Already for n=4 and k=2 it requires σ(x)x > 0 for every nonzero x in A²(E) killed by ℓ_{C₀}. The degree-one result in Theorem 1.10 cannot be applied to a general element of that primitive kernel. For n=5 and k=2 injectivity of multiplication by ℓ_{C₁} on A²(E) is also required.

**Salvage.** `Wannerer.h3_iff_all`, `Wannerer.extract`, `Wannerer.good_poly`, `Wannerer.good_neg`, `Wannerer.Data.separate`, `Wannerer.Data.recover`, `Wannerer.Data.scalar_eq`, `Wannerer.Data.valid_append`, `Wannerer.Data.valid_gen`, `Wannerer.Data.valid_ref`, `Wannerer.Data.word_append`, `Wannerer.Data.word_mem`, `Wannerer.Data.element_mem`, `Wannerer.Data.scalar_test`, `Wannerer.Data.test_sum`, `Wannerer.Data.vanish_iff`, `Wannerer.Data.vanish_nil`, `Wannerer.Data.reflect_word`, `Wannerer.Data.pair`, `Wannerer.Data.hodge_eq`, `Wannerer.Data.represent`, `Wannerer.Data.conjecture_of_h3`

**Closeness (self-estimate).** 0/100

**Recorded Lean result.** No elaboration error in the implications. H3 is an explicit hypothesis of Wannerer.Data.conjecture_of_h3 and remains unproved.

**Dead-end summary.**

DEAD END: H3 implies both parts of Wannerer’s Conjecture 1.8 in all positive dimensions.

Thomas Wannerer, [An Intersection Product for the Polytope Algebra](https://arxiv.org/pdf/2504.16678v3), Definition 1.7 and Conjecture 1.8, pp. 4–5.

The kernel-checked equivalence `Wannerer.h3_iff_all` uses the proved H1 and H2. A spanning arrangement has at least n lines. Dimension one has exactly one line. In dimension two split at two lines. This exhausts the complement of H3.

The additional implication `Wannerer.Data.conjecture_of_h3` is quantified over an ambient algebra with explicit hypotheses. For the intersection algebra these come from Theorems 3.2, 4.5 and 4.11, Definition 4.7, Corollary 4.9 and the point description of the top component. At fixed density, repeated application of (3) and Euler evaluation integrate the indicator of a nonempty intersection over the relative translations. Under these identities, interpolation retrieves each requested dilation component. The tests with all Q separate a homogeneous element by duality in the full algebra. Reflection and sign give the Euler–Verdier involution. Every element of the degree-k span of the supported generators is represented by a list. Hence H3 yields injectivity on that span and positivity with the exact equality case on the primitive subspace, in every positive dimension. The geometric construction of this ambient algebra is used from the paper and is not formalized here.

The outstanding implication already includes, for n = 4, strict positivity of σ(x)x for every nonzero degree-two x with xℓ_{C₀} = 0. For n = 5 it includes injectivity of multiplication by ℓ_{C₁} from degree two to degree three. Proposition 9.3(e) and Theorem 1.10 settle degrees zero and one. They do not give these higher-degree assertions.

**Logged details.**

- 2026-12-14T12:55:11Z · released · 8m

**Lean files.** [`Bridge.lean`](lean/unverified/Bridge.lean), [`Tests.lean`](lean/unverified/Tests.lean), [`Salvage.lean`](lean/Salvage.lean)

## Lemma index

### [`Bridge.lean`](lean/unverified/Bridge.lean)

**unverified — fails.**

First error

> unknown module prefix 'Scratch'

- `h3_iff_all` · line 19 · unverified · axioms unavailable

```lean
theorem h3_iff_all : H3 ↔ AllDimensions
```

- `extract` · line 38 · unverified · axioms unavailable

```lean
lemma extract {d : ℕ} (hd : d ≤ n) (p : Fin (n+1) → A) :
    (∑ t : Fin (n+1), projectionWeight n d (t.val + 1) •
       ∑ j : Fin (n+1), (((t.val+1 : ℕ) : ℝ)^j.val) • p j) = p ⟨d, by omega⟩
```

- `good_poly` · line 60 · unverified · axioms unavailable

```lean
lemma good_poly (P : Polytope n) : Good P.val
```

- `good_neg` · line 64 · unverified · axioms unavailable

```lean
lemma good_neg (P : Polytope n) : Good ((fun x : Space n => -x) '' P.val)
```

- `separate` · line 102 · unverified · axioms unavailable

```lean
lemma separate (r : ℕ) (hr : r ≤ n) (y : A) (hy : y ∈ D.grade r)
    (h : ∀ Q : Polytope n, D.χ (y * D.part (r,Q.val)) = 0) : y = 0
```

- `recover` · line 120 · unverified · axioms unavailable

```lean
lemma recover (f : Factor n) (hd : f.1 ≤ n) (hg : Good f.2) :
    D.part f = ∑ t : Fin (n+1), projectionWeight n f.1 (t.val+1) •
      D.cls (dil (t.val+1) f.2)
```

- `scalar_eq` · line 128 · unverified · axioms unavailable

```lean
lemma scalar_eq (fs : List (Factor n)) (hne : fs ≠ []) (hv : Valid fs) :
    scalarProduct fs = D.χ (fs.map D.part).prod
```

- `valid_append` · line 145 · unverified · axioms unavailable

```lean
lemma valid_append {f g : List (Factor n)} (h : Valid f) (j : Valid g) : Valid (f ++ g)
```

- `valid_gen` · line 149 · unverified · axioms unavailable

```lean
lemma valid_gen (ps : List (Polytope n)) : Valid (generatorFactors ps)
```

- `valid_ref` · line 154 · unverified · axioms unavailable

```lean
lemma valid_ref (ps : List (Polytope n)) : Valid (reflectedFactors ps)
```

- `word_append` · line 164 · unverified · axioms unavailable

```lean
lemma word_append (ps qs : List (Polytope n)) :
    D.word (ps ++ qs) = D.word ps * D.word qs
```

- `word_mem` · line 168 · unverified · axioms unavailable

```lean
lemma word_mem (ps : List (Polytope n)) : D.word ps ∈ D.grade ps.length
```

- `element_mem` · line 175 · unverified · axioms unavailable

```lean
lemma element_mem (x : Combination n k) : D.element x ∈ D.grade k
```

- `scalar_test` · line 183 · unverified · axioms unavailable

```lean
lemma scalar_test (ps : List (Polytope n)) (r : ℕ) (hr : r ≤ n) (Q : Polytope n) :
    scalarProduct (generatorFactors ps ++ [(r,Q.val)]) =
      D.χ (D.word ps * D.part (r,Q.val))
```

- `test_sum` · line 193 · unverified · axioms unavailable

```lean
lemma test_sum (x : Combination n k) (tail : List (Polytope n))
    (r : ℕ) (hr : r ≤ n) (Q : Polytope n) :
    (x.map (fun a => a.1 * scalarProduct
      (generatorFactors (List.ofFn a.2 ++ tail) ++ [(r,Q.val)]))).sum =
      D.χ (D.element x * D.word tail * D.part (r,Q.val))
```

- `vanish_iff` · line 206 · unverified · axioms unavailable

```lean
lemma vanish_iff (x : Combination n k) (tail : List (Polytope n)) :
    vanishesAfter x tail ↔ D.element x * D.word tail = 0
```

- `vanish_nil` · line 219 · unverified · axioms unavailable

```lean
lemma vanish_nil (x : Combination n k) : vanishesAfter x [] ↔ D.element x = 0
```

- `reflect_word` · line 222 · unverified · axioms unavailable

```lean
lemma reflect_word (ps : List (Polytope n)) :
    D.σ (D.word ps) = (-1 : ℝ)^ps.length • ((reflectedFactors ps).map D.part).prod
```

- `pair` · line 233 · unverified · axioms unavailable

```lean
lemma pair (a b : ℝ × (Fin k → Polytope n)) (tail : List (Polytope n))
    (h : 0 < k + tail.length) :
    (-1 : ℝ)^k * a.1 * b.1 * scalarProduct
      (reflectedFactors (List.ofFn a.2) ++ generatorFactors (List.ofFn b.2 ++ tail)) =
    D.χ (D.σ (a.1 • D.word (List.ofFn a.2)) *
      (b.1 • D.word (List.ofFn b.2)) * D.word tail)
```

- `hodge_eq` · line 252 · unverified · axioms unavailable

```lean
lemma hodge_eq (x : Combination n k) (tail : List (Polytope n))
    (h : 0 < k + tail.length) :
    hodgeValue x tail = D.χ (D.σ (D.element x) * D.element x * D.word tail)
```

- `represent` · line 279 · unverified · axioms unavailable

```lean
lemma represent {E : Lines n} {y : A} (hy : y ∈ D.piece E k) :
    ∃ x : Combination n k, allowedCombination E x ∧ D.element x = y
```

- `conjecture_of_h3` · line 310 · unverified · axioms unavailable

```lean
theorem conjecture_of_h3 (h : H3) (hn : 0 < n)
    (E : Lines n) (hE : spanningLines E) (k : ℕ) (hk : k ≤ n / 2)
    (C₀ : Polytope n) (h₀ : coneRepresentative E C₀)
    (C : Fin (n - 2*k) → Polytope n) (hC : ∀ i, coneRepresentative E (C i)) :
    Set.InjOn (fun x => x * D.word (List.ofFn C)) (D.piece E k : Set A) ∧
    (∀ x ∈ D.piece E k, x * D.part (n-1,C₀.val) * D.word (List.ofFn C) = 0 →
      0 ≤ D.χ (D.σ x * x * D.word (List.ofFn C)) ∧
        (D.χ (D.σ x * x * D.word (List.ofFn C)) = 0 ↔ x = 0))
```

### [`Tests.lean`](lean/unverified/Tests.lean)

**unverified — fails.**

First error

> unknown module prefix 'Scratch'

No named theorems or lemmas found.

### [`Salvage.lean`](lean/Salvage.lean)

**verified.**

- `OMA.R_arxiv_2504_16678_R1.finrank_sup_le_card` · line 167 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_arxiv_2504_16678_R1.finrank_sup_le_card {n : ℕ} (F : Lines n) (hF : ∀ L ∈ F, Module.finrank ℝ ↥L = 1) :
  Module.finrank ℝ ↥(Finset.sup F id) ≤ Finset.card F
```

- `OMA.R_arxiv_2504_16678_R1.sup_eq_top_of_spanningLines` · line 182 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_arxiv_2504_16678_R1.sup_eq_top_of_spanningLines {n : ℕ} {E : Lines n} (hE : spanningLines E) : Finset.sup E id = ⊤
```

- `OMA.R_arxiv_2504_16678_R1.dim_le_card_of_spanningLines` · line 189 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_arxiv_2504_16678_R1.dim_le_card_of_spanningLines {n : ℕ} {E : Lines n} (hE : spanningLines E) : n ≤ Finset.card E
```

- `OMA.R_arxiv_2504_16678_R1.card_eq_one_of_spanningLines_dim_one` · line 197 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_arxiv_2504_16678_R1.card_eq_one_of_spanningLines_dim_one {E : Lines 1} (hE : spanningLines E) : Finset.card E = 1
```

- `OMA.H1_arxiv_2504_16678_R1.sum_projectionWeight_eval` · line 222 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.H1_arxiv_2504_16678_R1.sum_projectionWeight_eval {n d : ℕ} (_hd : d ≤ n) (f : Polynomial ℝ) (hf : f.natDegree ≤ n) :
  ∑ t, projectionWeight n d (↑t + 1) * Polynomial.eval (↑(↑t + 1)) f = f.coeff d
```

- `OMA.H1_arxiv_2504_16678_R1.scalarProduct_one_poly` · line 290 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.H1_arxiv_2504_16678_R1.scalarProduct_one_poly {n d₀ : ℕ} (hd₀ : d₀ ≤ n) (A₀ : Set (Space n)) (P₀ : Polynomial ℝ)
  (hP₀ : P₀.natDegree ≤ n)
  (hvol :
    ∀ (s : ℕ), 1 ≤ s → s ≤ n + 1 → relativeTranslationVolume [(fun x => ↑s • x) '' A₀] = Polynomial.eval (↑s) P₀) :
  scalarProduct [(d₀, A₀)] = P₀.coeff d₀
```

- `OMA.H1_arxiv_2504_16678_R1.scalarProduct_two_sum` · line 314 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.H1_arxiv_2504_16678_R1.scalarProduct_two_sum.{u_1} {n d₀ d₁ : ℕ} (hd₀ : d₀ ≤ n) (hd₁ : d₁ ≤ n)
  (A₀ A₁ : Set (Space n)) {ι : Type u_1} (S : Finset ι) (P Q : ι → Polynomial ℝ) (hP : ∀ i ∈ S, (P i).natDegree ≤ n)
  (hQ : ∀ i ∈ S, (Q i).natDegree ≤ n)
  (hvol :
    ∀ (s₀ s₁ : ℕ),
      1 ≤ s₀ →
        s₀ ≤ n + 1 →
          1 ≤ s₁ →
            s₁ ≤ n + 1 →
              relativeTranslationVolume [(fun x => ↑s₀ • x) '' A₀, (fun x => ↑s₁ • x) '' A₁] =
                ∑ i ∈ S, Polynomial.eval (↑s₀) (P i) * Polynomial.eval (↑s₁) (Q i)) :
  scalarProduct [(d₀, A₀), (d₁, A₁)] = ∑ i ∈ S, (P i).coeff d₀ * (Q i).coeff d₁
```

- `OMA.H1_arxiv_2504_16678_R1.scalarProduct_three_sum` · line 389 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.H1_arxiv_2504_16678_R1.scalarProduct_three_sum.{u_1} {n d₀ d₁ d₂ : ℕ} (hd₀ : d₀ ≤ n) (hd₁ : d₁ ≤ n) (hd₂ : d₂ ≤ n)
  (A₀ A₁ A₂ : Set (Space n)) {ι : Type u_1} (S : Finset ι) (P Q R : ι → Polynomial ℝ)
  (hP : ∀ i ∈ S, (P i).natDegree ≤ n) (hQ : ∀ i ∈ S, (Q i).natDegree ≤ n) (hR : ∀ i ∈ S, (R i).natDegree ≤ n)
  (hvol :
    ∀ (s₀ s₁ s₂ : ℕ),
      1 ≤ s₀ →
        s₀ ≤ n + 1 →
          1 ≤ s₁ →
            s₁ ≤ n + 1 →
              1 ≤ s₂ →
                s₂ ≤ n + 1 →
                  relativeTranslationVolume
                      [(fun x => ↑s₀ • x) '' A₀, (fun x => ↑s₁ • x) '' A₁, (fun x => ↑s₂ • x) '' A₂] =
                    ∑ i ∈ S, Polynomial.eval (↑s₀) (P i) * Polynomial.eval (↑s₁) (Q i) * Polynomial.eval (↑s₂) (R i)) :
  scalarProduct [(d₀, A₀), (d₁, A₁), (d₂, A₂)] = ∑ i ∈ S, (P i).coeff d₀ * (Q i).coeff d₁ * (R i).coeff d₂
```

- `OMA.H1_arxiv_2504_16678_R1.measurableSet_prod_pair` · line 506 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.H1_arxiv_2504_16678_R1.measurableSet_prod_pair.{u_1, u_2} {α : Type u_1} {β : Type u_2} [MeasurableSpace α]
  [MeasurableSpace β] {P : α × β → Prop} (hP : MeasurableSet {p | P p}) {Q : α × β → Prop}
  (hQ : MeasurableSet {p | Q p}) : MeasurableSet {p | P p ∧ Q p}
```

- `OMA.H1_arxiv_2504_16678_R1.measurableSet_pair_fun` · line 511 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.H1_arxiv_2504_16678_R1.measurableSet_pair_fun.{u_1} {α : Type u_1} [MeasurableSpace α] {P : α → Prop}
  (hP : MeasurableSet {p | P p}) {Q : α → Prop} (hQ : MeasurableSet {p | Q p}) : MeasurableSet {p | P p ∧ Q p}
```

- `OMA.H1_arxiv_2504_16678_R1.vol1D_two_enn` · line 516 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.H1_arxiv_2504_16678_R1.vol1D_two_enn {a₀ b₀ a₁ b₁ : ℝ} (h₀ : a₀ ≤ b₀) (h₁ : a₁ ≤ b₁) :
  MeasureTheory.volume {z | ∃ x ∈ Set.Icc a₀ b₀, x - z 0 ∈ Set.Icc a₁ b₁} = ENNReal.ofReal (b₀ - a₀ + (b₁ - a₁))
```

- `OMA.H1_arxiv_2504_16678_R1.vol1D_two` · line 537 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.H1_arxiv_2504_16678_R1.vol1D_two {a₀ b₀ a₁ b₁ : ℝ} (h₀ : a₀ ≤ b₀) (h₁ : a₁ ≤ b₁) :
  (MeasureTheory.volume {z | ∃ x ∈ Set.Icc a₀ b₀, x - z 0 ∈ Set.Icc a₁ b₁}).toReal = b₀ - a₀ + (b₁ - a₁)
```

- `OMA.H1_arxiv_2504_16678_R1.volume_diag_zero` · line 542 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.H1_arxiv_2504_16678_R1.volume_diag_zero : MeasureTheory.volume {p | p.1 = p.2} = 0
```

- `OMA.H1_arxiv_2504_16678_R1.volume_tri_half` · line 552 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.H1_arxiv_2504_16678_R1.volume_tri_half {L : ℝ} (hL : 0 ≤ L) :
  MeasureTheory.volume {p | 0 < p.1 ∧ p.1 ≤ L ∧ 0 ≤ p.2 ∧ p.2 < p.1} = ENNReal.ofReal (L * L / 2)
```

- `OMA.H1_arxiv_2504_16678_R1.vol1D_three_zero_enn` · line 614 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.H1_arxiv_2504_16678_R1.vol1D_three_zero_enn {L₀ L₁ L₂ : ℝ} (h₀ : 0 ≤ L₀) (h₁ : 0 ≤ L₁) (h₂ : 0 ≤ L₂) :
  MeasureTheory.volume {p | ∃ x ∈ Set.Icc 0 L₀, x - p.1 ∈ Set.Icc 0 L₁ ∧ x - p.2 ∈ Set.Icc 0 L₂} =
    ENNReal.ofReal (L₀ * L₁ + L₀ * L₂ + L₁ * L₂)
```

- `OMA.H1_arxiv_2504_16678_R1.vol1D_three_enn` · line 728 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.H1_arxiv_2504_16678_R1.vol1D_three_enn {a₀ b₀ a₁ b₁ a₂ b₂ : ℝ} (h₀ : a₀ ≤ b₀) (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) :
  MeasureTheory.volume {z | ∃ x ∈ Set.Icc a₀ b₀, x - z 0 ∈ Set.Icc a₁ b₁ ∧ x - z 1 ∈ Set.Icc a₂ b₂} =
    ENNReal.ofReal ((b₀ - a₀) * (b₁ - a₁) + (b₀ - a₀) * (b₂ - a₂) + (b₁ - a₁) * (b₂ - a₂))
```

- `OMA.H1_arxiv_2504_16678_R1.convex_interval_of_compact_convex` · line 780 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.H1_arxiv_2504_16678_R1.convex_interval_of_compact_convex {S : Set ℝ} (hSc : IsCompact S) (hSx : Convex ℝ S)
  (hSne : S.Nonempty) : ∃ a b, a ≤ b ∧ S = Set.Icc a b
```

- `OMA.H1_arxiv_2504_16678_R1.volume_add_Icc_fst` · line 794 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.H1_arxiv_2504_16678_R1.volume_add_Icc_fst (K : Set (ℝ × ℝ)) (hKc : IsCompact K) (hKx : Convex ℝ K)
  (hKne : K.Nonempty) {α : ℝ} (hα : 0 ≤ α) :
  ∃ ymin ymax,
    ymin ≤ ymax ∧
      (∀ p ∈ K, ymin ≤ p.2 ∧ p.2 ≤ ymax) ∧
        (∀ y ∈ Set.Icc ymin ymax, ∃ x, (x, y) ∈ K) ∧
          (MeasureTheory.volume {p | ∃ k ∈ K, k.2 = p.2 ∧ p.1 - k.1 ∈ Set.Icc 0 α}).toReal =
            (MeasureTheory.volume K).toReal + (ymax - ymin) * α
```

- `OMA.H1_arxiv_2504_16678_R1.volume_add_Box2` · line 905 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.H1_arxiv_2504_16678_R1.volume_add_Box2 (K : Set (ℝ × ℝ)) (hKc : IsCompact K) (hKx : Convex ℝ K)
  (hKne : K.Nonempty) :
  ∃ xmin xmax ymin ymax,
    xmin ≤ xmax ∧
      ymin ≤ ymax ∧
        ∀ (α β : ℝ),
          0 ≤ α →
            0 ≤ β →
              (MeasureTheory.volume {p | ∃ k ∈ K, p.1 - k.1 ∈ Set.Icc 0 α ∧ p.2 - k.2 ∈ Set.Icc 0 β}).toReal =
                α * β + α * (ymax - ymin) + β * (xmax - xmin) + (MeasureTheory.volume K).toReal
```

- `OMA.H1_arxiv_2504_16678_R1.relativeTranslationVolume_empty_head` · line 1041 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.H1_arxiv_2504_16678_R1.relativeTranslationVolume_empty_head {n : ℕ} (rest : List (Set (Space n))) :
  relativeTranslationVolume (∅ :: rest) = 0
```

- `OMA.H1_arxiv_2504_16678_R1.relativeTranslationVolume_empty_two` · line 1045 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.H1_arxiv_2504_16678_R1.relativeTranslationVolume_empty_two {n : ℕ} (A₀ : Set (Space n)) :
  relativeTranslationVolume [A₀, ∅] = 0
```

- `OMA.H1_arxiv_2504_16678_R1.relativeTranslationVolume_empty_three_mid` · line 1054 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.H1_arxiv_2504_16678_R1.relativeTranslationVolume_empty_three_mid {n : ℕ} (A₀ A₂ : Set (Space n)) :
  relativeTranslationVolume [A₀, ∅, A₂] = 0
```

- `OMA.H1_arxiv_2504_16678_R1.relativeTranslationVolume_empty_three_last` · line 1064 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.H1_arxiv_2504_16678_R1.relativeTranslationVolume_empty_three_last {n : ℕ} (A₀ A₁ : Set (Space n)) :
  relativeTranslationVolume [A₀, A₁, ∅] = 0
```

- `OMA.H1_arxiv_2504_16678_R1.piLinearEquiv_det_ne_zero` · line 1083 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.H1_arxiv_2504_16678_R1.piLinearEquiv_det_ne_zero {n m : ℕ} (Φ : Space n ≃ₗ[ℝ] Space n) :
  LinearMap.det ↑(OMA.H1_arxiv_2504_16678_R1.piLinearEquiv Φ) ≠ 0
```

- `OMA.H1_arxiv_2504_16678_R1.relativeTranslationVolume_linearEquiv_two` · line 1092 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.H1_arxiv_2504_16678_R1.relativeTranslationVolume_linearEquiv_two {n : ℕ} (Φ : Space n ≃ₗ[ℝ] Space n) :
  ∃ c,
    0 < c ∧
      ∀ (B₀ B₁ : Set (Space n)), relativeTranslationVolume [B₀, B₁] = c * relativeTranslationVolume [⇑Φ '' B₀, ⇑Φ '' B₁]
```

- `OMA.H1_arxiv_2504_16678_R1.relativeTranslationVolume_linearEquiv_three` · line 1125 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.H1_arxiv_2504_16678_R1.relativeTranslationVolume_linearEquiv_three {n : ℕ} (Φ : Space n ≃ₗ[ℝ] Space n) :
  ∃ c,
    0 < c ∧
      ∀ (B₀ B₁ B₂ : Set (Space n)),
        relativeTranslationVolume [B₀, B₁, B₂] = c * relativeTranslationVolume [⇑Φ '' B₀, ⇑Φ '' B₁, ⇑Φ '' B₂]
```

- `OMA.H1_arxiv_2504_16678_R1.smul_Box1` · line 1167 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.H1_arxiv_2504_16678_R1.smul_Box1 {a b : ℝ} {s : ℕ} (hs : 1 ≤ s) :
  (fun x => ↑s • x) '' OMA.H1_arxiv_2504_16678_R1.Box1 a b = OMA.H1_arxiv_2504_16678_R1.Box1 (↑s * a) (↑s * b)
```

- `OMA.H1_arxiv_2504_16678_R1.smul_Box2` · line 1183 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.H1_arxiv_2504_16678_R1.smul_Box2 {a₀ b₀ a₁ b₁ : ℝ} {s : ℕ} (hs : 1 ≤ s) :
  (fun x => ↑s • x) '' OMA.H1_arxiv_2504_16678_R1.Box2 a₀ b₀ a₁ b₁ =
    OMA.H1_arxiv_2504_16678_R1.Box2 (↑s * a₀) (↑s * b₀) (↑s * a₁) (↑s * b₁)
```

- `OMA.H1_arxiv_2504_16678_R1.neg_Box2` · line 1207 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.H1_arxiv_2504_16678_R1.neg_Box2 {a₀ b₀ a₁ b₁ : ℝ} :
  (fun x => -x) '' OMA.H1_arxiv_2504_16678_R1.Box2 a₀ b₀ a₁ b₁ = OMA.H1_arxiv_2504_16678_R1.Box2 (-b₀) (-a₀) (-b₁) (-a₁)
```

- `OMA.H1_arxiv_2504_16678_R1.vol_Box1_two` · line 1226 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.H1_arxiv_2504_16678_R1.vol_Box1_two {a₀ b₀ a₁ b₁ : ℝ} (h₀ : a₀ ≤ b₀) (h₁ : a₁ ≤ b₁) :
  relativeTranslationVolume [OMA.H1_arxiv_2504_16678_R1.Box1 a₀ b₀, OMA.H1_arxiv_2504_16678_R1.Box1 a₁ b₁] =
    b₀ - a₀ + (b₁ - a₁)
```

- `OMA.H1_arxiv_2504_16678_R1.vol_Box2_two` · line 1282 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.H1_arxiv_2504_16678_R1.vol_Box2_two {a₀ b₀ c₀ d₀ a₁ b₁ c₁ d₁ : ℝ} (ha₀ : a₀ ≤ b₀) (hc₀ : c₀ ≤ d₀) (ha₁ : a₁ ≤ b₁)
  (hc₁ : c₁ ≤ d₁) :
  relativeTranslationVolume [OMA.H1_arxiv_2504_16678_R1.Box2 a₀ b₀ c₀ d₀, OMA.H1_arxiv_2504_16678_R1.Box2 a₁ b₁ c₁ d₁] =
    (b₀ - a₀ + (b₁ - a₁)) * (d₀ - c₀ + (d₁ - c₁))
```

- `OMA.H1_arxiv_2504_16678_R1.vol_Box2_three` · line 1330 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.H1_arxiv_2504_16678_R1.vol_Box2_three {a₀ b₀ c₀ d₀ a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℝ} (ha₀ : a₀ ≤ b₀) (hc₀ : c₀ ≤ d₀)
  (ha₁ : a₁ ≤ b₁) (hc₁ : c₁ ≤ d₁) (ha₂ : a₂ ≤ b₂) (hc₂ : c₂ ≤ d₂) :
  relativeTranslationVolume
      [OMA.H1_arxiv_2504_16678_R1.Box2 a₀ b₀ c₀ d₀, OMA.H1_arxiv_2504_16678_R1.Box2 a₁ b₁ c₁ d₁,
        OMA.H1_arxiv_2504_16678_R1.Box2 a₂ b₂ c₂ d₂] =
    ((b₀ - a₀) * (b₁ - a₁) + (b₀ - a₀) * (b₂ - a₂) + (b₁ - a₁) * (b₂ - a₂)) *
      ((d₀ - c₀) * (d₁ - c₁) + (d₀ - c₀) * (d₂ - c₂) + (d₁ - c₁) * (d₂ - c₂))
```

- `OMA.H1_arxiv_2504_16678_R1.polytope_dim1_box` · line 1458 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.H1_arxiv_2504_16678_R1.polytope_dim1_box (P : Polytope 1) :
  ↑P = ∅ ∨ ∃ a b, a ≤ b ∧ ↑P = OMA.H1_arxiv_2504_16678_R1.Box1 a b
```

- `OMA.H1_arxiv_2504_16678_R1.vectorSpan_image` · line 1512 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.H1_arxiv_2504_16678_R1.vectorSpan_image (Φ : Space 2 →ₗ[ℝ] Space 2) (s : Set (Space 2)) :
  vectorSpan ℝ (⇑Φ '' s) = Submodule.map Φ (vectorSpan ℝ s)
```

- `OMA.H1_arxiv_2504_16678_R1.exists_coord_equiv_of_spanningLines` · line 1523 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.H1_arxiv_2504_16678_R1.exists_coord_equiv_of_spanningLines {E : Lines 2} (hE : spanningLines E)
  (hEcard : Finset.card E = 2) :
  ∃ L₀ L₁ f₀ f₁,
    L₀ ≠ L₁ ∧
      E = {L₀, L₁} ∧
        Module.finrank ℝ ↥L₀ = 1 ∧
          Module.finrank ℝ ↥L₁ = 1 ∧
            f₀ ∈ L₀ ∧
              f₀ ≠ 0 ∧
                f₁ ∈ L₁ ∧ f₁ ≠ 0 ∧ LinearIndependent ℝ ![f₀, f₁] ∧ ∃ Φ, ∀ (x : Space 2), Φ x = ![dot f₀ x, dot f₁ x]
```

- `OMA.H1_arxiv_2504_16678_R1.top_right_corner_mem` · line 1611 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.H1_arxiv_2504_16678_R1.top_right_corner_mem (s' : Finset (Space 2)) (hs' : s'.Nonempty)
  (hface :
    ∀ (u : Space 2),
      u ≠ 0 →
        (∃ a,
            (∀ x ∈ (convexHull ℝ) ↑s', dot u x ≤ a) ∧
              {x | x ∈ (convexHull ℝ) ↑s' ∧ dot u x = a}.Nonempty ∧
                Module.finrank ℝ ↥(affineSpan ℝ {x | x ∈ (convexHull ℝ) ↑s' ∧ dot u x = a}).direction = 1) →
          u 0 = 0 ∨ u 1 = 0) :
  ![s'.sup' hs' fun p => p 0, s'.sup' hs' fun p => p 1] ∈ (convexHull ℝ) ↑s'
```

- `OMA.H1_arxiv_2504_16678_R1.corner_mem_of_signs` · line 1724 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.H1_arxiv_2504_16678_R1.corner_mem_of_signs (s' : Finset (Space 2)) (hs' : s'.Nonempty)
  (hface :
    ∀ (u : Space 2),
      u ≠ 0 →
        (∃ a,
            (∀ x ∈ (convexHull ℝ) ↑s', dot u x ≤ a) ∧
              {x | x ∈ (convexHull ℝ) ↑s' ∧ dot u x = a}.Nonempty ∧
                Module.finrank ℝ ↥(affineSpan ℝ {x | x ∈ (convexHull ℝ) ↑s' ∧ dot u x = a}).direction = 1) →
          u 0 = 0 ∨ u 1 = 0)
  (σ₀ σ₁ : ℝ) (hσ₀ : σ₀ = 1 ∨ σ₀ = -1) (hσ₁ : σ₁ = 1 ∨ σ₁ = -1) :
  ![if σ₀ = 1 then s'.sup' hs' fun p => p 0 else s'.inf' hs' fun p => p 0,
      if σ₁ = 1 then s'.sup' hs' fun p => p 1 else s'.inf' hs' fun p => p 1] ∈
    (convexHull ℝ) ↑s'
```

- `OMA.H1_arxiv_2504_16678_R1.polytope_dim2_box` · line 1878 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.H1_arxiv_2504_16678_R1.polytope_dim2_box (L₀ L₁ : Submodule ℝ (Space 2)) (f₀ f₁ : Space 2)
  (hL₀ : Module.finrank ℝ ↥L₀ = 1) (hL₁ : Module.finrank ℝ ↥L₁ = 1) (hf₀L : f₀ ∈ L₀) (hf₀nz : f₀ ≠ 0) (hf₁L : f₁ ∈ L₁)
  (hf₁nz : f₁ ≠ 0) (hli : LinearIndependent ℝ ![f₀, f₁]) (Φ : Space 2 ≃ₗ[ℝ] Space 2)
  (hΦ : ∀ (x : Space 2), Φ x = ![dot f₀ x, dot f₁ x]) (P : Polytope 2) (hP : supportedBy {L₀, L₁} P) :
  ↑P = ∅ ∨ ∃ a₀ b₀ a₁ b₁, a₀ ≤ b₀ ∧ a₁ ≤ b₁ ∧ ⇑Φ '' ↑P = OMA.H1_arxiv_2504_16678_R1.Box2 a₀ b₀ a₁ b₁
```

- `OMA.H1_arxiv_2504_16678_R1.coneRepresentative_dim2_pos` · line 2049 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.H1_arxiv_2504_16678_R1.coneRepresentative_dim2_pos (L₀ L₁ : Submodule ℝ (Space 2)) (f₀ f₁ : Space 2)
  (hL₀ : Module.finrank ℝ ↥L₀ = 1) (hL₁ : Module.finrank ℝ ↥L₁ = 1) (hf₀L : f₀ ∈ L₀) (hf₀nz : f₀ ≠ 0) (hf₁L : f₁ ∈ L₁)
  (hf₁nz : f₁ ≠ 0) (hli : LinearIndependent ℝ ![f₀, f₁]) (Φ : Space 2 ≃ₗ[ℝ] Space 2)
  (hΦ : ∀ (x : Space 2), Φ x = ![dot f₀ x, dot f₁ x]) (P : Polytope 2) (hP : coneRepresentative {L₀, L₁} P) :
  ∃ a₀ b₀ a₁ b₁, a₀ < b₀ ∧ a₁ < b₁ ∧ ⇑Φ '' ↑P = OMA.H1_arxiv_2504_16678_R1.Box2 a₀ b₀ a₁ b₁
```

- `OMA.H1_arxiv_2504_16678_R1.HasBox2.nonneg` · line 2134 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.H1_arxiv_2504_16678_R1.HasBox2.nonneg {Φ : Space 2 ≃ₗ[ℝ] Space 2} {A : Set (Space 2)} {u v : ℝ}
  (h : OMA.H1_arxiv_2504_16678_R1.HasBox2 Φ A u v) : 0 ≤ u ∧ 0 ≤ v
```

- `OMA.H1_arxiv_2504_16678_R1.HasBox2.neg` · line 2140 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.H1_arxiv_2504_16678_R1.HasBox2.neg {Φ : Space 2 ≃ₗ[ℝ] Space 2} {A : Set (Space 2)} {u v : ℝ}
  (h : OMA.H1_arxiv_2504_16678_R1.HasBox2 Φ A u v) : OMA.H1_arxiv_2504_16678_R1.HasBox2 Φ ((fun x => -x) '' A) u v
```

- `OMA.H1_arxiv_2504_16678_R1.scalarProduct_dim2_one` · line 2154 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.H1_arxiv_2504_16678_R1.scalarProduct_dim2_one (A : Set (Space 2)) :
  scalarProduct [(0, A)] = if A.Nonempty then 1 else 0
```

- `OMA.H1_arxiv_2504_16678_R1.scalarProduct_dim1_one` · line 2177 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.H1_arxiv_2504_16678_R1.scalarProduct_dim1_one (A : Set (Space 1)) :
  scalarProduct [(0, A)] = if A.Nonempty then 1 else 0
```

- `OMA.H1_arxiv_2504_16678_R1.scalarProduct_dim2_two` · line 2199 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.H1_arxiv_2504_16678_R1.scalarProduct_dim2_two (Φ : Space 2 ≃ₗ[ℝ] Space 2) (c₂ : ℝ)
  (hc₂ :
    ∀ (B₀ B₁ : Set (Space 2)), relativeTranslationVolume [B₀, B₁] = c₂ * relativeTranslationVolume [⇑Φ '' B₀, ⇑Φ '' B₁])
  {A₀ A₁ : Set (Space 2)} {u₀ v₀ u₁ v₁ : ℝ} (h₀ : OMA.H1_arxiv_2504_16678_R1.HasBox2 Φ A₀ u₀ v₀)
  (h₁ : OMA.H1_arxiv_2504_16678_R1.HasBox2 Φ A₁ u₁ v₁) : scalarProduct [(1, A₀), (1, A₁)] = c₂ * (u₀ * v₁ + v₀ * u₁)
```

- `OMA.H1_arxiv_2504_16678_R1.scalarProduct_dim2_three` · line 2263 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.H1_arxiv_2504_16678_R1.scalarProduct_dim2_three (Φ : Space 2 ≃ₗ[ℝ] Space 2) (c₃ : ℝ)
  (hc₃ :
    ∀ (B₀ B₁ B₂ : Set (Space 2)),
      relativeTranslationVolume [B₀, B₁, B₂] = c₃ * relativeTranslationVolume [⇑Φ '' B₀, ⇑Φ '' B₁, ⇑Φ '' B₂])
  {A₀ A₁ A₂ : Set (Space 2)} {u₀ v₀ u₁ v₁ u₂ v₂ : ℝ} (h₀ : OMA.H1_arxiv_2504_16678_R1.HasBox2 Φ A₀ u₀ v₀)
  (h₁ : OMA.H1_arxiv_2504_16678_R1.HasBox2 Φ A₁ u₁ v₁) (h₂ : OMA.H1_arxiv_2504_16678_R1.HasBox2 Φ A₂ u₂ v₂) :
  scalarProduct [(1, A₀), (1, A₁), (2, A₂)] = c₃ * (u₀ * v₁ + v₀ * u₁) * (u₂ * v₂)
```

- `OMA.H1_arxiv_2504_16678_R1.scalarProduct_dim2_arbitrary_Q` · line 2392 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.H1_arxiv_2504_16678_R1.scalarProduct_dim2_arbitrary_Q (Φ : Space 2 ≃ₗ[ℝ] Space 2) (c₂ : ℝ)
  (hc₂ :
    ∀ (B₀ B₁ : Set (Space 2)), relativeTranslationVolume [B₀, B₁] = c₂ * relativeTranslationVolume [⇑Φ '' B₀, ⇑Φ '' B₁])
  (Q : Polytope 2) :
  ∃ w₀ w₁,
    ∀ {A₀ : Set (Space 2)} {u₀ v₀ : ℝ},
      OMA.H1_arxiv_2504_16678_R1.HasBox2 Φ A₀ u₀ v₀ → scalarProduct [(1, A₀), (1, ↑Q)] = c₂ * (u₀ * w₁ + v₀ * w₀)
```

- `OMA.H1_arxiv_2504_16678_R1.list_map_sum_lin` · line 2604 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.H1_arxiv_2504_16678_R1.list_map_sum_lin.{u_1} {α : Type u_1} (L : List α) (f g : α → ℝ) (c₁ c₂ : ℝ) :
  (List.map (fun a => c₁ * f a + c₂ * g a) L).sum = c₁ * (List.map f L).sum + c₂ * (List.map g L).sum
```

- `OMA.H1_arxiv_2504_16678_R1.list_map_sum_mul_const` · line 2611 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.H1_arxiv_2504_16678_R1.list_map_sum_mul_const.{u_1} {α : Type u_1} (L : List α) (f : α → ℝ) (c : ℝ) :
  (List.map (fun a => c * f a) L).sum = c * (List.map f L).sum
```

- `OMA.H1_arxiv_2504_16678_R1.list_map_sum_mul_right` · line 2617 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.H1_arxiv_2504_16678_R1.list_map_sum_mul_right.{u_1} {α : Type u_1} (L : List α) (f : α → ℝ) (c : ℝ) :
  (List.map (fun a => f a * c) L).sum = (List.map f L).sum * c
```

- `OMA.H1_arxiv_2504_16678_R1.list_map_sum_double` · line 2623 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.H1_arxiv_2504_16678_R1.list_map_sum_double.{u_1} {α : Type u_1} (L : List α) (f : α → ℝ) (c : ℝ) :
  (List.map (fun a => (List.map (fun b => f a * f b * c) L).sum) L).sum = c * ((List.map f L).sum * (List.map f L).sum)
```

- `OMA.H1_arxiv_2504_16678_R1.main_n1` · line 2657 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.H1_arxiv_2504_16678_R1.main_n1 (E : Lines 1) (_hE : spanningLines E) (hEcard : Finset.card E = 1) (k : ℕ)
  (hk : k ≤ 1 / 2) (C₀ : Polytope 1) (_hC₀ : coneRepresentative E C₀) (C : Fin (1 - 2 * k) → Polytope 1)
  (hC : ∀ (i : Fin (1 - 2 * k)), coneRepresentative E (C i)) :
  (∀ (x : Combination 1 k), allowedCombination E x → vanishesAfter x (List.ofFn C) → vanishesAfter x []) ∧
    ∀ (x : Combination 1 k),
      allowedCombination E x →
        vanishesAfter x (C₀ :: List.ofFn C) →
          0 ≤ hodgeValue x (List.ofFn C) ∧ (hodgeValue x (List.ofFn C) = 0 ↔ vanishesAfter x [])
```

- `OMA.H1_arxiv_2504_16678_R1.main_n2_k0` · line 2747 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.H1_arxiv_2504_16678_R1.main_n2_k0 (E : Lines 2) (hE : spanningLines E) (hEcard : Finset.card E = 2)
  (C₀ : Polytope 2) (hC₀ : coneRepresentative E C₀) (C : Fin (2 - 2 * 0) → Polytope 2)
  (hC : ∀ (i : Fin (2 - 2 * 0)), coneRepresentative E (C i)) :
  (∀ (x : Combination 2 0), allowedCombination E x → vanishesAfter x (List.ofFn C) → vanishesAfter x []) ∧
    ∀ (x : Combination 2 0),
      allowedCombination E x →
        vanishesAfter x (C₀ :: List.ofFn C) →
          0 ≤ hodgeValue x (List.ofFn C) ∧ (hodgeValue x (List.ofFn C) = 0 ↔ vanishesAfter x [])
```

- `OMA.H1_arxiv_2504_16678_R1.main_n2_k1` · line 2826 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.H1_arxiv_2504_16678_R1.main_n2_k1 (E : Lines 2) (hE : spanningLines E) (hEcard : Finset.card E = 2)
  (C₀ : Polytope 2) (hC₀ : coneRepresentative E C₀) (C : Fin (2 - 2 * 1) → Polytope 2) :
  (∀ (x : Combination 2 1), allowedCombination E x → vanishesAfter x (List.ofFn C) → vanishesAfter x []) ∧
    ∀ (x : Combination 2 1),
      allowedCombination E x →
        vanishesAfter x (C₀ :: List.ofFn C) →
          0 ≤ hodgeValue x (List.ofFn C) ∧ (hodgeValue x (List.ofFn C) = 0 ↔ vanishesAfter x [])
```

- `OMA.lowDim1` · line 3015 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.lowDim1 : H1
```

- `PlanarArea.penalty` · line 3060 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PlanarArea.penalty {K : Set PlanarArea.V} (hc : IsCompact K) (hne : K.Nonempty) (a d : PlanarArea.V → ℝ)
  (ha : Continuous a) (hd : Continuous d) (ha0 : ∀ p ∈ K, 0 ≤ a p) (hd0 : ∀ p ∈ K, 0 ≤ d p) (hz : ∃ p ∈ K, a p = 0)
  (m : ℝ) (hm : ∃ p ∈ K, d p = 0 ∧ a p = m) (hmin : ∀ p ∈ K, d p = 0 → m ≤ a p) (f : ℝ → ℝ)
  (hf : ∀ (t : ℝ), 0 ≤ t → ∃ p ∈ K, d p = f t ∧ ∀ q ∈ K, a p + t * d p ≤ a q + t * d q) :
  MeasureTheory.Integrable f PlanarArea.ray ∧ ∫ (t : ℝ), f t ∂PlanarArea.ray = m
```

- `PlanarArea.Body.cp` · line 3163 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PlanarArea.Body.cp {K : Set PlanarArea.V} (self : PlanarArea.Body K) : IsCompact K
```

- `PlanarArea.Body.cv` · line 3164 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PlanarArea.Body.cv {K : Set PlanarArea.V} (self : PlanarArea.Body K) : Convex ℝ K
```

- `PlanarArea.Body.ne` · line 3165 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PlanarArea.Body.ne {K : Set PlanarArea.V} (self : PlanarArea.Body K) : K.Nonempty
```

- `PlanarArea.attain` · line 3171 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PlanarArea.attain {K : Set PlanarArea.V} (hc : IsCompact K) (hne : K.Nonempty) {f : PlanarArea.V → ℝ}
  (hf : Continuous f) : (∃ p ∈ K, f p = PlanarArea.peak K f) ∧ ∀ q ∈ K, f q ≤ PlanarArea.peak K f
```

- `PlanarArea.Body.ex` · line 3186 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PlanarArea.Body.ex {K : Set PlanarArea.V} (b : PlanarArea.Body K) (s : ℝ) :
  (∃ p ∈ K, s * p 0 = PlanarArea.edge K s) ∧ ∀ q ∈ K, s * q 0 ≤ PlanarArea.edge K s
```

- `PlanarArea.Body.ey` · line 3190 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PlanarArea.Body.ey {K : Set PlanarArea.V} (b : PlanarArea.Body K) (v : ℝ) :
  (∃ p ∈ K, v * p 1 = PlanarArea.roof K v) ∧ ∀ q ∈ K, v * q 1 ≤ PlanarArea.roof K v
```

- `PlanarArea.Body.mem` · line 3194 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PlanarArea.Body.mem {K : Set PlanarArea.V} (b : PlanarArea.Body K) {p : PlanarArea.V} (hp : p ∈ K) :
  p 0 ∈ PlanarArea.base K
```

- `PlanarArea.Body.bounds` · line 3197 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PlanarArea.Body.bounds {K : Set PlanarArea.V} (b : PlanarArea.Body K) : -PlanarArea.edge K (-1) ≤ PlanarArea.edge K 1
```

- `PlanarArea.Body.slice` · line 3201 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PlanarArea.Body.slice {K : Set PlanarArea.V} (b : PlanarArea.Body K) {x : ℝ} (hx : x ∈ PlanarArea.base K) :
  ∃ p ∈ K, p 0 = x
```

- `PlanarArea.Body.trace` · line 3213 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PlanarArea.Body.trace {K : Set PlanarArea.V} (b : PlanarArea.Body K) (s v : ℝ) : ∃ X, PlanarArea.Supports K s v X
```

- `PlanarArea.Supports.mono` · line 3218 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PlanarArea.Supports.mono {K : Set PlanarArea.V} {s v : ℝ} {X : ℝ → ℝ} (h : PlanarArea.Supports K s v X) :
  Monotone fun t => s * X t
```

- `PlanarArea.bridge` · line 3230 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PlanarArea.bridge {K : Set PlanarArea.V} (b : PlanarArea.Body K) {p q : PlanarArea.V} (hp : p ∈ K) (hq : q ∈ K)
  {s x : ℝ} (h : s * p 0 ≤ x) (h' : x ≤ s * q 0) (v t z : ℝ) (h₁ : z ≤ v * p 1 + t * (s * p 0))
  (h₂ : z ≤ v * q 1 + t * (s * q 0)) : ∃ r ∈ K, s * r 0 = x ∧ z ≤ v * r 1 + t * x
```

- `PlanarArea.Body.side` · line 3248 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PlanarArea.Body.side {K : Set PlanarArea.V} (b : PlanarArea.Body K) {x : ℝ} (hx : x ∈ PlanarArea.base K) (s v : ℝ) :
  (∃ p ∈ K, s * x ≤ s * p 0 ∧ v * p 1 = PlanarArea.cut K s v x) ∧
    ∀ p ∈ K, s * x ≤ s * p 0 → v * p 1 ≤ PlanarArea.cut K s v x
```

- `PlanarArea.side_integral` · line 3259 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PlanarArea.side_integral {K : Set PlanarArea.V} (b : PlanarArea.Body K) {s v x : ℝ} {X : ℝ → ℝ}
  (h : PlanarArea.Supports K s v X) (hx : x ∈ PlanarArea.base K) :
  MeasureTheory.Integrable (PlanarArea.hinge s X x) PlanarArea.ray ∧
    ∫ (t : ℝ), PlanarArea.hinge s X x t ∂PlanarArea.ray = PlanarArea.roof K v - PlanarArea.cut K s v x
```

- `PlanarArea.triangle_integral` · line 3296 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PlanarArea.triangle_integral {a b c s : ℝ} (hc : c ∈ Set.Icc a b) (hs : s = 1 ∨ s = -1) :
  ∫ (x : ℝ) in Set.Icc a b, max (s * x - s * c) 0 = (if s = 1 then b - c else c - a) ^ 2 / 2
```

- `PlanarArea.corner` · line 3331 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PlanarArea.corner {K : Set PlanarArea.V} (b : PlanarArea.Body K) {s v : ℝ} {X : ℝ → ℝ} (h : PlanarArea.Supports K s v X)
  (hs : s = 1 ∨ s = -1) (hv : v = 1 ∨ v = -1) :
  MeasureTheory.IntegrableOn (PlanarArea.loss K s v) (PlanarArea.base K) MeasureTheory.volume ∧
    ∃ D,
      (∀ᵐ (t : ℝ) ∂PlanarArea.ray, ↑↑D t = PlanarArea.edge K s - s * X t) ∧
        ∫ (x : ℝ) in PlanarArea.base K, PlanarArea.loss K s v x = inner ℝ D D / 2
```

- `PlanarArea.fibers` · line 3394 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PlanarArea.fibers {α : Type} [MeasureTheory.MeasureSpace α] [TopologicalSpace α] [BorelSpace α]
  [SecondCountableTopology α] [T2Space α] [MeasureTheory.SigmaFinite MeasureTheory.volume]
  [MeasureTheory.IsLocallyFiniteMeasure MeasureTheory.volume] {S : Set (α × α)} (hc : IsCompact S) :
  MeasureTheory.Integrable (fun x => MeasureTheory.volume.real (Prod.mk x ⁻¹' S)) MeasureTheory.volume ∧
    ∫ (x : α), MeasureTheory.volume.real (Prod.mk x ⁻¹' S) =
      MeasureTheory.volume.real (⇑MeasurableEquiv.finTwoArrow ⁻¹' S)
```

- `PlanarArea.Body.vert` · line 3414 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PlanarArea.Body.vert {K : Set PlanarArea.V} (b : PlanarArea.Body K) {x : ℝ} (hx : x ∈ PlanarArea.base K) (v : ℝ) :
  (∃ p ∈ K, p 0 = x ∧ v * p 1 = PlanarArea.level K v x) ∧ ∀ p ∈ K, p 0 = x → v * p 1 ≤ PlanarArea.level K v x
```

- `PlanarArea.sliced` · line 3439 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PlanarArea.sliced {K : Set PlanarArea.V} (b : PlanarArea.Body K) :
  PlanarArea.area K = ∫ (x : ℝ) in PlanarArea.base K, PlanarArea.level K 1 x + PlanarArea.level K (-1) x
```

- `PlanarArea.sign_ok` · line 3492 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PlanarArea.sign_ok (i : Bool) : PlanarArea.sg i = 1 ∨ PlanarArea.sg i = -1
```

- `PlanarArea.Body.model` · line 3505 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PlanarArea.Body.model {K : Set PlanarArea.V} (b : PlanarArea.Body K) : ∃ u, PlanarArea.Models K u
```

- `PlanarArea.Body.models` · line 3517 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PlanarArea.Body.models {K : Set PlanarArea.V} (b : PlanarArea.Body K) : PlanarArea.Models K (PlanarArea.coords K)
```

- `PlanarArea.area_form` · line 3521 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PlanarArea.area_form {K : Set PlanarArea.V} (b : PlanarArea.Body K) {u : PlanarArea.Coord}
  (hu : PlanarArea.Models K u) : PlanarArea.form u u = 2 * PlanarArea.area K
```

- `PlanarArea.sym` · line 3556 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PlanarArea.sym (x y : PlanarArea.Coord) : PlanarArea.form x y = PlanarArea.form y x
```

- `PlanarArea.fzero` · line 3562 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PlanarArea.fzero (x : PlanarArea.Coord) : PlanarArea.form 0 x = 0
```

- `PlanarArea.fadd` · line 3564 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PlanarArea.fadd (x y z : PlanarArea.Coord) : PlanarArea.form (x + y) z = PlanarArea.form x z + PlanarArea.form y z
```

- `PlanarArea.fscale` · line 3568 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PlanarArea.fscale (a : ℝ) (x y : PlanarArea.Coord) : PlanarArea.form (a • x) y = a * PlanarArea.form x y
```

- `PlanarArea.Body.flip` · line 3583 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PlanarArea.Body.flip {K : Set PlanarArea.V} (h : PlanarArea.Body K) : PlanarArea.Body (-K)
```

- `PlanarArea.Body.scale` · line 3585 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PlanarArea.Body.scale {K : Set PlanarArea.V} (h : PlanarArea.Body K) (a : ℝ) : PlanarArea.Body (a • K)
```

- `PlanarArea.Body.plus` · line 3588 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PlanarArea.Body.plus {K L : Set PlanarArea.V} (h : PlanarArea.Body K) (g : PlanarArea.Body L) : PlanarArea.Body (K + L)
```

- `PlanarArea.peak_mix` · line 3591 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PlanarArea.peak_mix {K L : Set PlanarArea.V} {a c : ℝ} (h : PlanarArea.Body K) (g : PlanarArea.Body L) (ha : 0 ≤ a)
  (hc : 0 ≤ c) (s : ℝ) (j : Fin 2) :
  (PlanarArea.peak (a • K + c • L) fun p => s * p j) =
    (a * PlanarArea.peak K fun p => s * p j) + c * PlanarArea.peak L fun p => s * p j
```

- `PlanarArea.mix` · line 3614 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PlanarArea.mix {K L : Set PlanarArea.V} {a c : ℝ} (h : PlanarArea.Body K) (g : PlanarArea.Body L) (ha : 0 ≤ a)
  (hc : 0 ≤ c) : PlanarArea.Models (a • K + c • L) (a • PlanarArea.coords K + c • PlanarArea.coords L)
```

- `PlanarArea.expand` · line 3649 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PlanarArea.expand (a c : ℝ) (x y : PlanarArea.Coord) :
  PlanarArea.form (a • x + c • y) (a • x + c • y) =
    a ^ 2 * PlanarArea.form x x + 2 * a * c * PlanarArea.form x y + c ^ 2 * PlanarArea.form y y
```

- `PlanarArea.mixed_area` · line 3656 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PlanarArea.mixed_area {K L : Set PlanarArea.V} {a c : ℝ} (h : PlanarArea.Body K) (g : PlanarArea.Body L) (ha : 0 ≤ a)
  (hc : 0 ≤ c) :
  PlanarArea.area (a • K + c • L) =
    a ^ 2 * PlanarArea.area K + a * c * PlanarArea.form (PlanarArea.coords K) (PlanarArea.coords L) +
      c ^ 2 * PlanarArea.area L
```

- `PlanarArea.area_neg` · line 3662 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PlanarArea.area_neg {K : Set PlanarArea.V} (h : IsCompact K) : PlanarArea.area (-K) = PlanarArea.area K
```

- `PlanarArea.form_neg` · line 3665 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PlanarArea.form_neg {K L : Set PlanarArea.V} (h : PlanarArea.Body K) (g : PlanarArea.Body L) :
  PlanarArea.form (PlanarArea.coords (-K)) (PlanarArea.coords (-L)) =
    PlanarArea.form (PlanarArea.coords K) (PlanarArea.coords L)
```

- `PlanarArea.sample_pos` · line 3690 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PlanarArea.sample_pos (i : PlanarArea.T) : 0 < PlanarArea.sample i
```

- `PlanarArea.weights` · line 3693 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PlanarArea.weights (i : PlanarArea.T) :
  PlanarArea.wt 0 i = ![3, -3, 1] i ∧
    PlanarArea.wt 1 i = ![-5 / 2, 4, -3 / 2] i ∧ PlanarArea.wt 2 i = ![1 / 2, -1, 1 / 2] i
```

- `PlanarArea.extract` · line 3718 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PlanarArea.extract (A B C : ℝ) :
  ∑ i, PlanarArea.wt 2 i * (A + PlanarArea.sample i * B + PlanarArea.sample i ^ 2 * C) = C
```

- `PlanarArea.step` · line 3729 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PlanarArea.step (d : ℕ) (K : Set PlanarArea.V) (l : List (Factor 2)) (F : List (Set PlanarArea.V) → ℝ) :
  PlanarArea.probe ((d, K) :: l) F =
    ∑ i, PlanarArea.wt d i * PlanarArea.probe l fun r => F (PlanarArea.sample i • K :: r)
```

- `PlanarArea.stop` · line 3738 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PlanarArea.stop (F : List (Set PlanarArea.V) → ℝ) : PlanarArea.probe [] F = F []
```

- `PlanarArea.scalar_one` · line 3741 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PlanarArea.scalar_one (Q : Set PlanarArea.V) : scalarProduct [(0, Q)] = if Q.Nonempty then 1 else 0
```

- `PlanarArea.nice` · line 3771 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PlanarArea.nice (P : Polytope 2) : PlanarArea.Nice ↑P
```

- `PlanarArea.Nice.neg` · line 3777 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PlanarArea.Nice.neg {K : Set PlanarArea.V} (h : PlanarArea.Nice K) : PlanarArea.Nice (-K)
```

- `PlanarArea.Nice.scale` · line 3778 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PlanarArea.Nice.scale {K : Set PlanarArea.V} (h : PlanarArea.Nice K) (a : ℝ) : PlanarArea.Nice (a • K)
```

- `PlanarArea.coord_empty` · line 3779 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PlanarArea.coord_empty : PlanarArea.coords ∅ = 0
```

- `PlanarArea.diff_eq` · line 3782 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PlanarArea.diff_eq (K L : Set PlanarArea.V) : K - L = K + -L
```

- `PlanarArea.diff_mem` · line 3791 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PlanarArea.diff_mem {K L : Set PlanarArea.V} (z : PlanarArea.V) : z ∈ K - L ↔ ∃ x ∈ K, x - z ∈ L
```

- `PlanarArea.compact_sub` · line 3799 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PlanarArea.compact_sub {K L : Set PlanarArea.V} (h : PlanarArea.Nice K) (g : PlanarArea.Nice L) : IsCompact (K - L)
```

- `PlanarArea.two` · line 3803 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PlanarArea.two {K L : Set PlanarArea.V} (h : PlanarArea.Nice K) (g : PlanarArea.Nice L) :
  relativeTranslationVolume [K, L] = PlanarArea.area (K - L)
```

- `PlanarArea.scalar_two` · line 3818 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PlanarArea.scalar_two {K L : Set PlanarArea.V} (h : PlanarArea.Nice K) (g : PlanarArea.Nice L) :
  scalarProduct [(1, K), (1, L)] = PlanarArea.form (PlanarArea.coords K) (PlanarArea.coords (-L))
```

- `PlanarArea.scalar_reflect` · line 3838 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PlanarArea.scalar_reflect {K L : Set PlanarArea.V} (h : PlanarArea.Nice K) (g : PlanarArea.Nice L) :
  scalarProduct [(1, -K), (1, L)] = PlanarArea.form (PlanarArea.coords K) (PlanarArea.coords L)
```

- `PlanarArea.sections` · line 3849 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PlanarArea.sections {K L : Set PlanarArea.V} (h : PlanarArea.Nice K) (g : PlanarArea.Nice L) (z : PlanarArea.V) :
  PlanarArea.Nice (PlanarArea.sectionAt K L z)
```

- `PlanarArea.three` · line 3858 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PlanarArea.three {K L Q : Set PlanarArea.V} (h : PlanarArea.Nice K) (g : PlanarArea.Nice L) (q : PlanarArea.Nice Q) :
  MeasureTheory.Integrable (fun z => PlanarArea.area (PlanarArea.sectionAt K L z - Q)) MeasureTheory.volume ∧
    ∫ (z : PlanarArea.V), PlanarArea.area (PlanarArea.sectionAt K L z - Q) = relativeTranslationVolume [K, L, Q]
```

- `PlanarArea.projected_slice` · line 3894 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PlanarArea.projected_slice {K L Q : Set PlanarArea.V} (h : PlanarArea.Nice K) (g : PlanarArea.Nice L)
  (q : PlanarArea.Body Q) (z : PlanarArea.V) :
  ∑ i, PlanarArea.wt 2 i * PlanarArea.area (PlanarArea.sectionAt K L z - PlanarArea.sample i • Q) =
    (K - L).indicator (fun x => PlanarArea.area Q) z
```

- `PlanarArea.projected_three` · line 3915 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PlanarArea.projected_three {K L Q : Set PlanarArea.V} (h : PlanarArea.Nice K) (g : PlanarArea.Nice L)
  (q : PlanarArea.Body Q) :
  ∑ i, PlanarArea.wt 2 i * relativeTranslationVolume [K, L, PlanarArea.sample i • Q] =
    relativeTranslationVolume [K, L] * PlanarArea.area Q
```

- `PlanarArea.scalar_three` · line 3928 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PlanarArea.scalar_three {K L Q : Set PlanarArea.V} (h : PlanarArea.Nice K) (g : PlanarArea.Nice L)
  (q : PlanarArea.Body Q) :
  scalarProduct [(1, K), (1, L), (2, Q)] =
    PlanarArea.form (PlanarArea.coords K) (PlanarArea.coords (-L)) * PlanarArea.area Q
```

- `PlanarArea.annihilate` · line 3942 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PlanarArea.annihilate {S : Set PlanarArea.V} {u : PlanarArea.V} {a : ℝ} (he : ∀ p ∈ S, dot u p = a) {w : PlanarArea.V}
  (hw : w ∈ vectorSpan ℝ S) : u ⬝ᵥ w = 0
```

- `PlanarArea.cone_pos` · line 3955 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PlanarArea.cone_pos {E : Lines 2} (hs : spanningLines E) (hn : 2 < Finset.card E) {P : Polytope 2}
  (h : coneRepresentative E P) : PlanarArea.Body ↑P ∧ 0 < PlanarArea.area ↑P
```

- `PlanarArea.reflection` · line 4009 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PlanarArea.reflection (P : Polytope 2) : ∃ Q, ↑Q = -↑P
```

- `PlanarArea.zero_width` · line 4022 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PlanarArea.zero_width {x : PlanarArea.Coord} (hx : x.1 = 0) : PlanarArea.form x x ≤ 0
```

- `PlanarArea.width_pos` · line 4027 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PlanarArea.width_pos {K : Set PlanarArea.V} (b : PlanarArea.Body K) (h : 0 < PlanarArea.area K) :
  0 < (PlanarArea.coords K).1
```

- `PlanarArea.index_one` · line 4037 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PlanarArea.index_one (x y : PlanarArea.Coord) :
  y.1 ^ 2 * PlanarArea.form x x + 2 * y.1 * -x.1 * PlanarArea.form x y + (-x.1) ^ 2 * PlanarArea.form y y ≤ 0
```

- `PlanarArea.positive_pair` · line 4043 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PlanarArea.positive_pair {K L : Set PlanarArea.V} (b : PlanarArea.Body K) (d : PlanarArea.Body L)
  (hk : 0 < PlanarArea.area K) (hl : 0 < PlanarArea.area L) :
  0 < PlanarArea.form (PlanarArea.coords K) (PlanarArea.coords L)
```

- `PlanarArea.primitive` · line 4056 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PlanarArea.primitive {x y : PlanarArea.Coord} (hy : 0 < PlanarArea.form y y) (h : PlanarArea.form x y = 0) :
  PlanarArea.form x x ≤ 0 ∧ (PlanarArea.form x x = 0 → x = 0)
```

- `PlanarArea.degree_zero` · line 4088 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PlanarArea.degree_zero (A B : Polytope 2) (ha : PlanarArea.Body ↑A) (hb : PlanarArea.Body ↑B)
  (pa : 0 < PlanarArea.area ↑A) (pb : 0 < PlanarArea.area ↑B) (x : Combination 2 0) :
  (vanishesAfter x [A, B] → vanishesAfter x []) ∧
    0 ≤ hodgeValue x [A, B] ∧ (hodgeValue x [A, B] = 0 ↔ vanishesAfter x [])
```

- `PlanarArea.total_pair` · line 4127 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PlanarArea.total_pair (x : Combination 2 1) (u : PlanarArea.Coord) :
  (List.map (fun a => a.1 * PlanarArea.form (PlanarArea.coords ↑(a.2 0)) u) x).sum =
    PlanarArea.form (PlanarArea.total x) u
```

- `PlanarArea.hodge_one` · line 4135 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PlanarArea.hodge_one (x : Combination 2 1) :
  hodgeValue x [] = -PlanarArea.form (PlanarArea.total x) (PlanarArea.total x)
```

- `PlanarArea.vanish_one` · line 4153 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PlanarArea.vanish_one (x : Combination 2 1) :
  vanishesAfter x [] ↔ ∀ (Q : Polytope 2), PlanarArea.form (PlanarArea.total x) (PlanarArea.coords (-↑Q)) = 0
```

- `PlanarArea.degree_one` · line 4162 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PlanarArea.degree_one (C : Polytope 2) (b : PlanarArea.Body ↑C) (hp : 0 < PlanarArea.area ↑C) (x : Combination 2 1)
  (h : vanishesAfter x [C]) : 0 ≤ hodgeValue x [] ∧ (hodgeValue x [] = 0 ↔ vanishesAfter x [])
```

- `OMA.lowDim2` · line 4195 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.lowDim2 : H2
```

- `Wannerer.h3_iff_all` · line 4224 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Wannerer.h3_iff_all : H3 ↔ Wannerer.AllDimensions
```

- `Wannerer.extract` · line 4243 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Wannerer.extract.{u_1} {n : ℕ} {A : Type u_1} [CommRing A] [Algebra ℝ A] {d : ℕ} (hd : d ≤ n) (p : Fin (n + 1) → A) :
  ∑ t, projectionWeight n d (↑t + 1) • ∑ j, ↑(↑t + 1) ^ ↑j • p j = p ⟨d, ⋯⟩
```

- `Wannerer.good_poly` · line 4266 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Wannerer.good_poly {n : ℕ} (P : Polytope n) : Wannerer.Good ↑P
```

- `Wannerer.good_neg` · line 4270 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Wannerer.good_neg {n : ℕ} (P : Polytope n) : Wannerer.Good ((fun x => -x) '' ↑P)
```

- `Wannerer.Data.one_mem` · line 4287 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Wannerer.Data.one_mem.{u_2} {n : ℕ} {A : Type u_2} [CommRing A] [Algebra ℝ A] (self : Wannerer.Data n A) :
  1 ∈ self.grade 0
```

- `Wannerer.Data.mul_mem` · line 4288 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Wannerer.Data.mul_mem.{u_2} {n : ℕ} {A : Type u_2} [CommRing A] [Algebra ℝ A] (self : Wannerer.Data n A) {a b : A}
  {i j : ℕ} : a ∈ self.grade i → b ∈ self.grade j → a * b ∈ self.grade (i + j)
```

- `Wannerer.Data.generator_mem` · line 4289 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Wannerer.Data.generator_mem.{u_2} {n : ℕ} {A : Type u_2} [CommRing A] [Algebra ℝ A] (self : Wannerer.Data n A)
  (P : Polytope n) : self.part (n - 1, ↑P) ∈ self.grade 1
```

- `Wannerer.Data.truncate` · line 4290 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Wannerer.Data.truncate.{u_2} {n : ℕ} {A : Type u_2} [CommRing A] [Algebra ℝ A] (self : Wannerer.Data n A) (r : ℕ) :
  n < r → self.grade r = ⊥
```

- `Wannerer.Data.spanning` · line 4291 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Wannerer.Data.spanning.{u_2} {n : ℕ} {A : Type u_2} [CommRing A] [Algebra ℝ A] (self : Wannerer.Data n A) (r : ℕ) :
  r ≤ n → self.grade (n - r) ≤ Submodule.span ℝ (Set.range fun Q => self.part (r, ↑Q))
```

- `Wannerer.Data.top` · line 4293 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Wannerer.Data.top.{u_2} {n : ℕ} {A : Type u_2} [CommRing A] [Algebra ℝ A] (self : Wannerer.Data n A) (y : A) :
  y ∈ self.grade n → self.χ y = 0 → y = 0
```

- `Wannerer.Data.duality` · line 4294 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Wannerer.Data.duality.{u_2} {n : ℕ} {A : Type u_2} [CommRing A] [Algebra ℝ A] (self : Wannerer.Data n A) (r : ℕ) :
  r ≤ n → ∀ y ∈ self.grade r, y ≠ 0 → ∃ z ∈ self.grade (n - r), y * z ≠ 0
```

- `Wannerer.Data.reflection` · line 4296 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Wannerer.Data.reflection.{u_2} {n : ℕ} {A : Type u_2} [CommRing A] [Algebra ℝ A] (self : Wannerer.Data n A)
  (P : Polytope n) : self.σ (self.part (n - 1, ↑P)) = -self.part (n - 1, (fun x => -x) '' ↑P)
```

- `Wannerer.Data.dilation` · line 4298 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Wannerer.Data.dilation.{u_2} {n : ℕ} {A : Type u_2} [CommRing A] [Algebra ℝ A] (self : Wannerer.Data n A)
  (B : Set (Space n)) :
  Wannerer.Good B → ∀ (t : Fin (n + 1)), self.cls (Wannerer.dil (↑t + 1) B) = ∑ j, ↑(↑t + 1) ^ ↑j • self.part (↑j, B)
```

- `Wannerer.Data.euler` · line 4300 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Wannerer.Data.euler.{u_2} {n : ℕ} {A : Type u_2} [CommRing A] [Algebra ℝ A] (self : Wannerer.Data n A) (m : ℕ) :
  0 < m →
    ∀ (B : Fin m → Set (Space n)),
      (∀ (i : Fin m), Wannerer.Good (B i)) →
        ∀ (t : Fin m → Fin (n + 1)),
          relativeTranslationVolume (List.ofFn fun i => Wannerer.dil (↑(t i) + 1) (B i)) =
            self.χ (∏ i, self.cls (Wannerer.dil (↑(t i) + 1) (B i)))
```

- `Wannerer.Data.separate` · line 4308 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Wannerer.Data.separate.{u_1} {n : ℕ} {A : Type u_1} [CommRing A] [Algebra ℝ A] (D : Wannerer.Data n A) (r : ℕ)
  (hr : r ≤ n) (y : A) (hy : y ∈ D.grade r) (h : ∀ (Q : Polytope n), D.χ (y * D.part (r, ↑Q)) = 0) : y = 0
```

- `Wannerer.Data.recover` · line 4326 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Wannerer.Data.recover.{u_1} {n : ℕ} {A : Type u_1} [CommRing A] [Algebra ℝ A] (D : Wannerer.Data n A) (f : Factor n)
  (hd : f.1 ≤ n) (hg : Wannerer.Good f.2) :
  D.part f = ∑ t, projectionWeight n f.1 (↑t + 1) • D.cls (Wannerer.dil (↑t + 1) f.2)
```

- `Wannerer.Data.scalar_eq` · line 4334 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Wannerer.Data.scalar_eq.{u_1} {n : ℕ} {A : Type u_1} [CommRing A] [Algebra ℝ A] (D : Wannerer.Data n A)
  (fs : List (Factor n)) (hne : fs ≠ []) (hv : Wannerer.Data.Valid fs) :
  scalarProduct fs = D.χ (List.map D.part fs).prod
```

- `Wannerer.Data.valid_append` · line 4351 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Wannerer.Data.valid_append {n : ℕ} {f g : List (Factor n)} (h : Wannerer.Data.Valid f) (j : Wannerer.Data.Valid g) :
  Wannerer.Data.Valid (f ++ g)
```

- `Wannerer.Data.valid_gen` · line 4355 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Wannerer.Data.valid_gen {n : ℕ} (ps : List (Polytope n)) : Wannerer.Data.Valid (generatorFactors ps)
```

- `Wannerer.Data.valid_ref` · line 4360 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Wannerer.Data.valid_ref {n : ℕ} (ps : List (Polytope n)) : Wannerer.Data.Valid (reflectedFactors ps)
```

- `Wannerer.Data.word_append` · line 4370 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Wannerer.Data.word_append.{u_1} {n : ℕ} {A : Type u_1} [CommRing A] [Algebra ℝ A] (D : Wannerer.Data n A)
  (ps qs : List (Polytope n)) : D.word (ps ++ qs) = D.word ps * D.word qs
```

- `Wannerer.Data.word_mem` · line 4374 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Wannerer.Data.word_mem.{u_1} {n : ℕ} {A : Type u_1} [CommRing A] [Algebra ℝ A] (D : Wannerer.Data n A)
  (ps : List (Polytope n)) : D.word ps ∈ D.grade ps.length
```

- `Wannerer.Data.element_mem` · line 4381 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Wannerer.Data.element_mem.{u_1} {n k : ℕ} {A : Type u_1} [CommRing A] [Algebra ℝ A] (D : Wannerer.Data n A)
  (x : Combination n k) : D.element x ∈ D.grade k
```

- `Wannerer.Data.scalar_test` · line 4389 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Wannerer.Data.scalar_test.{u_1} {n : ℕ} {A : Type u_1} [CommRing A] [Algebra ℝ A] (D : Wannerer.Data n A)
  (ps : List (Polytope n)) (r : ℕ) (hr : r ≤ n) (Q : Polytope n) :
  scalarProduct (generatorFactors ps ++ [(r, ↑Q)]) = D.χ (D.word ps * D.part (r, ↑Q))
```

- `Wannerer.Data.test_sum` · line 4399 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Wannerer.Data.test_sum.{u_1} {n k : ℕ} {A : Type u_1} [CommRing A] [Algebra ℝ A] (D : Wannerer.Data n A)
  (x : Combination n k) (tail : List (Polytope n)) (r : ℕ) (hr : r ≤ n) (Q : Polytope n) :
  (List.map (fun a => a.1 * scalarProduct (generatorFactors (List.ofFn a.2 ++ tail) ++ [(r, ↑Q)])) x).sum =
    D.χ (D.element x * D.word tail * D.part (r, ↑Q))
```

- `Wannerer.Data.vanish_iff` · line 4412 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Wannerer.Data.vanish_iff.{u_1} {n k : ℕ} {A : Type u_1} [CommRing A] [Algebra ℝ A] (D : Wannerer.Data n A)
  (x : Combination n k) (tail : List (Polytope n)) : vanishesAfter x tail ↔ D.element x * D.word tail = 0
```

- `Wannerer.Data.vanish_nil` · line 4425 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Wannerer.Data.vanish_nil.{u_1} {n k : ℕ} {A : Type u_1} [CommRing A] [Algebra ℝ A] (D : Wannerer.Data n A)
  (x : Combination n k) : vanishesAfter x [] ↔ D.element x = 0
```

- `Wannerer.Data.reflect_word` · line 4428 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Wannerer.Data.reflect_word.{u_1} {n : ℕ} {A : Type u_1} [CommRing A] [Algebra ℝ A] (D : Wannerer.Data n A)
  (ps : List (Polytope n)) : D.σ (D.word ps) = (-1) ^ ps.length • (List.map D.part (reflectedFactors ps)).prod
```

- `Wannerer.Data.pair` · line 4439 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Wannerer.Data.pair.{u_1} {n k : ℕ} {A : Type u_1} [CommRing A] [Algebra ℝ A] (D : Wannerer.Data n A)
  (a b : ℝ × (Fin k → Polytope n)) (tail : List (Polytope n)) (h : 0 < k + tail.length) :
  (-1) ^ k * a.1 * b.1 * scalarProduct (reflectedFactors (List.ofFn a.2) ++ generatorFactors (List.ofFn b.2 ++ tail)) =
    D.χ (D.σ (a.1 • D.word (List.ofFn a.2)) * b.1 • D.word (List.ofFn b.2) * D.word tail)
```

- `Wannerer.Data.hodge_eq` · line 4458 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Wannerer.Data.hodge_eq.{u_1} {n k : ℕ} {A : Type u_1} [CommRing A] [Algebra ℝ A] (D : Wannerer.Data n A)
  (x : Combination n k) (tail : List (Polytope n)) (h : 0 < k + tail.length) :
  hodgeValue x tail = D.χ (D.σ (D.element x) * D.element x * D.word tail)
```

- `Wannerer.Data.represent` · line 4485 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Wannerer.Data.represent.{u_1} {n k : ℕ} {A : Type u_1} [CommRing A] [Algebra ℝ A] (D : Wannerer.Data n A) {E : Lines n}
  {y : A} (hy : y ∈ D.piece E k) : ∃ x, allowedCombination E x ∧ D.element x = y
```

- `Wannerer.Data.conjecture_of_h3` · line 4514 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Wannerer.Data.conjecture_of_h3.{u_1} {n : ℕ} {A : Type u_1} [CommRing A] [Algebra ℝ A] (D : Wannerer.Data n A) (h : H3)
  (hn : 0 < n) (E : Lines n) (hE : spanningLines E) (k : ℕ) (hk : k ≤ n / 2) (C₀ : Polytope n)
  (h₀ : coneRepresentative E C₀) (C : Fin (n - 2 * k) → Polytope n)
  (hC : ∀ (i : Fin (n - 2 * k)), coneRepresentative E (C i)) :
  Set.InjOn (fun x => x * D.word (List.ofFn C)) ↑(D.piece E k) ∧
    ∀ x ∈ D.piece E k,
      x * D.part (n - 1, ↑C₀) * D.word (List.ofFn C) = 0 →
        0 ≤ D.χ (D.σ x * x * D.word (List.ofFn C)) ∧ (D.χ (D.σ x * x * D.word (List.ofFn C)) = 0 ↔ x = 0)
```

## Beaten and unfiled work

- [`arxiv-2504.16678.R1.H3.lean`](unfiled/arxiv-2504.16678.R1.H3.lean) · unfiled · Proof attempt for arxiv-2504.16678.R1.H3 · `OMA.R_arxiv_2504_16678_R1.H3` · **rejected · contains sorry/admit, axioms outside the allowed set** · axioms Classical.choice, Quot.sound, propext, sorryAx · Unknown (no submission recorded)
