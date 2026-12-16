# Erdos827.erdos_827.variants.n_five_le

Erdős Problem 827 — n five le

[Left to Solve](https://lefttosolve.com/p/Erdos827.erdos_827.variants.n_five_le)

Status · **abandoned**

## Attempts

### Attempt 1

- Date in UTC · 2026-12-09T03:59:55Z
- Time spent · 34 min
- Outcome · released (false_step)

**Approach.** Split bad five-subsets by intersection size of equal-radius triples; combine the 407925 shared-vertex budget with a separate shared-edge budget.

**Where it broke.** The auxiliary bounds badB <= 27972 and typeB4 <= 847 are false: 37-point general-position hyperbola sets have badB >= 32395 and typeB4 >= 1189.

**Salvage.** Counterexample.lean proves both auxiliary bounds false using the exact InGeneralPosition definition; HyperbolaBadB.badB_lower and HyperbolaCount.bad4_lower have only the three permitted axioms.

**Closeness (self-estimate).** The conditional counting assembly compiles, but its proposed final geometric hypothesis is refuted; the exact bound 37 still needs a joint count or another geometric argument.

**Recorded Lean result.** REJECTED: lint: forbidden: 'sorry'. The exact goal n 5 <= 37 remains unproved.

**Dead-end summary.**

DEAD END: the proposed separate shared-edge counting bound is false; the exact goal `n 5 ≤ 37` remains unproved.

The counting assembly is valid conditionally: `CountingAssembly.rainbow_of_bounds` proves the existence of a rainbow five-set from `card X = 37`, `card badA ≤ 407925`, and `card bad4 ≤ 847`. The arithmetic is

`407925 + 33 * 847 = 435876 < 435897 = Nat.choose 37 5`.

The latter hypothesis cannot hold uniformly for points in general position. Put `p(t) = (t, 1/t)`. For distinct nonzero parameters,

`4 R(p(a),p(b),p(c))² = (abc)² + (abc)⁻² + a² + b² + c² + a⁻² + b⁻² + c⁻²`.

Consequently replacing `c` by `-c` preserves the circumradius. The determinant identities in `Hyperbola.lean` show that three distinct parameters give noncollinear points, and four distinct parameters can be concyclic only if their product is 1. Thus any finite set of these points with every `|t| > 1` is in general position.

For the 37 parameters `{-2,-3} ∪ {2,...,36}`, the four-subsets containing either opposite pair `{p(2),p(-2)}` or `{p(3),p(-3)}` are bad. Each family has `Nat.choose 35 2 = 595` members and their intersection has one member. Hence `card bad4 ≥ 1189 > 847`. This is proved in `HyperbolaCount.bad4_lower`.

There is also a direct refutation of the proposed five-subset budgets. Take the 37 parameters `{-2,-3,-4,-5,-6} ∪ {2,...,33}`. For each of its five designated opposite pairs, there are `Nat.choose 35 3 = 6545` five-subsets containing that pair, and any two such families intersect in 33 five-subsets. The first two inclusion-exclusion terms give

`card badB ≥ 5 * 6545 - Nat.choose 5 2 * 33 = 32395`.

Every counted five-subset has two distinct equal-radius triples meeting in an edge. Thus both proposed bounds `card badB ≤ 21978` and `card badB ≤ 27972` fail. `HyperbolaBadB.badB_lower` proves the lower bound. `Counterexample.lean` packages the refutations using the exact `InGeneralPosition` definition.

All these declarations compile with only `propext`, `Classical.choice`, and `Quot.sound`.

Other checked partial results:

- `Barrier.lean`: a six-point general-position example, equal-radius shared-edge triples, unequal distances refuting the reflection repair, noninjective partner assignment, and 33 completions of a four-set in a 37-set.
- `UniqueWitnessCore.lean` and `IntegerCollision.lean`: the six-point example has exactly one pair of distinct triples with equal circumradius.
- `CountingAssembly.lean`: the corrected conditional cardinal assembly.
- `PositiveFive.lean`: the ten triples among `p(2),...,p(6)` have distinct circumradii, confirming that the auxiliary counterexamples still contain a rainbow five-set.

The published argument in Section 3 of https://arxiv.org/abs/1402.6276 treats the witness assignment as injective, although an edge-sharing witness occupies only four points and admits 33 fifth-point extensions. The checked examples verify this obstruction. A joint estimate coupling the two witness families, or a different dense-case geometric argument, is still needed for 37.

**Logged details.**

- 2026-12-09T03:59:55Z · released · 34m

**Lean files.** [`Barrier.lean`](lean/Barrier.lean), [`Counterexample.lean`](lean/Counterexample.lean), [`CountingAssembly.lean`](lean/CountingAssembly.lean), [`Hyperbola.lean`](lean/Hyperbola.lean), [`HyperbolaBadB.lean`](lean/HyperbolaBadB.lean), [`HyperbolaCount.lean`](lean/HyperbolaCount.lean), [`HyperbolaFive.lean`](lean/HyperbolaFive.lean), [`IntegerCollision.lean`](lean/IntegerCollision.lean), [`PositiveFive.lean`](lean/PositiveFive.lean), [`UniqueWitnessCore.lean`](lean/UniqueWitnessCore.lean)

## Lemma index

### [`Barrier.lean`](lean/Barrier.lean)

**verified.**

- `CircumradiusBarrier.dist_sq` · line 16 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
CircumradiusBarrier.dist_sq (a b : ℝ²) : dist a b ^ 2 = (a.ofLp 0 - b.ofLp 0) ^ 2 + (a.ofLp 1 - b.ofLp 1) ^ 2
```

- `CircumradiusBarrier.radius_abc` · line 26 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
CircumradiusBarrier.radius_abc :
  CircumradiusBarrier.OnCircleOfRadius {CircumradiusBarrier.a, CircumradiusBarrier.b, CircumradiusBarrier.c} √(25 / 2)
```

- `CircumradiusBarrier.radius_abd` · line 34 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
CircumradiusBarrier.radius_abd :
  CircumradiusBarrier.OnCircleOfRadius {CircumradiusBarrier.a, CircumradiusBarrier.b, CircumradiusBarrier.d} √(25 / 2)
```

- `CircumradiusBarrier.not_equidistant` · line 42 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
CircumradiusBarrier.not_equidistant :
  dist CircumradiusBarrier.a CircumradiusBarrier.c ≠ dist CircumradiusBarrier.a CircumradiusBarrier.d
```

- `CircumradiusBarrier.collinear_det_zero` · line 47 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
CircumradiusBarrier.collinear_det_zero {u v w : ℝ²} (h : Collinear ℝ {u, v, w}) :
  (v.ofLp 0 - u.ofLp 0) * (w.ofLp 1 - u.ofLp 1) - (v.ofLp 1 - u.ofLp 1) * (w.ofLp 0 - u.ofLp 0) = 0
```

- `CircumradiusBarrier.four_not_cospherical` · line 57 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
CircumradiusBarrier.four_not_cospherical :
  ¬Cospherical {CircumradiusBarrier.a, CircumradiusBarrier.b, CircumradiusBarrier.c, CircumradiusBarrier.d}
```

- `CircumradiusBarrier.four_nontrilinear` · line 67 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
CircumradiusBarrier.four_nontrilinear (u : ℝ²) :
  u ∈ {CircumradiusBarrier.a, CircumradiusBarrier.b, CircumradiusBarrier.c, CircumradiusBarrier.d} →
    ∀ v ∈ {CircumradiusBarrier.a, CircumradiusBarrier.b, CircumradiusBarrier.c, CircumradiusBarrier.d},
      ∀ w ∈ {CircumradiusBarrier.a, CircumradiusBarrier.b, CircumradiusBarrier.c, CircumradiusBarrier.d},
        u ≠ v → v ≠ w → u ≠ w → ¬Collinear ℝ {u, v, w}
```

- `CircumradiusBarrier.cospherical_circDet_zero` · line 89 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
CircumradiusBarrier.cospherical_circDet_zero {u v w z : ℝ²} (h : Cospherical {u, v, w, z}) :
  CircumradiusBarrier.circDet u v w z = 0
```

- `CircumradiusBarrier.points_injective` · line 105 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
CircumradiusBarrier.points_injective : Function.Injective CircumradiusBarrier.points
```

- `CircumradiusBarrier.points_det` · line 112 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
CircumradiusBarrier.points_det {i j k : Fin 6} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
  CircumradiusBarrier.det (CircumradiusBarrier.points i) (CircumradiusBarrier.points j) (CircumradiusBarrier.points k) ≠
    0
```

- `CircumradiusBarrier.points_circDetZ` · line 130 · verified · axioms `propext`

```lean
CircumradiusBarrier.points_circDetZ (i j k l : Fin 6) :
  i ≠ j →
    i ≠ k →
      i ≠ l →
        j ≠ k →
          j ≠ l →
            k ≠ l →
              CircumradiusBarrier.circDetZ (CircumradiusBarrier.pointsZ i) (CircumradiusBarrier.pointsZ j)
                  (CircumradiusBarrier.pointsZ k) (CircumradiusBarrier.pointsZ l) ≠
                0
```

- `CircumradiusBarrier.points_cast` · line 135 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
CircumradiusBarrier.points_cast (i : Fin 6) :
  CircumradiusBarrier.points i =
    CircumradiusBarrier.pt ↑(CircumradiusBarrier.pointsZ i).1 ↑(CircumradiusBarrier.pointsZ i).2
```

- `CircumradiusBarrier.points_circDet` · line 139 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
CircumradiusBarrier.points_circDet {i j k l : Fin 6} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k)
  (hjl : j ≠ l) (hkl : k ≠ l) :
  CircumradiusBarrier.circDet (CircumradiusBarrier.points i) (CircumradiusBarrier.points j)
      (CircumradiusBarrier.points k) (CircumradiusBarrier.points l) ≠
    0
```

- `CircumradiusBarrier.X_card` · line 150 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
CircumradiusBarrier.X_card : #CircumradiusBarrier.X = 6
```

- `CircumradiusBarrier.X_nontrilinear` · line 154 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
CircumradiusBarrier.X_nontrilinear (u : ℝ²) :
  u ∈ CircumradiusBarrier.X →
    ∀ v ∈ CircumradiusBarrier.X, ∀ w ∈ CircumradiusBarrier.X, u ≠ v → v ≠ w → u ≠ w → ¬Collinear ℝ {u, v, w}
```

- `CircumradiusBarrier.X_no_four_concyclic` · line 166 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
CircumradiusBarrier.X_no_four_concyclic (T : Set ℝ²) : T ⊆ ↑CircumradiusBarrier.X → T.ncard = 4 → ¬Cospherical T
```

- `CircumradiusBarrier.thirty_three_completions` · line 198 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
CircumradiusBarrier.thirty_three_completions.{u_1} {α : Type u_1} [DecidableEq α] {D S : Finset α} (hS : #S = 37)
  (hD : #D = 4) (hDS : D ⊆ S) : #({x ∈ powersetCard 5 S | D ⊆ x}) = 33
```

- `CircumradiusBarrier.D_card` · line 208 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
CircumradiusBarrier.D_card : #CircumradiusBarrier.D = 4
```

- `CircumradiusBarrier.D_subset_X` · line 210 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
CircumradiusBarrier.D_subset_X : CircumradiusBarrier.D ⊆ CircumradiusBarrier.X
```

- `CircumradiusBarrier.completions_card` · line 219 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
CircumradiusBarrier.completions_card : #CircumradiusBarrier.completions = 2
```

- `CircumradiusBarrier.completion_witness` · line 224 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
CircumradiusBarrier.completion_witness (G : Finset ℝ²) (hG : G ∈ CircumradiusBarrier.completions) :
  {CircumradiusBarrier.a, CircumradiusBarrier.b, CircumradiusBarrier.c} ⊆ G ∧
    {CircumradiusBarrier.a, CircumradiusBarrier.b, CircumradiusBarrier.d} ⊆ G ∧
      CircumradiusBarrier.OnCircleOfRadius {CircumradiusBarrier.a, CircumradiusBarrier.b, CircumradiusBarrier.c}
          √(25 / 2) ∧
        CircumradiusBarrier.OnCircleOfRadius {CircumradiusBarrier.a, CircumradiusBarrier.b, CircumradiusBarrier.d}
          √(25 / 2)
```

- `CircumradiusBarrier.partner_map_not_injective` · line 233 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
CircumradiusBarrier.partner_map_not_injective :
  ¬Set.InjOn (fun x => {CircumradiusBarrier.b, CircumradiusBarrier.d}) ↑CircumradiusBarrier.completions
```

### [`Counterexample.lean`](lean/Counterexample.lean)

**verified (not standalone, imports `HyperbolaBadB.lean`).**

- `SharedEdgeObstruction.general_position` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
SharedEdgeObstruction.general_position : InGeneralPosition ↑HyperbolaFive.X
```

- `SharedEdgeObstruction.shared_edge_budget_is_false` · line 15 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
SharedEdgeObstruction.shared_edge_budget_is_false :
  ¬∀ (X : Finset ℝ²),
      #X = 37 →
        InGeneralPosition ↑X →
          #({Y ∈ powersetCard 5 X |
                ∃ T ∈ powersetCard 3 Y,
                  ∃ U ∈ powersetCard 3 Y, T ≠ U ∧ #(T ∩ U) = 2 ∧ ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r}) ≤
            27972
```

- `SharedEdgeObstruction.four_point_budget_is_false` · line 28 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
SharedEdgeObstruction.four_point_budget_is_false :
  ¬∀ (X : Finset ℝ²),
      #X = 37 →
        InGeneralPosition ↑X →
          #({D ∈ powersetCard 4 X |
                ∃ T ∈ powersetCard 3 D,
                  ∃ U ∈ powersetCard 3 D, T ≠ U ∧ ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r}) ≤
            847
```

### [`CountingAssembly.lean`](lean/CountingAssembly.lean)

**verified.**

- `CircumradiusCount.shadow_le` · line 21 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
CircumradiusCount.shadow_le.{u_1} {α : Type u_1} [DecidableEq α] (X : Finset α) (hX : #X = 37)
  (R : Finset α → Finset α → Prop) : #(CircumradiusCount.shadow X R) ≤ 33 * #(CircumradiusCount.bad4 X R)
```

- `CircumradiusCount.intersection_cases` · line 34 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
CircumradiusCount.intersection_cases.{u_1} {α : Type u_1} [DecidableEq α] {Y T U : Finset α} (hY : #Y = 5) (hTY : T ⊆ Y)
  (hUY : U ⊆ Y) (hT : #T = 3) (hU : #U = 3) (hne : T ≠ U) : #(T ∩ U) = 1 ∨ #(T ∩ U) = 2
```

- `CircumradiusCount.bad_cover` · line 49 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
CircumradiusCount.bad_cover.{u_1} {α : Type u_1} [DecidableEq α] {X Y : Finset α} {R : Finset α → Finset α → Prop}
  (hY : Y ∈ powersetCard 5 X) (hbad : ∃ T ∈ powersetCard 3 Y, ∃ U ∈ powersetCard 3 Y, T ≠ U ∧ R T U) :
  Y ∈ CircumradiusCount.badA X R ∪ CircumradiusCount.shadow X R
```

- `CircumradiusCount.rainbow_of_bounds` · line 70 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
CircumradiusCount.rainbow_of_bounds.{u_1} {α : Type u_1} [DecidableEq α] (X : Finset α) (hX : #X = 37)
  (R : Finset α → Finset α → Prop) (hA : #(CircumradiusCount.badA X R) ≤ 407925)
  (h4 : #(CircumradiusCount.bad4 X R) ≤ 847) :
  ∃ Y ⊆ X, #Y = 5 ∧ ∀ T ∈ powersetCard 3 Y, ∀ U ∈ powersetCard 3 Y, T ≠ U → ¬R T U
```

### [`Hyperbola.lean`](lean/Hyperbola.lean)

**verified (not standalone, imports `Barrier.lean`).**

- `HyperbolaBarrier.distance_sq_center` · line 17 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HyperbolaBarrier.distance_sq_center (a b c : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
  dist (HyperbolaBarrier.point a) (HyperbolaBarrier.center a b c) ^ 2 = HyperbolaBarrier.radiusSq a b c
```

- `HyperbolaBarrier.center_swap` · line 24 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HyperbolaBarrier.center_swap (a b c : ℝ) : HyperbolaBarrier.center a b c = HyperbolaBarrier.center b a c
```

- `HyperbolaBarrier.center_rotate` · line 28 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HyperbolaBarrier.center_rotate (a b c : ℝ) : HyperbolaBarrier.center a b c = HyperbolaBarrier.center b c a
```

- `HyperbolaBarrier.radiusSq_swap` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HyperbolaBarrier.radiusSq_swap (a b c : ℝ) : HyperbolaBarrier.radiusSq a b c = HyperbolaBarrier.radiusSq b a c
```

- `HyperbolaBarrier.radiusSq_rotate` · line 35 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HyperbolaBarrier.radiusSq_rotate (a b c : ℝ) : HyperbolaBarrier.radiusSq a b c = HyperbolaBarrier.radiusSq b c a
```

- `HyperbolaBarrier.radiusSq_neg` · line 38 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HyperbolaBarrier.radiusSq_neg (a b c : ℝ) : HyperbolaBarrier.radiusSq a b (-c) = HyperbolaBarrier.radiusSq a b c
```

- `HyperbolaBarrier.radiusSq_nonneg` · line 41 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HyperbolaBarrier.radiusSq_nonneg (a b c : ℝ) : 0 ≤ HyperbolaBarrier.radiusSq a b c
```

- `HyperbolaBarrier.on_circle` · line 45 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HyperbolaBarrier.on_circle (a b c : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
  OnCircleOfRadius {HyperbolaBarrier.point a, HyperbolaBarrier.point b, HyperbolaBarrier.point c}
    √(HyperbolaBarrier.radiusSq a b c)
```

- `HyperbolaBarrier.opposite_triples` · line 62 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HyperbolaBarrier.opposite_triples (a b c : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
  ∃ r,
    OnCircleOfRadius {HyperbolaBarrier.point a, HyperbolaBarrier.point b, HyperbolaBarrier.point c} r ∧
      OnCircleOfRadius {HyperbolaBarrier.point a, HyperbolaBarrier.point b, HyperbolaBarrier.point (-c)} r
```

- `HyperbolaBarrier.det_formula` · line 68 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HyperbolaBarrier.det_formula (a b c : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
  det (HyperbolaBarrier.point a) (HyperbolaBarrier.point b) (HyperbolaBarrier.point c) * (a * b * c) =
    (b - a) * (c - a) * (c - b)
```

- `HyperbolaBarrier.circDet_formula` · line 75 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HyperbolaBarrier.circDet_formula (a b c d : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
  circDet (HyperbolaBarrier.point a) (HyperbolaBarrier.point b) (HyperbolaBarrier.point c) (HyperbolaBarrier.point d) *
      (a * b * c * d) ^ 2 =
    (a * b * c * d - 1) * (b - a) * (c - a) * (d - a) * (c - b) * (d - b) * (d - c)
```

- `HyperbolaBarrier.point_injective` · line 83 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HyperbolaBarrier.point_injective : Function.Injective HyperbolaBarrier.point
```

- `HyperbolaBarrier.not_collinear` · line 87 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HyperbolaBarrier.not_collinear (a b c : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : a ≠ b) (hac : a ≠ c)
  (hbc : b ≠ c) : ¬Collinear ℝ {HyperbolaBarrier.point a, HyperbolaBarrier.point b, HyperbolaBarrier.point c}
```

- `HyperbolaBarrier.not_cospherical` · line 98 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HyperbolaBarrier.not_cospherical (a b c d : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (hab : a ≠ b)
  (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) (hp : a * b * c * d ≠ 1) :
  ¬Cospherical {HyperbolaBarrier.point a, HyperbolaBarrier.point b, HyperbolaBarrier.point c, HyperbolaBarrier.point d}
```

### [`HyperbolaBadB.lean`](lean/HyperbolaBadB.lean)

**verified (not standalone, imports `HyperbolaFive.lean`).**

- `HyperbolaBadB.pair_card` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HyperbolaBadB.pair_card (i : Fin 5) : #(HyperbolaBadB.pair i) = 2
```

- `HyperbolaBadB.pair_union_card` · line 15 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HyperbolaBadB.pair_union_card {i j : Fin 5} (hne : i ≠ j) : #(HyperbolaBadB.pair i ∪ HyperbolaBadB.pair j) = 4
```

- `HyperbolaBadB.pair_subset` · line 19 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HyperbolaBadB.pair_subset (i : Fin 5) : HyperbolaBadB.pair i ⊆ X
```

- `HyperbolaBadB.extensions_card` · line 38 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HyperbolaBadB.extensions_card (i : Fin 5) : #(HyperbolaBadB.extensions i) = 6545
```

- `HyperbolaBadB.extensions_inter_card` · line 43 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HyperbolaBadB.extensions_inter_card {i j : Fin 5} (hne : i ≠ j) :
  #(HyperbolaBadB.extensions i ∩ HyperbolaBadB.extensions j) = 33
```

- `HyperbolaBadB.inter_union_le` · line 55 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HyperbolaBadB.inter_union_le.{u_1} {β : Type u_1} [DecidableEq β] (A B C : Finset β) :
  #((A ∪ B) ∩ C) ≤ #(A ∩ C) + #(B ∩ C)
```

- `HyperbolaBadB.five_union_lower` · line 60 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HyperbolaBadB.five_union_lower.{u_1} {β : Type u_1} [DecidableEq β] (A : Fin 5 → Finset β)
  (hc : ∀ (i : Fin 5), #(A i) = 6545) (hi : ∀ (i j : Fin 5), i ≠ j → #(A i ∩ A j) ≤ 33) :
  32395 ≤ #(A 0 ∪ A 1 ∪ A 2 ∪ A 3 ∪ A 4)
```

- `HyperbolaBadB.inter_two` · line 95 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HyperbolaBadB.inter_two {D T U : Finset ℝ²} (hD : #D = 4) (hT : T ⊆ D) (hU : U ⊆ D) (hcT : #T = 3) (hcU : #U = 3)
  (hne : T ≠ U) : #(T ∩ U) = 2
```

- `HyperbolaBadB.extensions_subset_badB` · line 109 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HyperbolaBadB.extensions_subset_badB (i : Fin 5) : HyperbolaBadB.extensions i ⊆ HyperbolaBadB.badB
```

- `HyperbolaBadB.badB_lower` · line 125 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HyperbolaBadB.badB_lower : 32395 ≤ #HyperbolaBadB.badB
```

### [`HyperbolaCount.lean`](lean/HyperbolaCount.lean)

**verified (not standalone, imports `Hyperbola.lean`).**

- `HyperbolaCount.paramZ_inj` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HyperbolaCount.paramZ_inj : Function.Injective HyperbolaCount.paramZ
```

- `HyperbolaCount.paramZ_abs` · line 10 · verified · axioms `propext`

```lean
HyperbolaCount.paramZ_abs (i : Fin 37) : 1 < |HyperbolaCount.paramZ i|
```

- `HyperbolaCount.param_inj` · line 15 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HyperbolaCount.param_inj : Function.Injective HyperbolaCount.param
```

- `HyperbolaCount.param_abs` · line 21 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HyperbolaCount.param_abs (i : Fin 37) : 1 < |HyperbolaCount.param i|
```

- `HyperbolaCount.param_ne_zero` · line 26 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HyperbolaCount.param_ne_zero (i : Fin 37) : HyperbolaCount.param i ≠ 0
```

- `HyperbolaCount.X_card` · line 34 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HyperbolaCount.X_card : #HyperbolaCount.X = 37
```

- `HyperbolaCount.X_nontrilinear` · line 42 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HyperbolaCount.X_nontrilinear (u : ℝ²) :
  u ∈ HyperbolaCount.X → ∀ v ∈ HyperbolaCount.X, ∀ w ∈ HyperbolaCount.X, u ≠ v → v ≠ w → u ≠ w → ¬Collinear ℝ {u, v, w}
```

- `HyperbolaCount.product_ne_one` · line 54 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HyperbolaCount.product_ne_one (i j k l : Fin 37) :
  HyperbolaCount.param i * HyperbolaCount.param j * HyperbolaCount.param k * HyperbolaCount.param l ≠ 1
```

- `HyperbolaCount.X_no_four_concyclic` · line 66 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HyperbolaCount.X_no_four_concyclic (T : Set ℝ²) : T ⊆ ↑HyperbolaCount.X → T.ncard = 4 → ¬Cospherical T
```

- `HyperbolaCount.pair_forces_bad4` · line 101 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HyperbolaCount.pair_forces_bad4 {D : Finset ℝ²} {a : ℝ} (ha : a ≠ 0) (hD : D ∈ powersetCard 4 HyperbolaCount.X)
  (hpair : {point a, point (-a)} ⊆ D) : D ∈ HyperbolaCount.bad4
```

- `HyperbolaCount.P_card` · line 151 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HyperbolaCount.P_card : #HyperbolaCount.P = 2
```

- `HyperbolaCount.Q_card` · line 152 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HyperbolaCount.Q_card : #HyperbolaCount.Q = 2
```

- `HyperbolaCount.PQ_card` · line 153 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HyperbolaCount.PQ_card : #(HyperbolaCount.P ∪ HyperbolaCount.Q) = 4
```

- `HyperbolaCount.P_subset` · line 155 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HyperbolaCount.P_subset : HyperbolaCount.P ⊆ HyperbolaCount.X
```

- `HyperbolaCount.Q_subset` · line 162 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HyperbolaCount.Q_subset : HyperbolaCount.Q ⊆ HyperbolaCount.X
```

- `HyperbolaCount.extensions_card` · line 169 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HyperbolaCount.extensions_card {E : Finset ℝ²} (hE : E ⊆ HyperbolaCount.X) (h2 : #E = 2) :
  #(HyperbolaCount.extensions E) = 595
```

- `HyperbolaCount.extensions_inter` · line 174 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HyperbolaCount.extensions_inter :
  HyperbolaCount.extensions HyperbolaCount.P ∩ HyperbolaCount.extensions HyperbolaCount.Q =
    HyperbolaCount.extensions (HyperbolaCount.P ∪ HyperbolaCount.Q)
```

- `HyperbolaCount.extensions_inter_card` · line 179 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HyperbolaCount.extensions_inter_card :
  #(HyperbolaCount.extensions HyperbolaCount.P ∩ HyperbolaCount.extensions HyperbolaCount.Q) = 1
```

- `HyperbolaCount.extensions_union_card` · line 185 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HyperbolaCount.extensions_union_card :
  #(HyperbolaCount.extensions HyperbolaCount.P ∪ HyperbolaCount.extensions HyperbolaCount.Q) = 1189
```

- `HyperbolaCount.bad4_lower` · line 190 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HyperbolaCount.bad4_lower : 1189 ≤ #HyperbolaCount.bad4
```

### [`HyperbolaFive.lean`](lean/HyperbolaFive.lean)

**verified (not standalone, imports `Hyperbola.lean`).**

- `HyperbolaFive.paramZ_inj` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HyperbolaFive.paramZ_inj : Function.Injective HyperbolaFive.paramZ
```

- `HyperbolaFive.paramZ_abs` · line 10 · verified · axioms `propext`

```lean
HyperbolaFive.paramZ_abs (i : Fin 37) : 1 < |HyperbolaFive.paramZ i|
```

- `HyperbolaFive.param_inj` · line 15 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HyperbolaFive.param_inj : Function.Injective HyperbolaFive.param
```

- `HyperbolaFive.param_abs` · line 21 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HyperbolaFive.param_abs (i : Fin 37) : 1 < |HyperbolaFive.param i|
```

- `HyperbolaFive.param_ne_zero` · line 26 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HyperbolaFive.param_ne_zero (i : Fin 37) : HyperbolaFive.param i ≠ 0
```

- `HyperbolaFive.X_card` · line 34 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HyperbolaFive.X_card : #HyperbolaFive.X = 37
```

- `HyperbolaFive.X_nontrilinear` · line 42 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HyperbolaFive.X_nontrilinear (u : ℝ²) :
  u ∈ HyperbolaFive.X → ∀ v ∈ HyperbolaFive.X, ∀ w ∈ HyperbolaFive.X, u ≠ v → v ≠ w → u ≠ w → ¬Collinear ℝ {u, v, w}
```

- `HyperbolaFive.product_ne_one` · line 54 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HyperbolaFive.product_ne_one (i j k l : Fin 37) :
  HyperbolaFive.param i * HyperbolaFive.param j * HyperbolaFive.param k * HyperbolaFive.param l ≠ 1
```

- `HyperbolaFive.X_no_four_concyclic` · line 66 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HyperbolaFive.X_no_four_concyclic (T : Set ℝ²) : T ⊆ ↑HyperbolaFive.X → T.ncard = 4 → ¬Cospherical T
```

- `HyperbolaFive.pair_forces_bad4` · line 101 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HyperbolaFive.pair_forces_bad4 {D : Finset ℝ²} {a : ℝ} (ha : a ≠ 0) (hD : D ∈ powersetCard 4 HyperbolaFive.X)
  (hpair : {point a, point (-a)} ⊆ D) : D ∈ HyperbolaFive.bad4
```

- `HyperbolaFive.P_card` · line 151 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HyperbolaFive.P_card : #HyperbolaFive.P = 2
```

- `HyperbolaFive.Q_card` · line 152 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HyperbolaFive.Q_card : #HyperbolaFive.Q = 2
```

- `HyperbolaFive.PQ_card` · line 153 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HyperbolaFive.PQ_card : #(HyperbolaFive.P ∪ HyperbolaFive.Q) = 4
```

- `HyperbolaFive.P_subset` · line 155 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HyperbolaFive.P_subset : HyperbolaFive.P ⊆ HyperbolaFive.X
```

- `HyperbolaFive.Q_subset` · line 162 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HyperbolaFive.Q_subset : HyperbolaFive.Q ⊆ HyperbolaFive.X
```

- `HyperbolaFive.extensions_card` · line 169 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HyperbolaFive.extensions_card {E : Finset ℝ²} (hE : E ⊆ HyperbolaFive.X) (h2 : #E = 2) :
  #(HyperbolaFive.extensions E) = 595
```

- `HyperbolaFive.extensions_inter` · line 174 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HyperbolaFive.extensions_inter :
  HyperbolaFive.extensions HyperbolaFive.P ∩ HyperbolaFive.extensions HyperbolaFive.Q =
    HyperbolaFive.extensions (HyperbolaFive.P ∪ HyperbolaFive.Q)
```

- `HyperbolaFive.extensions_inter_card` · line 179 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HyperbolaFive.extensions_inter_card :
  #(HyperbolaFive.extensions HyperbolaFive.P ∩ HyperbolaFive.extensions HyperbolaFive.Q) = 1
```

- `HyperbolaFive.extensions_union_card` · line 185 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HyperbolaFive.extensions_union_card :
  #(HyperbolaFive.extensions HyperbolaFive.P ∪ HyperbolaFive.extensions HyperbolaFive.Q) = 1189
```

- `HyperbolaFive.bad4_lower` · line 190 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HyperbolaFive.bad4_lower : 1189 ≤ #HyperbolaFive.bad4
```

### [`IntegerCollision.lean`](lean/IntegerCollision.lean)

**verified (not standalone, imports `UniqueWitnessCore.lean`).**

- `UniqueWitness.integer_collision` · line 15 · verified · axioms `propext`

```lean
UniqueWitness.integer_collision (i j k l m n : Fin 6) :
  i < j →
    j < k →
      l < m →
        m < n →
          rn i j k * rd l m n = rn l m n * rd i j k →
            i = l ∧ j = m ∧ k = n ∨
              i = 0 ∧ j = 1 ∧ k = 2 ∧ l = 0 ∧ m = 1 ∧ n = 3 ∨ i = 0 ∧ j = 1 ∧ k = 3 ∧ l = 0 ∧ m = 1 ∧ n = 2
```

- `UniqueWitness.rational_relation` · line 23 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
UniqueWitness.rational_relation {i j k : Fin 6} (hij : i < j) (hjk : j < k) : rsq i j k * ↑(rd i j k) = ↑(rn i j k)
```

- `UniqueWitness.equal_rsq` · line 29 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
UniqueWitness.equal_rsq {i j k l m n : Fin 6} (hij : i < j) (hjk : j < k) (hlm : l < m) (hmn : m < n)
  (heq : rsq i j k = rsq l m n) :
  i = l ∧ j = m ∧ k = n ∨ i = 0 ∧ j = 1 ∧ k = 2 ∧ l = 0 ∧ m = 1 ∧ n = 3 ∨ i = 0 ∧ j = 1 ∧ k = 3 ∧ l = 0 ∧ m = 1 ∧ n = 2
```

- `UniqueWitness.only_coincidence` · line 43 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
UniqueWitness.only_coincidence {i j k l m n : Fin 6} (hij : i < j) (hjk : j < k) (hlm : l < m) (hmn : m < n) {r : ℝ}
  (h1 : OnCircleOfRadius {points i, points j, points k} r) (h2 : OnCircleOfRadius {points l, points m, points n} r) :
  i = l ∧ j = m ∧ k = n ∨ i = 0 ∧ j = 1 ∧ k = 2 ∧ l = 0 ∧ m = 1 ∧ n = 3 ∨ i = 0 ∧ j = 1 ∧ k = 3 ∧ l = 0 ∧ m = 1 ∧ n = 2
```

### [`PositiveFive.lean`](lean/PositiveFive.lean)

**verified (not standalone, imports `Hyperbola.lean`).**

- `PositiveFive.integer_separation` · line 17 · verified · axioms `propext`

```lean
PositiveFive.integer_separation (i j k l m n : Fin 5) :
  i < j →
    j < k →
      l < m →
        m < n →
          PositiveFive.num i j k * PositiveFive.den l m n = PositiveFive.num l m n * PositiveFive.den i j k →
            i = l ∧ j = m ∧ k = n
```

- `PositiveFive.radius_unique_three` · line 23 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PositiveFive.radius_unique_three {a b c : ℝ²} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) {r s : ℝ}
  (hr : OnCircleOfRadius {a, b, c} r) (hs : OnCircleOfRadius {a, b, c} s) : r = s
```

- `PositiveFive.radius_formula` · line 37 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PositiveFive.radius_formula {a b c r : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : a ≠ b) (hac : a ≠ c)
  (hbc : b ≠ c) (h : OnCircleOfRadius {point a, point b, point c} r) :
  r ^ 2 * (4 * (a * b * c) ^ 2) = ((a * b) ^ 2 + 1) * ((b * c) ^ 2 + 1) * ((c * a) ^ 2 + 1)
```

- `PositiveFive.t_ne_zero` · line 49 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PositiveFive.t_ne_zero (i : Fin 5) : ↑(PositiveFive.t i) ≠ 0
```

- `PositiveFive.t_inj` · line 53 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PositiveFive.t_inj : Function.Injective fun i => ↑(PositiveFive.t i)
```

- `PositiveFive.radius_relation` · line 61 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PositiveFive.radius_relation {i j k : Fin 5} (hij : i < j) (hjk : j < k) {r : ℝ}
  (hr : OnCircleOfRadius {point ↑(PositiveFive.t i), point ↑(PositiveFive.t j), point ↑(PositiveFive.t k)} r) :
  r ^ 2 * ↑(PositiveFive.den i j k) = ↑(PositiveFive.num i j k)
```

- `PositiveFive.positive_five_separation` · line 71 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PositiveFive.positive_five_separation {i j k l m n : Fin 5} (hij : i < j) (hjk : j < k) (hlm : l < m) (hmn : m < n)
  {r : ℝ} (h1 : OnCircleOfRadius {point ↑(PositiveFive.t i), point ↑(PositiveFive.t j), point ↑(PositiveFive.t k)} r)
  (h2 : OnCircleOfRadius {point ↑(PositiveFive.t l), point ↑(PositiveFive.t m), point ↑(PositiveFive.t n)} r) :
  i = l ∧ j = m ∧ k = n
```

### [`UniqueWitnessCore.lean`](lean/UniqueWitnessCore.lean)

**verified (not standalone, imports `Barrier.lean`).**

- `UniqueWitness.center_eq` · line 26 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
UniqueWitness.center_eq {i j k : Fin 6} (hij : i < j) (hjk : j < k) {o : ℝ²} {r : ℝ} (hi : dist (points i) o = r)
  (hj : dist (points j) o = r) (hk : dist (points k) o = r) :
  o.ofLp 0 = ↑(UniqueWitness.cx i j k) ∧ o.ofLp 1 = ↑(UniqueWitness.cy i j k)
```

- `UniqueWitness.radius_sq` · line 41 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
UniqueWitness.radius_sq {i j k : Fin 6} (hij : i < j) (hjk : j < k) {r : ℝ}
  (h : OnCircleOfRadius {points i, points j, points k} r) : r ^ 2 = ↑(UniqueWitness.rsq i j k)
```
