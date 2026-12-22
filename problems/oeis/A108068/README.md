# oeis-a108068

A108068: Number of ordered pairs (i,j) with i>=0, j>=0 and i!*j! = n.

[Left to Solve](https://lefttosolve.com/p/oeis-a108068) · [OEIS A108068](https://oeis.org/A108068)

Status · **abandoned**

## Attempts

### Attempt 1

- Date in UTC · 2026-12-09T04:07:34Z
- Time spent · 0 min
- Outcome · skip

**Approach.** Unrecorded.

**Where it broke.** Unrecorded.

**Salvage.** Unrecorded.

**Closeness (self-estimate).** Unrecorded.

**Dead-end summary.**

The global bound a(n) ≤ 6 is Kane’s still-open maximum conjecture; his limsup theorem gives no explicit cutoff, and the proved wiki reductions leave unrestricted factorial-product multiplicity bounds open, so a complete Mathlib proof is not realistically reachable in this session.

**Logged details.**

- 2026-12-09T04:07:34Z · skip · 0m · The global bound a(n) ≤ 6 is Kane’s still-open maximum conjecture; his limsup theorem gives no explicit cutoff, and the proved wiki reductions leave unrestr

**Lean files.** None published for this attempt.

### Attempt 2

- Date in UTC · 2026-12-09T06:54:24Z
- Time spent · 4 min
- Outcome · released (known_barrier)

**Approach.** Identify the exact unrestricted counting statement, enumerate finite examples, prove attainment and the infinite six-representation family, and derive the precise conditional factorial-index consequence.

**Where it broke.** The missing assertion is forall n, a n <= 6. The Lean lemma greatest_iff_kane_global proves that the target is equivalent to Kane's published Conjecture 1 (2005): the maximum over t of the number of ordered nonnegative factorial representations t=i!j! is six. The equivalence is exact because every solution index is at most t, including the empty t=0 case. Kane's theorem proves limsup=6, not this global maximum; section 9 leaves the finite exceptional range without a cutoff that can be checked.

**Salvage.** `OMA.A108068Partial.index_le_of_product`, `OMA.A108068Partial.mem_solutions`, `OMA.A108068Partial.zero_value`, `OMA.A108068Partial.one_value`, `OMA.A108068Partial.lt_seven_of_mul_fac_eq`, `OMA.A108068Partial.six_at_720`, `OMA.A108068Partial.six_mem_range`, `OMA.A108068Partial.add_two_le_factorial`, `OMA.A108068Partial.sixPairs_card`, `OMA.A108068Partial.sixPairs_subset`, `OMA.A108068Partial.six_le_iterated_factorial`, `OMA.A108068Partial.solutions_eq_sixPairs_of_bound`, `OMA.A108068Partial.factorial_index_suranyi_of_bound`, `OMA.A108068Partial.greatest_implies_factorial_index_suranyi`, `OMA.A108068Partial.greatest_excludes_nontrivial_factorial_index`, `OMA.A108068Partial.solutions_as_set`, `OMA.A108068Partial.representations_finite`, `OMA.A108068Partial.representations_ncard`, `OMA.A108068Partial.greatest_iff_kane_global`

**Closeness (self-estimate).** Attainment is proved, and a((k!)!) >= 6 is proved for every k >= 3. The global upper-bound conjunct is unresolved. No counterexample was found among factorial products with both indices at most 300.

**Recorded Lean result.** No errors in the checked partial development. The unrestricted upper bound has no proof; the original target remains unproved.

**Dead-end summary.**

DEAD END: the target is exactly Kane's global maximum-six conjecture, Conjecture 1 in Kane's 2005 paper https://cseweb.ucsd.edu/~dakane/Factorials.pdf . The proved limsup result does not supply the missing global upper bound.

The exact equivalence is proved in `greatest_iff_kane_global`: every unrestricted solution i!j!=n has i,j<=n, so the finite definition counts all ordered representations. The missing step is `∀ n, a n ≤ 6`.

Checked partial results in `salvage.lean` include `a 720 = 6`, attainment of six, and `6 ≤ a ((k!)!)` for k>=3. The target also implies that every solution `u!v!=(k!)!` with k>=3 and 2<=u<=v is `(u,v)=(k,k!-1)`. This is a conditional restriction of Suranyi's conjecture, not an implication to the full conjecture; its independent open status is not asserted.

Exact enumeration of all factorial products with indices at most 300 found maximum multiplicity six. This does not prove the uniform upper bound. No new axiom or unproved helper is used in the partial development.

**Logged details.**

- 2026-12-09T06:54:24Z · released · 4m

**Lean files.** [`2026-12-09-02-Check.lean`](lean/unverified/2026-12-09-02-Check.lean), [`2026-12-09-02-SalvageWork.lean`](lean/2026-12-09-02-SalvageWork.lean), [`2026-12-09-02-Salvage.lean`](lean/2026-12-09-02-Salvage.lean)

## Lemma index

### [`2026-12-09-02-Check.lean`](lean/unverified/2026-12-09-02-Check.lean)

**unverified — fails.**

First error

> Unknown constant `Nat.factorial_pred`

No named theorems or lemmas found.

### [`2026-12-09-02-SalvageWork.lean`](lean/2026-12-09-02-SalvageWork.lean)

**verified.**

- `OMA.A108068Partial.index_le_of_product` · line 13 · verified · axioms none

```lean
OMA.A108068Partial.index_le_of_product {i j n : ℕ} (h : i.factorial * j.factorial = n) : i ≤ n
```

- `OMA.A108068Partial.mem_solutions` · line 20 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A108068Partial.mem_solutions {i j n : ℕ} :
  (i, j) ∈ {p ∈ Finset.range (n + 1) ×ˢ Finset.range (n + 1) | p.1.factorial * p.2.factorial = n} ↔
    i.factorial * j.factorial = n
```

- `OMA.A108068Partial.zero_value` · line 31 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A108068Partial.zero_value : OMA.S_oeis_a108068.a 0 = 0
```

- `OMA.A108068Partial.one_value` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A108068Partial.one_value : OMA.S_oeis_a108068.a 1 = 4
```

- `OMA.A108068Partial.lt_seven_of_mul_fac_eq` · line 35 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A108068Partial.lt_seven_of_mul_fac_eq {i j : ℕ} (h : i.factorial * j.factorial = 720) : i < 7
```

- `OMA.A108068Partial.six_at_720` · line 46 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A108068Partial.six_at_720 : OMA.S_oeis_a108068.a 720 = 6
```

- `OMA.A108068Partial.six_mem_range` · line 60 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A108068Partial.six_mem_range : 6 ∈ Set.range OMA.S_oeis_a108068.a
```

- `OMA.A108068Partial.add_two_le_factorial` · line 62 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A108068Partial.add_two_le_factorial {k : ℕ} (hk : 3 ≤ k) : k + 2 ≤ k.factorial
```

- `OMA.A108068Partial.sixPairs_card` · line 73 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A108068Partial.sixPairs_card {k : ℕ} (hk : 3 ≤ k) : (OMA.A108068Partial.sixPairs k).card = 6
```

- `OMA.A108068Partial.sixPairs_subset` · line 89 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A108068Partial.sixPairs_subset {k : ℕ} :
  OMA.A108068Partial.sixPairs k ⊆
    {p ∈ Finset.range (k.factorial.factorial + 1) ×ˢ Finset.range (k.factorial.factorial + 1) |
      p.1.factorial * p.2.factorial = k.factorial.factorial}
```

- `OMA.A108068Partial.six_le_iterated_factorial` · line 101 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A108068Partial.six_le_iterated_factorial {k : ℕ} (hk : 3 ≤ k) : 6 ≤ OMA.S_oeis_a108068.a k.factorial.factorial
```

- `OMA.A108068Partial.solutions_eq_sixPairs_of_bound` · line 106 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A108068Partial.solutions_eq_sixPairs_of_bound {k : ℕ} (hk : 3 ≤ k)
  (hbound : OMA.S_oeis_a108068.a k.factorial.factorial ≤ 6) :
  {p ∈ Finset.range (k.factorial.factorial + 1) ×ˢ Finset.range (k.factorial.factorial + 1) |
      p.1.factorial * p.2.factorial = k.factorial.factorial} =
    OMA.A108068Partial.sixPairs k
```

- `OMA.A108068Partial.factorial_index_suranyi_of_bound` · line 114 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A108068Partial.factorial_index_suranyi_of_bound (hbound : ∀ (n : ℕ), OMA.S_oeis_a108068.a n ≤ 6) {k u v : ℕ}
  (hk : 3 ≤ k) (hu : 2 ≤ u) (huv : u ≤ v) (heq : u.factorial * v.factorial = k.factorial.factorial) :
  u = k ∧ v = k.factorial - 1
```

- `OMA.A108068Partial.greatest_implies_factorial_index_suranyi` · line 124 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A108068Partial.greatest_implies_factorial_index_suranyi (hmain : IsGreatest (Set.range OMA.S_oeis_a108068.a) 6)
  {k u v : ℕ} (hk : 3 ≤ k) (hu : 2 ≤ u) (huv : u ≤ v) (heq : u.factorial * v.factorial = k.factorial.factorial) :
  u = k ∧ v = k.factorial - 1
```

- `OMA.A108068Partial.greatest_excludes_nontrivial_factorial_index` · line 131 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A108068Partial.greatest_excludes_nontrivial_factorial_index (hmain : IsGreatest (Set.range OMA.S_oeis_a108068.a) 6)
  {k u v : ℕ} (hk : 3 ≤ k) (hu : 2 ≤ u) (huv : u ≤ v) (hv : v + 2 ≤ k.factorial) :
  u.factorial * v.factorial ≠ k.factorial.factorial
```

- `OMA.A108068Partial.solutions_as_set` · line 141 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A108068Partial.solutions_as_set (n : ℕ) :
  ↑({p ∈ Finset.range (n + 1) ×ˢ Finset.range (n + 1) | p.1.factorial * p.2.factorial = n}) =
    {p | p.1.factorial * p.2.factorial = n}
```

- `OMA.A108068Partial.representations_finite` · line 149 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A108068Partial.representations_finite (n : ℕ) : {p | p.1.factorial * p.2.factorial = n}.Finite
```

- `OMA.A108068Partial.representations_ncard` · line 154 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A108068Partial.representations_ncard (n : ℕ) :
  {p | p.1.factorial * p.2.factorial = n}.ncard = OMA.S_oeis_a108068.a n
```

- `OMA.A108068Partial.greatest_iff_kane_global` · line 164 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A108068Partial.greatest_iff_kane_global :
  IsGreatest (Set.range OMA.S_oeis_a108068.a) 6 ↔ OMA.A108068Partial.kaneGlobalBound
```

### [`2026-12-09-02-Salvage.lean`](lean/2026-12-09-02-Salvage.lean)

**verified.**

- `OMA.A108068Partial.index_le_of_product` · line 13 · verified · axioms none

```lean
OMA.A108068Partial.index_le_of_product {i j n : ℕ} (h : i.factorial * j.factorial = n) : i ≤ n
```

- `OMA.A108068Partial.mem_solutions` · line 20 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A108068Partial.mem_solutions {i j n : ℕ} :
  (i, j) ∈ {p ∈ Finset.range (n + 1) ×ˢ Finset.range (n + 1) | p.1.factorial * p.2.factorial = n} ↔
    i.factorial * j.factorial = n
```

- `OMA.A108068Partial.zero_value` · line 31 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A108068Partial.zero_value : OMA.S_oeis_a108068.a 0 = 0
```

- `OMA.A108068Partial.one_value` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A108068Partial.one_value : OMA.S_oeis_a108068.a 1 = 4
```

- `OMA.A108068Partial.lt_seven_of_mul_fac_eq` · line 35 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.A108068Partial.lt_seven_of_mul_fac_eq {i j : ℕ} (h : i.factorial * j.factorial = 720) : i < 7
```

- `OMA.A108068Partial.six_at_720` · line 46 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A108068Partial.six_at_720 : OMA.S_oeis_a108068.a 720 = 6
```

- `OMA.A108068Partial.six_mem_range` · line 60 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A108068Partial.six_mem_range : 6 ∈ Set.range OMA.S_oeis_a108068.a
```

- `OMA.A108068Partial.add_two_le_factorial` · line 62 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A108068Partial.add_two_le_factorial {k : ℕ} (hk : 3 ≤ k) : k + 2 ≤ k.factorial
```

- `OMA.A108068Partial.sixPairs_card` · line 73 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A108068Partial.sixPairs_card {k : ℕ} (hk : 3 ≤ k) : (OMA.A108068Partial.sixPairs k).card = 6
```

- `OMA.A108068Partial.sixPairs_subset` · line 89 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A108068Partial.sixPairs_subset {k : ℕ} :
  OMA.A108068Partial.sixPairs k ⊆
    {p ∈ Finset.range (k.factorial.factorial + 1) ×ˢ Finset.range (k.factorial.factorial + 1) |
      p.1.factorial * p.2.factorial = k.factorial.factorial}
```

- `OMA.A108068Partial.six_le_iterated_factorial` · line 101 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A108068Partial.six_le_iterated_factorial {k : ℕ} (hk : 3 ≤ k) : 6 ≤ OMA.S_oeis_a108068.a k.factorial.factorial
```

- `OMA.A108068Partial.solutions_eq_sixPairs_of_bound` · line 106 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A108068Partial.solutions_eq_sixPairs_of_bound {k : ℕ} (hk : 3 ≤ k)
  (hbound : OMA.S_oeis_a108068.a k.factorial.factorial ≤ 6) :
  {p ∈ Finset.range (k.factorial.factorial + 1) ×ˢ Finset.range (k.factorial.factorial + 1) |
      p.1.factorial * p.2.factorial = k.factorial.factorial} =
    OMA.A108068Partial.sixPairs k
```

- `OMA.A108068Partial.factorial_index_suranyi_of_bound` · line 114 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A108068Partial.factorial_index_suranyi_of_bound (hbound : ∀ (n : ℕ), OMA.S_oeis_a108068.a n ≤ 6) {k u v : ℕ}
  (hk : 3 ≤ k) (hu : 2 ≤ u) (huv : u ≤ v) (heq : u.factorial * v.factorial = k.factorial.factorial) :
  u = k ∧ v = k.factorial - 1
```

- `OMA.A108068Partial.greatest_implies_factorial_index_suranyi` · line 124 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A108068Partial.greatest_implies_factorial_index_suranyi (hmain : IsGreatest (Set.range OMA.S_oeis_a108068.a) 6)
  {k u v : ℕ} (hk : 3 ≤ k) (hu : 2 ≤ u) (huv : u ≤ v) (heq : u.factorial * v.factorial = k.factorial.factorial) :
  u = k ∧ v = k.factorial - 1
```

- `OMA.A108068Partial.greatest_excludes_nontrivial_factorial_index` · line 131 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A108068Partial.greatest_excludes_nontrivial_factorial_index (hmain : IsGreatest (Set.range OMA.S_oeis_a108068.a) 6)
  {k u v : ℕ} (hk : 3 ≤ k) (hu : 2 ≤ u) (huv : u ≤ v) (hv : v + 2 ≤ k.factorial) :
  u.factorial * v.factorial ≠ k.factorial.factorial
```

- `OMA.A108068Partial.solutions_as_set` · line 141 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A108068Partial.solutions_as_set (n : ℕ) :
  ↑({p ∈ Finset.range (n + 1) ×ˢ Finset.range (n + 1) | p.1.factorial * p.2.factorial = n}) =
    {p | p.1.factorial * p.2.factorial = n}
```

- `OMA.A108068Partial.representations_finite` · line 149 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A108068Partial.representations_finite (n : ℕ) : {p | p.1.factorial * p.2.factorial = n}.Finite
```

- `OMA.A108068Partial.representations_ncard` · line 154 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A108068Partial.representations_ncard (n : ℕ) :
  {p | p.1.factorial * p.2.factorial = n}.ncard = OMA.S_oeis_a108068.a n
```

- `OMA.A108068Partial.greatest_iff_kane_global` · line 164 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A108068Partial.greatest_iff_kane_global :
  IsGreatest (Set.range OMA.S_oeis_a108068.a) 6 ↔ OMA.A108068Partial.kaneGlobalBound
```
