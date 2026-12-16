# oeis-a186189

A186189: Least k such that A074286^(k)(n) = 1 where a^(k) = a(a^(k-1)).

[Left to Solve](https://lefttosolve.com/p/oeis-a186189) · [OEIS A186189](https://oeis.org/A186189)

Status · **abandoned**

## Attempts

### Attempt 1

- Date in UTC · 2026-12-09T09:33:35Z
- Time spent · 4 min
- Outcome · released (known_barrier)

**Approach.** Inverse thresholds T_0=2, T_(j+1)=position of the T_j-th two. The target implies 2^j <= T_j <= 2^(j+1), which forces any existing limiting frequency of twos to equal 1/2.

**Where it broke.** The universal dyadic bounds would settle the open conditional value part of the Kolakoski frequency conjecture: for every real c, if countTwos(n)/n tends to c, then c=1/2. Indeed T_j/T_(j+1) tends to c; the dyadic bounds force c>=1/4 and log(T_j)/j -> log(2). Cesaro averaging the successive logarithmic ratios gives -log(c)=log(2). This does not claim existence of the density.

**Salvage.** `OMA.S_oeis_a186189.prefix_starts_one`, `OMA.S_oeis_a186189.countTwos_lt_self`, `OMA.S_oeis_a186189.countTwos_zero`, `OMA.S_oeis_a186189.countTwos_one`, `OMA.S_oeis_a186189.iterate_eventually_le_one`, `OMA.S_oeis_a186189.exists_least_hitting_time`, `OMA.S_oeis_a186189.iterate_stays_le_one`, `OMA.S_oeis_a186189.iterate_stays_after_hit`, `OMA.S_oeis_a186189.target_implies_dyadic_bounds`

**Closeness (self-estimate).** The least positive hitting time exists for all n, and the exact target implies both required dyadic endpoint bounds. The infinite bounds themselves remain unproved.

**Recorded Lean result.** None in salvage.lean. The exact target is an explicit hypothesis of target_implies_dyadic_bounds; no proof of that hypothesis is asserted. The final analytic implication is an informal proof in proof.md.

**Dead-end summary.**

DEAD END: The target implies the open value part of the Kolakoski frequency conjecture: if the limiting frequency of twos exists, it equals 1/2.

Write f(n)=countTwos(n), let p(m) be the position of the m-th 2, and set T_0=2 and T_(j+1)=p(T_j). Then f^[j](n)>1 iff n>=T_j. The target gives 2^j<=T_j<=2^(j+1). If f(n)/n tends to c, then T_j/T_(j+1)=f(T_(j+1))/T_(j+1) tends to c. The bounds give c>=1/4. Taking logarithms and Cesaro averages gives -log(c)=lim log(T_j)/j=log(2), hence c=1/2.

This implication does not establish existence of the density. The precise open question used here is the conditional value assertion. Nilsson explicitly lists both existence and value as open in Conjecture 1 and the following paragraph, p. 2: https://cs.uwaterloo.ca/journals/JIS/VOL15/Nilsson/nilsson5.pdf . Conditional estimates also appear in Kupin and Rowland: https://arxiv.org/abs/0809.2776 .

The complete informal implication is in proof.md. Direct computation checked every n from 1 through 1,000,000 without a counterexample; there are 500,014 twos in that prefix. Computation details are in compute.py and computation.json.

salvage.lean is a standalone Mathlib file with the exact prefix and count definitions and nine checked lemmas: prefix_starts_one, countTwos_lt_self, countTwos_zero, countTwos_one, iterate_eventually_le_one, exists_least_hitting_time, iterate_stays_le_one, iterate_stays_after_hit, and target_implies_dyadic_bounds. The last lemma formally derives both dyadic endpoint inequalities from the exact target as an explicit hypothesis. The analytic implication from the inverse-threshold bounds to the conditional density assertion is proved informally in proof.md, not formalized in salvage.lean.

The target theorem remains unproved.

**Logged details.**

- 2026-12-09T09:33:35Z · released · 4m

**Lean files.** [`Salvage.lean`](lean/Salvage.lean), [`scratch.lean`](lean/scratch.lean)

## Lemma index

### [`Salvage.lean`](lean/Salvage.lean)

**verified.**

- `OMA.S_oeis_a186189.prefix_starts_one` · line 15 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.S_oeis_a186189.prefix_starts_one (n : ℕ) : ∃ xs, OMA.S_oeis_a186189.kolakoskiPrefix n = 1 :: xs
```

- `OMA.S_oeis_a186189.countTwos_lt_self` · line 23 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a186189.countTwos_lt_self {n : ℕ} (hn : 0 < n) : OMA.S_oeis_a186189.countTwos n < n
```

- `OMA.S_oeis_a186189.countTwos_zero` · line 32 · verified · axioms `propext`

```lean
OMA.S_oeis_a186189.countTwos_zero : OMA.S_oeis_a186189.countTwos 0 = 0
```

- `OMA.S_oeis_a186189.countTwos_one` · line 33 · verified · axioms `propext`

```lean
OMA.S_oeis_a186189.countTwos_one : OMA.S_oeis_a186189.countTwos 1 = 0
```

- `OMA.S_oeis_a186189.iterate_eventually_le_one` · line 35 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a186189.iterate_eventually_le_one (n : ℕ) : ∃ j, 0 < j ∧ OMA.S_oeis_a186189.countTwos^[j] n ≤ 1
```

- `OMA.S_oeis_a186189.exists_least_hitting_time` · line 45 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a186189.exists_least_hitting_time (n : ℕ) :
  ∃ k, IsLeast {j | 0 < j ∧ OMA.S_oeis_a186189.countTwos^[j] n ≤ 1} k
```

- `OMA.S_oeis_a186189.iterate_stays_le_one` · line 50 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.S_oeis_a186189.iterate_stays_le_one {n : ℕ} (hn : n ≤ 1) (j : ℕ) : OMA.S_oeis_a186189.countTwos^[j] n ≤ 1
```

- `OMA.S_oeis_a186189.iterate_stays_after_hit` · line 59 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.S_oeis_a186189.iterate_stays_after_hit {n k j : ℕ} (h : OMA.S_oeis_a186189.countTwos^[k] n ≤ 1) (hkj : k ≤ j) :
  OMA.S_oeis_a186189.countTwos^[j] n ≤ 1
```

- `OMA.S_oeis_a186189.target_implies_dyadic_bounds` · line 65 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a186189.target_implies_dyadic_bounds
  (hmain :
    ∀ (n : ℕ),
      0 < n →
        ∃ k, IsLeast {j | 0 < j ∧ OMA.S_oeis_a186189.countTwos^[j] n ≤ 1} k ∧ (k = Nat.log 2 n ∨ k = Nat.log 2 n + 1))
  {j : ℕ} (hj : 0 < j) :
  OMA.S_oeis_a186189.countTwos^[j] (2 ^ j - 1) ≤ 1 ∧ 1 < OMA.S_oeis_a186189.countTwos^[j] (2 ^ (j + 1))
```

### [`scratch.lean`](lean/scratch.lean)

**verified.**

- `OMA.S_oeis_a186189.prefix_starts_one` · line 15 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.S_oeis_a186189.prefix_starts_one (n : ℕ) : ∃ xs, OMA.S_oeis_a186189.kolakoskiPrefix n = 1 :: xs
```

- `OMA.S_oeis_a186189.countTwos_lt_self` · line 23 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a186189.countTwos_lt_self {n : ℕ} (hn : 0 < n) : OMA.S_oeis_a186189.countTwos n < n
```

- `OMA.S_oeis_a186189.countTwos_zero` · line 32 · verified · axioms `propext`

```lean
OMA.S_oeis_a186189.countTwos_zero : OMA.S_oeis_a186189.countTwos 0 = 0
```

- `OMA.S_oeis_a186189.countTwos_one` · line 33 · verified · axioms `propext`

```lean
OMA.S_oeis_a186189.countTwos_one : OMA.S_oeis_a186189.countTwos 1 = 0
```

- `OMA.S_oeis_a186189.iterate_eventually_le_one` · line 35 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a186189.iterate_eventually_le_one (n : ℕ) : ∃ j, 0 < j ∧ OMA.S_oeis_a186189.countTwos^[j] n ≤ 1
```

- `OMA.S_oeis_a186189.exists_least_hitting_time` · line 45 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a186189.exists_least_hitting_time (n : ℕ) :
  ∃ k, IsLeast {j | 0 < j ∧ OMA.S_oeis_a186189.countTwos^[j] n ≤ 1} k
```

- `OMA.S_oeis_a186189.iterate_stays_le_one` · line 50 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.S_oeis_a186189.iterate_stays_le_one {n : ℕ} (hn : n ≤ 1) (j : ℕ) : OMA.S_oeis_a186189.countTwos^[j] n ≤ 1
```

- `OMA.S_oeis_a186189.iterate_stays_after_hit` · line 59 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.S_oeis_a186189.iterate_stays_after_hit {n k j : ℕ} (h : OMA.S_oeis_a186189.countTwos^[k] n ≤ 1) (hkj : k ≤ j) :
  OMA.S_oeis_a186189.countTwos^[j] n ≤ 1
```

- `OMA.S_oeis_a186189.target_implies_dyadic_bounds` · line 65 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a186189.target_implies_dyadic_bounds
  (hmain :
    ∀ (n : ℕ),
      0 < n →
        ∃ k, IsLeast {j | 0 < j ∧ OMA.S_oeis_a186189.countTwos^[j] n ≤ 1} k ∧ (k = Nat.log 2 n ∨ k = Nat.log 2 n + 1))
  {j : ℕ} (hj : 0 < j) :
  OMA.S_oeis_a186189.countTwos^[j] (2 ^ j - 1) ≤ 1 ∧ 1 < OMA.S_oeis_a186189.countTwos^[j] (2 ^ (j + 1))
```

## Beaten and unfiled work

- [`oeis-a186189.lean`](unfiled/oeis-a186189.lean) · unfiled · Proof attempt for A186189: Least k such that A074286^(k)(n) = 1 where a^(k) = a(a^(k-1)). · `type_of% @OMA.S_oeis_a186189.main` · **rejected · contains sorry/admit, axioms outside the allowed set** · axioms propext, sorryAx · Unknown (no submission recorded)
