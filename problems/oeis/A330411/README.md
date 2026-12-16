# oeis-a330411

A330411: a(n) is the index of the first 0 term in the rumor sequence with initial 0th term 1 and parameters b = 3 and n.

[Left to Solve](https://lefttosolve.com/p/oeis-a330411) · [OEIS A330411](https://oeis.org/A330411)

Status · **abandoned**

## Attempts

### Attempt 1

- Date in UTC · 2026-12-09T07:32:46Z
- Time spent · 4 min
- Outcome · released (known_barrier)

**Approach.** Specialize the exact eventual-zero assertion to b=2, offset n>=2, and integer seed n. Its Euclidean quotient digits are binary. Telescope the recurrence to obtain a finite sum representation of n/2^n if the sequence reaches zero.

**Where it broke.** The missing universal termination step implies Erdős problem 261, part ii: for every positive integer n, n/2^n is a sum of at least two distinct positive-index terms a/2^a. Specifically, set r_0=n and r_j=2*r_(j-1) mod (n+j), and d_j=floor(2*r_(j-1)/(n+j)). Each d_j is 0 or 1. At any zero r_K, n/2^n=sum_(j=1)^K d_j*(n+j)/2^(n+j). The selected indices are distinct and exceed n. For n>=2 the first digit is 1 but its contribution is strictly smaller than n/2^n, so at least one other digit is 1. For n=1 use 1/2=3/2^3+6/2^6+8/2^8. Thus a proof of the exact target would settle the all-positive-n question, beyond the known infinitely-many-n result.

**Salvage.** `OMA.A330411Barrier.zero_persists`, `OMA.A330411Barrier.nonneg_succ`, `OMA.A330411Barrier.lt_modulus_succ`, `OMA.A330411Barrier.binary_bounds`, `OMA.A330411Barrier.digit_binary`, `OMA.A330411Barrier.digit_step`, `OMA.A330411Barrier.weighted_step`, `OMA.A330411Barrier.telescoping`, `OMA.A330411Barrier.representation_of_zero`, `OMA.A330411Barrier.digit_first`, `OMA.A330411Barrier.finite_representation_of_zero`, `OMA.A330411Barrier.one_representation`, `OMA.A330411Barrier.target_implies_erdos261_part_ii`

**Closeness (self-estimate).** A complete conditional reduction to the specific open Erdős problem is proved in Lean; no unconditional proof of universal rumor termination or counterexample is established.

**Recorded Lean result.** None in the final salvage proof. The original eventual-zero assertion remains unproved; the fully proved conditional implication treats it only as an explicit hypothesis.

**Dead-end summary.**

DEAD END: The exact universal rumor-sequence target implies Erdős problem 261, part ii, a specific open finite-representation problem.

For n>=2 specialize to b=2, offset n, seed n. Put r_j=z(2,n,n,j) and d_j=floor(2*r_(j-1)/(n+j)). The remainder bounds give d_j in {0,1}. At a zero r_K, telescoping gives

    n/2^n = sum_(j=1)^K d_j*(n+j)/2^(n+j).

The selected indices n+j are distinct and greater than n. The first digit is 1, but (n+1)/2^(n+1)<n/2^n, so another term is required. For n=1 use 1/2=3/2^3+6/2^6+8/2^8. Thus termination for the exact target gives at least two distinct positive indices for every positive n, settling the all-positive-n part of Erdős 261.

Sources: https://www.erdosproblems.com/261 ; Tengely, Ulas, and Zygadło, On a Diophantine equation of Erdős and Graham, https://arxiv.org/abs/2008.01501 . The infinitely-many-n result and the computation through 10000 do not settle this universal assertion.

The complete conditional implication is proved in `salvage.lean` as `OMA.A330411Barrier.target_implies_erdos261_part_ii`. Its hypothesis is the exact target proposition, and its conclusion is the finite-set formulation of Erdős 261 part ii. Supporting lemmas prove zero persistence, remainder bounds, binary digits, the weighted step, the telescoping identity, and extraction of a finite representation with at least two terms. No unconditional termination theorem is claimed. The detailed informal implication is in `proof.md`.

Finite computations: all 13275 triples with 2<=b<=10, 1<=n<=50, -3<=z0<=n terminated within 100000 steps; the first 100 base-3, seed-1 values were computed. Finite evidence supplies neither the missing universal termination proof nor a counterexample.

**Logged details.**

- 2026-12-09T07:32:46Z · released · 4m

**Lean files.** [`Salvage.lean`](lean/Salvage.lean), [`verify.lean`](lean/verify.lean)

## Lemma index

### [`Salvage.lean`](lean/Salvage.lean)

**verified.**

- `OMA.A330411Barrier.zero_persists` · line 15 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A330411Barrier.zero_persists (b n : ℕ) (a : ℤ) (K : ℕ) (h : OMA.S_oeis_a330411.z b n a K = 0) (k : ℕ) :
  K ≤ k → OMA.S_oeis_a330411.z b n a k = 0
```

- `OMA.A330411Barrier.nonneg_succ` · line 25 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A330411Barrier.nonneg_succ (b n k : ℕ) (a : ℤ) : 0 ≤ OMA.S_oeis_a330411.z b n a (k + 1)
```

- `OMA.A330411Barrier.lt_modulus_succ` · line 28 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A330411Barrier.lt_modulus_succ (b n k : ℕ) (a : ℤ) : OMA.S_oeis_a330411.z b n a (k + 1) < ↑(k + 1 + n)
```

- `OMA.A330411Barrier.binary_bounds` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A330411Barrier.binary_bounds (n j : ℕ) :
  0 ≤ OMA.S_oeis_a330411.z 2 n (↑n) j ∧ OMA.S_oeis_a330411.z 2 n (↑n) j < ↑(j + 1 + n)
```

- `OMA.A330411Barrier.digit_binary` · line 46 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A330411Barrier.digit_binary (n j : ℕ) : OMA.A330411Barrier.digit n j = 0 ∨ OMA.A330411Barrier.digit n j = 1
```

- `OMA.A330411Barrier.digit_step` · line 53 · verified · axioms `propext`

```lean
OMA.A330411Barrier.digit_step (n j : ℕ) :
  OMA.S_oeis_a330411.z 2 n (↑n) (j + 1) =
    2 * OMA.S_oeis_a330411.z 2 n (↑n) j - ↑(j + 1 + n) * OMA.A330411Barrier.digit n j
```

- `OMA.A330411Barrier.weighted_step` · line 59 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A330411Barrier.weighted_step (n j : ℕ) :
  ↑(OMA.S_oeis_a330411.z 2 n (↑n) j) / 2 ^ (n + j) =
    ↑(OMA.S_oeis_a330411.z 2 n (↑n) (j + 1)) / 2 ^ (n + j + 1) +
      ↑(OMA.A330411Barrier.digit n j) * ↑(n + j + 1) / 2 ^ (n + j + 1)
```

- `OMA.A330411Barrier.telescoping` · line 69 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A330411Barrier.telescoping (n K : ℕ) :
  ↑n / 2 ^ n =
    ↑(OMA.S_oeis_a330411.z 2 n (↑n) K) / 2 ^ (n + K) +
      ∑ j ∈ Finset.range K, ↑(OMA.A330411Barrier.digit n j) * ↑(n + j + 1) / 2 ^ (n + j + 1)
```

- `OMA.A330411Barrier.representation_of_zero` · line 83 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A330411Barrier.representation_of_zero (n K : ℕ) (h : OMA.S_oeis_a330411.z 2 n (↑n) K = 0) :
  ↑n / 2 ^ n = ∑ j ∈ Finset.range K, ↑(OMA.A330411Barrier.digit n j) * ↑(n + j + 1) / 2 ^ (n + j + 1)
```

- `OMA.A330411Barrier.digit_first` · line 88 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A330411Barrier.digit_first (n : ℕ) (hn : 1 ≤ n) : OMA.A330411Barrier.digit n 0 = 1
```

- `OMA.A330411Barrier.finite_representation_of_zero` · line 99 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A330411Barrier.finite_representation_of_zero (n K : ℕ) (hn : 2 ≤ n) (hzero : OMA.S_oeis_a330411.z 2 n (↑n) K = 0) :
  ∃ A, 2 ≤ A.card ∧ (∀ a ∈ A, n < a) ∧ ↑n / 2 ^ n = ∑ a ∈ A, ↑a / 2 ^ a
```

- `OMA.A330411Barrier.one_representation` · line 145 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A330411Barrier.one_representation : 1 / 2 = 3 / 2 ^ 3 + 6 / 2 ^ 6 + 8 / 2 ^ 8
```

- `OMA.A330411Barrier.target_implies_erdos261_part_ii` · line 148 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A330411Barrier.target_implies_erdos261_part_ii
  (H : ∀ (b n : ℕ), 1 < b → 0 < n → ∀ (z0 : ℤ), ∃ K, ∀ (k : ℕ), K ≤ k → OMA.S_oeis_a330411.z b n z0 k = 0) (n : ℕ) :
  0 < n → ∃ A, 2 ≤ A.card ∧ (∀ a ∈ A, 0 < a) ∧ ↑n / 2 ^ n = ∑ a ∈ A, ↑a / 2 ^ a
```

### [`verify.lean`](lean/verify.lean)

**verified.**

- `OMA.A330411Barrier.zero_persists` · line 15 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A330411Barrier.zero_persists (b n : ℕ) (a : ℤ) (K : ℕ) (h : OMA.S_oeis_a330411.z b n a K = 0) (k : ℕ) :
  K ≤ k → OMA.S_oeis_a330411.z b n a k = 0
```

- `OMA.A330411Barrier.nonneg_succ` · line 25 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A330411Barrier.nonneg_succ (b n k : ℕ) (a : ℤ) : 0 ≤ OMA.S_oeis_a330411.z b n a (k + 1)
```

- `OMA.A330411Barrier.lt_modulus_succ` · line 28 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A330411Barrier.lt_modulus_succ (b n k : ℕ) (a : ℤ) : OMA.S_oeis_a330411.z b n a (k + 1) < ↑(k + 1 + n)
```

- `OMA.A330411Barrier.binary_bounds` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A330411Barrier.binary_bounds (n j : ℕ) :
  0 ≤ OMA.S_oeis_a330411.z 2 n (↑n) j ∧ OMA.S_oeis_a330411.z 2 n (↑n) j < ↑(j + 1 + n)
```

- `OMA.A330411Barrier.digit_binary` · line 46 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A330411Barrier.digit_binary (n j : ℕ) : OMA.A330411Barrier.digit n j = 0 ∨ OMA.A330411Barrier.digit n j = 1
```

- `OMA.A330411Barrier.digit_step` · line 53 · verified · axioms `propext`

```lean
OMA.A330411Barrier.digit_step (n j : ℕ) :
  OMA.S_oeis_a330411.z 2 n (↑n) (j + 1) =
    2 * OMA.S_oeis_a330411.z 2 n (↑n) j - ↑(j + 1 + n) * OMA.A330411Barrier.digit n j
```

- `OMA.A330411Barrier.weighted_step` · line 59 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A330411Barrier.weighted_step (n j : ℕ) :
  ↑(OMA.S_oeis_a330411.z 2 n (↑n) j) / 2 ^ (n + j) =
    ↑(OMA.S_oeis_a330411.z 2 n (↑n) (j + 1)) / 2 ^ (n + j + 1) +
      ↑(OMA.A330411Barrier.digit n j) * ↑(n + j + 1) / 2 ^ (n + j + 1)
```

- `OMA.A330411Barrier.telescoping` · line 69 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A330411Barrier.telescoping (n K : ℕ) :
  ↑n / 2 ^ n =
    ↑(OMA.S_oeis_a330411.z 2 n (↑n) K) / 2 ^ (n + K) +
      ∑ j ∈ Finset.range K, ↑(OMA.A330411Barrier.digit n j) * ↑(n + j + 1) / 2 ^ (n + j + 1)
```

- `OMA.A330411Barrier.representation_of_zero` · line 83 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A330411Barrier.representation_of_zero (n K : ℕ) (h : OMA.S_oeis_a330411.z 2 n (↑n) K = 0) :
  ↑n / 2 ^ n = ∑ j ∈ Finset.range K, ↑(OMA.A330411Barrier.digit n j) * ↑(n + j + 1) / 2 ^ (n + j + 1)
```

- `OMA.A330411Barrier.digit_first` · line 88 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A330411Barrier.digit_first (n : ℕ) (hn : 1 ≤ n) : OMA.A330411Barrier.digit n 0 = 1
```

- `OMA.A330411Barrier.finite_representation_of_zero` · line 99 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A330411Barrier.finite_representation_of_zero (n K : ℕ) (hn : 2 ≤ n) (hzero : OMA.S_oeis_a330411.z 2 n (↑n) K = 0) :
  ∃ A, 2 ≤ A.card ∧ (∀ a ∈ A, n < a) ∧ ↑n / 2 ^ n = ∑ a ∈ A, ↑a / 2 ^ a
```

- `OMA.A330411Barrier.one_representation` · line 145 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A330411Barrier.one_representation : 1 / 2 = 3 / 2 ^ 3 + 6 / 2 ^ 6 + 8 / 2 ^ 8
```

- `OMA.A330411Barrier.target_implies_erdos261_part_ii` · line 148 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.A330411Barrier.target_implies_erdos261_part_ii
  (H : ∀ (b n : ℕ), 1 < b → 0 < n → ∀ (z0 : ℤ), ∃ K, ∀ (k : ℕ), K ≤ k → OMA.S_oeis_a330411.z b n z0 k = 0) (n : ℕ) :
  0 < n → ∃ A, 2 ≤ A.card ∧ (∀ a ∈ A, 0 < a) ∧ ↑n / 2 ^ n = ∑ a ∈ A, ↑a / 2 ^ a
```

## Beaten and unfiled work

- [`oeis-a330411.lean`](unfiled/oeis-a330411.lean) · unfiled · Proof attempt for A330411: a(n) is the index of the first 0 term in the rumor sequence with initial 0th term 1 and parameters b = 3 and n. · `type_of% @OMA.S_oeis_a330411.main` · **rejected · contains sorry/admit, axioms outside the allowed set** · axioms sorryAx · Unknown (no submission recorded)
