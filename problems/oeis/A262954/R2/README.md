# oeis-a262954.R2

[Left to Solve](https://lefttosolve.com/p/oeis-a262954.R2) · [OEIS A262954](https://oeis.org/A262954)

Status · **filed**

## Filed work

- [Pull request 292647](https://github.com/lefttosolve2/open-math-agents/pull/292647) · `reductions/oeis-a262954.R2.lean`

## Attempts

### Attempt 1

- Date in UTC · 2026-12-14T01:42:28Z
- Time spent · unknown
- Outcome · queued

**Approach.** Unrecorded.

**Where it broke.** Unrecorded.

**Salvage.** Unrecorded.

**Closeness (self-estimate).** Unrecorded.

**Dead-end summary.**

No surviving summary.

**Logged details.**

- 2026-12-14T01:42:28Z · queued · reduction

**Lean files.** None published for this attempt.

## Lemma index

### [`oeis-a262954.R2.lean`](../../../../filed/reductions/oeis-a262954.R2.lean)

**verified.**

- `OMA.R_oeis_a262954_R2.finitePairs` · line 37 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a262954_R2.finitePairs (n : ℕ) : {p | OMA.S_oeis_a262954.P n p.1 p.2}.Finite
```

- `OMA.R_oeis_a262954_R2.ofTwo` · line 46 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a262954_R2.ofTwo {n x y u v : ℕ} (h : OMA.S_oeis_a262954.P n x y) (k : OMA.S_oeis_a262954.P n u v)
  (d : x ≠ u ∨ y ≠ v) :
  (0 < n → 0 < OMA.S_oeis_a262954.a n) ∧
    (OMA.S_oeis_a262954.a n = 1 → n ∈ {1, 9, 13, 89, 449, 524, 1049, 2164, 14969, 51334})
```

- `OMA.R_oeis_a262954_R2.small` · line 57 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a262954_R2.small {n : ℕ} (hn : 0 < n) (h : n ≤ 2000000) :
  (0 < n → 0 < OMA.S_oeis_a262954.a n) ∧
    (OMA.S_oeis_a262954.a n = 1 → n ∈ {1, 9, 13, 89, 449, 524, 1049, 2164, 14969, 51334})
```

- `OMA.R_oeis_a262954_R2.prime_sqrt_lt` · line 155 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a262954_R2.prime_sqrt_lt {p : ℕ} (hp : Nat.Prime p) : p.sqrt ^ 2 < p
```

- `OMA.R_oeis_a262954_R2.small_multiple` · line 163 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a262954_R2.small_multiple {p : ℕ} (hp : Nat.Prime p) (hr : IsSquare (-2)) :
  ∃ u v, 0 < u ^ 2 + 2 * v ^ 2 ∧ u ^ 2 + 2 * v ^ 2 < 3 * p ∧ p ∣ u ^ 2 + 2 * v ^ 2
```

- `OMA.R_oeis_a262954_R2.prime_norm` · line 202 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a262954_R2.prime_norm {p : ℕ} (hp : Nat.Prime p) (h : p % 8 = 1 ∨ p % 8 = 3) : ∃ u v, p = u ^ 2 + 2 * v ^ 2
```

- `OMA.R_oeis_a262954_R2.norm_mul` · line 218 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.R_oeis_a262954_R2.norm_mul {m n : ℕ} (hm : ∃ u v, m = u ^ 2 + 2 * v ^ 2) (hn : ∃ u v, n = u ^ 2 + 2 * v ^ 2) :
  ∃ u v, m * n = u ^ 2 + 2 * v ^ 2
```

- `OMA.R_oeis_a262954_R2.allowed_induction` · line 227 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a262954_R2.allowed_induction {r : ℕ} {R : ℕ → Prop} (h₀ : R 0) (h₁ : R 1)
  (hm : ∀ (m n : ℕ), R m → R n → R (m * n)) (hp : ∀ (p : ℕ), Nat.Prime p → p % 8 = 1 ∨ p % 8 = r → R p) {b : ℕ}
  (hb : ∀ (p : ℕ), Nat.Prime p → p ∣ b → p % 8 = 1 ∨ p % 8 = r) : R b
```

- `OMA.R_oeis_a262954_R2.allowed_norm` · line 238 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a262954_R2.allowed_norm {b : ℕ} (h : ∀ (p : ℕ), Nat.Prime p → p ∣ b → p % 8 = 1 ∨ p % 8 = 3) :
  ∃ u v, b = u ^ 2 + 2 * v ^ 2
```

- `OMA.R_oeis_a262954_R2.normOne_mul` · line 242 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.R_oeis_a262954_R2.normOne_mul {m n : ℕ} (hm : ∃ u v, m = u ^ 2 + v ^ 2) (hn : ∃ u v, n = u ^ 2 + v ^ 2) :
  ∃ u v, m * n = u ^ 2 + v ^ 2
```

- `OMA.R_oeis_a262954_R2.allowed_one` · line 248 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a262954_R2.allowed_one {b : ℕ} (h : ∀ (p : ℕ), Nat.Prime p → p ∣ b → p % 8 = 1 ∨ p % 8 = 5) :
  ∃ u v, b = u ^ 2 + v ^ 2
```

- `OMA.R_oeis_a262954_R2.square_cases` · line 255 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.R_oeis_a262954_R2.square_cases (a : ℕ) :
  a ^ 2 % 8 = 0 ∧ a % 4 = 0 ∨ a ^ 2 % 8 = 1 ∧ a % 2 = 1 ∨ a ^ 2 % 8 = 4 ∧ a % 4 = 2
```

- `OMA.R_oeis_a262954_R2.five_form` · line 261 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a262954_R2.five_form {m : ℕ} (h : ∃ u v, m = u ^ 2 + v ^ 2) (hm : m % 8 = 5) :
  ∃ a b, Odd a ∧ Odd b ∧ m = a ^ 2 + (2 * b) ^ 2
```

- `OMA.R_oeis_a262954_R2.five_product` · line 271 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a262954_R2.five_product {p q : ℕ} (hp : ∃ u v, p = u ^ 2 + v ^ 2) (hq : ∃ u v, q = u ^ 2 + v ^ 2)
  (hp' : p % 8 = 5) (hq' : q % 8 = 5) : ∃ u z, p * q = u ^ 2 + 64 * z ^ 2
```

- `OMA.R_oeis_a262954_R2.norm_of_good` · line 294 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a262954_R2.norm_of_good {N : ℕ} (hn : N % 8 = 1)
  (h :
    ∃ k b,
      N = k ^ 2 * b ∧
        ((∀ (p : ℕ), Nat.Prime p → p ∣ b → p % 8 = 1 ∨ p % 8 = 3) ∨
          ∀ (p : ℕ), Nat.Prime p → p ∣ b → p % 8 = 1 ∨ p % 8 = 5)) :
  (∃ u v, N = u ^ 2 + 2 * v ^ 2) ∨ ∃ u z, N = u ^ 2 + 64 * z ^ 2
```

- `OMA.R_oeis_a262954_R2.normalized` · line 320 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a262954_R2.normalized {m : ℕ}
  (h :
    ∃ k b,
      8 * m + 1 = k ^ 2 * b ∧
        ((∀ (p : ℕ), Nat.Prime p → p ∣ b → p % 8 = 1 ∨ p % 8 = 3) ∨
          ∀ (p : ℕ), Nat.Prime p → p ∣ b → p % 8 = 1 ∨ p % 8 = 5)) :
  ∃ u z, Odd u ∧ (8 * m + 1 = u ^ 2 + 8 * z ^ 2 ∨ 8 * m + 1 = u ^ 2 + 64 * z ^ 2)
```

- `OMA.R_oeis_a262954_R2.usable_pair` · line 333 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a262954_R2.usable_pair {n x : ℕ}
  (h :
    x ^ 4 < n ∧
      (∃ k b,
          8 * (n - x ^ 4) + 1 = k ^ 2 * b ∧
            ((∀ (p : ℕ), Nat.Prime p → p ∣ b → p % 8 = 1 ∨ p % 8 = 3) ∨
              ∀ (p : ℕ), Nat.Prime p → p ∣ b → p % 8 = 1 ∨ p % 8 = 5)) ∧
        (∀ (z : ℕ), n - x ^ 4 ≠ z ^ 2) ∧ ∀ (z : ℕ), n - x ^ 4 ≠ 8 * z ^ 2) :
  ∃ y, OMA.S_oeis_a262954.P n x y
```

- `OMA.R_oeis_a262954_R2.allowed_residue` · line 354 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a262954_R2.allowed_residue {b r : ℕ} (hr : r = 3 ∨ r = 5)
  (h : ∀ (p : ℕ), Nat.Prime p → p ∣ b → p % 8 = 1 ∨ p % 8 = r) (hb : b ≠ 0) : b % 8 = 1 ∨ b % 8 = r
```

- `OMA.R_oeis_a262954_R2.squarefree_residue` · line 365 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a262954_R2.squarefree_residue {k b m : ℕ} (he : k ^ 2 * b = 8 * m + 1) : 0 < k ∧ b % 8 = 1
```

- `OMA.R_oeis_a262954_R2.few_primes` · line 378 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a262954_R2.few_primes {m r k b : ℕ} (hr : r = 3 ∨ r = 5) (he : k ^ 2 * b = 8 * m + 1) (hb : Squarefree b)
  (hf : {p ∈ (8 * m + 1).primeFactors | (8 * m + 1).factorization p % 2 = 1 ∧ p % 8 ≠ 1 ∧ p % 8 ≠ r}.card < 2) (p : ℕ) :
  Nat.Prime p → p ∣ b → p % 8 = 1 ∨ p % 8 = r
```

- `OMA.R_oeis_a262954_R2.sifted_pair` · line 411 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a262954_R2.sifted_pair {n x r : ℕ} (hr : r = 3 ∨ r = 5) (hx : x ^ 4 < n) (h₁ : ∀ (z : ℕ), n - x ^ 4 ≠ z ^ 2)
  (h₂ : ∀ (z : ℕ), n - x ^ 4 ≠ 8 * z ^ 2)
  (hf :
    {p ∈ (8 * (n - x ^ 4) + 1).primeFactors |
          (8 * (n - x ^ 4) + 1).factorization p % 2 = 1 ∧ p % 8 ≠ 1 ∧ p % 8 ≠ r}.card <
      2) :
  ∃ y, OMA.S_oeis_a262954.P n x y
```

- `OMA.R_oeis_a262954_R2.distinct_indices` · line 423 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a262954_R2.distinct_indices (S : Finset (ℕ × ℕ)) (E : ℕ × ℕ → Finset ℕ) (htags : ∀ t ∈ S, t.1 ∈ {3, 5})
  (hsize : 13 ≤ S.card) (hsum : 3 * ∑ t ∈ S, (E t).card ≤ 5 * S.card) :
  ∃ t ∈ S, ∃ u ∈ S, (E t).card < 2 ∧ (E u).card < 2 ∧ t.2 ≠ u.2
```

- `OMA.R_oeis_a262954_R2.main` · line 451 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a262954_R2.main :
  OMA.R_oeis_a262954_R2.H1 →
    OMA.R_oeis_a262954_R2.H2 →
      ∀ (n : ℕ),
        0 < n →
          (0 < n → 0 < OMA.S_oeis_a262954.a n) ∧
            (OMA.S_oeis_a262954.a n = 1 → n ∈ {1, 9, 13, 89, 449, 524, 1049, 2164, 14969, 51334})
```
