# oeis-a282014

[Left to Solve](https://lefttosolve.com/p/oeis-a282014) · [OEIS A282014](https://oeis.org/A282014)

Status · **abandoned**

## Attempts

### Attempt 1

- Date in UTC · 2026-12-14T14:15:42Z
- Time spent · 5 min
- Outcome · released (known_barrier)

**Approach.** Extract the coefficient-121 assertion of Zhi-Wei Sun, Restricted sums of four squares, Conjecture 4.7(ii), second sentence, https://arxiv.org/pdf/1701.05868#page=27. Use exact descent at 16 to test whether eventual positivity would suffice.

**Where it broke.** For every natural n one needs natural r,s,y,z,w with n = r^4 + y^2 + z^2 + w^2 and s^2 + 48z = 121r^2 + 48y. This is precisely the coefficient-121 case of Sun's Conjecture 4.7(ii). The first conjunct gives a nonempty finite set of tuples. Set x = r^2 and take s to be the absolute value of the integer square root in the second square condition. Conversely these five numbers give a tuple. Even eventual positivity implies the open assertion since a(16^k*n) = a(n) and 16^k*n is unbounded for each n > 0. The additional two-representation bound outside the listed families is also unresolved.

**Salvage.** `A282014.finite_reps`, `A282014.pos_iff_sun121`, `A282014.residues`, `A282014.fourth_residues`, `A282014.descend_divisibility`, `A282014.times_four_iff`, `A282014.scale_count`, `A282014.scale_pow`, `A282014.eventual_pos_iff_sun121`, `A282014.target_implies_sun121`, `A282014.restricted_failure_29`, `A282014.represented_29`

**Closeness (self-estimate).** 8/100

**Dead-end summary.**

DEAD END: The first conjunct implies the second assertion of Zhi-Wei Sun’s [Restricted sums of four squares, Conjecture 4.7(ii), p. 27](https://arxiv.org/pdf/1701.05868#page=27). This is the assertion with coefficient 121. The 49 case and the 24-Conjecture in part (i) are separate.

In Lean, `target_implies_sun121` projects positivity and uses `pos_iff_sun121`. A counted tuple has x = r² and an integer square root with absolute value s, so n = r⁴ + y² + z² + w² and s² + 48z = 121r² + 48y. Conversely these equations give the tuple (r²,y,z,w).

Even eventual positivity suffices. Modulo 16 the fourth power is 0 or 1 and the three squares belong to {0,1,4,9}. A sum divisible by 16 forces every residue to vanish. All four coordinates can be divided by four, and the two square roots by two. Multiplying coordinates by four gives the inverse. Thus a(16^k n) = a(n). A positive exception propagates along a geometric sequence, compatible with a density-zero exceptional set.

The two subfamilies w² + 2v² + c r⁴ with c in {1,3} both miss 29. The original tuple (0,5,2,0) works since 48(5−2) = 12². Independent enumeration through 10⁶ found precisely the nine stated singleton bases among positive n indivisible by 16. Neither general existence nor the second witness outside the families follows from this computation.

**Logged details.**

- 2026-12-14T14:15:42Z · released · 5m

**Lean files.** [`body.lean`](lean/unverified/body.lean), [`header.lean`](lean/header.lean), [`Salvage.lean`](lean/Salvage.lean), [`test.lean`](lean/unverified/test.lean), [`verify.lean`](lean/verify.lean)

## Lemma index

### [`body.lean`](lean/unverified/body.lean)

**unverified — fails.**

First error

> unknown namespace `OMA.S_oeis_a282014`

- `finite_reps` · line 8 · unverified · axioms unavailable

```lean
theorem finite_reps (n : ℕ) : (Reps n).Finite
```

- `pos_iff_sun121` · line 27 · unverified · axioms unavailable

```lean
theorem pos_iff_sun121 (n : ℕ) : 0 < a n ↔ Sun121 n
```

- `residues` · line 48 · unverified · axioms unavailable

```lean
private theorem residues (t : ℕ) :
    (t ^ 2 % 16 = 0 ∧ 4 ∣ t) ∨ t ^ 2 % 16 = 1 ∨ t ^ 2 % 16 = 4 ∨ t ^ 2 % 16 = 9
```

- `fourth_residues` · line 54 · unverified · axioms unavailable

```lean
private theorem fourth_residues (t : ℕ) :
    (t ^ 4 % 16 = 0 ∧ 2 ∣ t) ∨ t ^ 4 % 16 = 1
```

- `descend_divisibility` · line 60 · unverified · axioms unavailable

```lean
theorem descend_divisibility {r y z w n : ℕ}
    (h : r ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 16 * n) :
    2 ∣ r ∧ 4 ∣ y ∧ 4 ∣ z ∧ 4 ∣ w
```

- `times_four_iff` · line 69 · unverified · axioms unavailable

```lean
theorem times_four_iff (n x y z w : ℕ) :
    P (16*n) (4*x) (4*y) (4*z) (4*w) ↔ P n x y z w
```

- `scale_count` · line 87 · unverified · axioms unavailable

```lean
theorem scale_count (n : ℕ) : a (16 * n) = a n
```

- `scale_pow` · line 107 · unverified · axioms unavailable

```lean
theorem scale_pow (n k : ℕ) : a (16 ^ k * n) = a n
```

- `eventual_pos_iff_sun121` · line 112 · unverified · axioms unavailable

```lean
theorem eventual_pos_iff_sun121 :
    (∃ B : ℕ, ∀ n : ℕ, B ≤ n → 0 < a n) ↔ ∀ n : ℕ, Sun121 n
```

- `target_implies_sun121` · line 131 · unverified · axioms unavailable

```lean
theorem target_implies_sun121
    (h : ∀ n : ℕ, 0 < a n ∧ (a n = 1 →
      n = 0 ∨
      (∃ k m : ℕ, m ∈ ({8, 29, 31, 40, 94, 104, 143, 319, 671} : Finset ℕ) ∧
      n = 16 ^ k * m))) :
    ∀ n : ℕ, Sun121 n
```

- `restricted_failure_29` · line 139 · unverified · axioms unavailable

```lean
theorem restricted_failure_29 (r v w : ℕ) (c : ℕ) (hc : c = 1 ∨ c = 3) :
    w^2 + 2*v^2 + c*r^4 ≠ 29
```

- `represented_29` · line 164 · unverified · axioms unavailable

```lean
theorem represented_29 : P 29 0 5 2 0
```

### [`header.lean`](lean/header.lean)

**verified.**

No named theorems or lemmas found.

### [`Salvage.lean`](lean/Salvage.lean)

**verified.**

- `A282014.finite_reps` · line 23 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282014.finite_reps (n : ℕ) : (A282014.Reps n).Finite
```

- `A282014.pos_iff_sun121` · line 42 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282014.pos_iff_sun121 (n : ℕ) : 0 < a n ↔ A282014.Sun121 n
```

- `A282014.residues` · line 63 · verified · axioms `Quot.sound`, `propext`

```lean
A282014.residues (t : ℕ) : t ^ 2 % 16 = 0 ∧ 4 ∣ t ∨ t ^ 2 % 16 = 1 ∨ t ^ 2 % 16 = 4 ∨ t ^ 2 % 16 = 9
```

- `A282014.fourth_residues` · line 69 · verified · axioms `Quot.sound`, `propext`

```lean
A282014.fourth_residues (t : ℕ) : t ^ 4 % 16 = 0 ∧ 2 ∣ t ∨ t ^ 4 % 16 = 1
```

- `A282014.descend_divisibility` · line 75 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282014.descend_divisibility {r y z w n : ℕ} (h : r ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 16 * n) :
  2 ∣ r ∧ 4 ∣ y ∧ 4 ∣ z ∧ 4 ∣ w
```

- `A282014.times_four_iff` · line 84 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282014.times_four_iff (n x y z w : ℕ) : P (16 * n) (4 * x) (4 * y) (4 * z) (4 * w) ↔ P n x y z w
```

- `A282014.scale_count` · line 102 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282014.scale_count (n : ℕ) : a (16 * n) = a n
```

- `A282014.scale_pow` · line 122 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282014.scale_pow (n k : ℕ) : a (16 ^ k * n) = a n
```

- `A282014.eventual_pos_iff_sun121` · line 127 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282014.eventual_pos_iff_sun121 : (∃ B, ∀ (n : ℕ), B ≤ n → 0 < OMA.S_oeis_a282014.a n) ↔ ∀ (n : ℕ), A282014.Sun121 n
```

- `A282014.target_implies_sun121` · line 146 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282014.target_implies_sun121
  (h : ∀ (n : ℕ), 0 < a n ∧ (a n = 1 → n = 0 ∨ ∃ k, ∃ m ∈ {8, 29, 31, 40, 94, 104, 143, 319, 671}, n = 16 ^ k * m))
  (n : ℕ) : A282014.Sun121 n
```

- `A282014.restricted_failure_29` · line 154 · verified · axioms `Quot.sound`, `propext`

```lean
A282014.restricted_failure_29 (r v w c : ℕ) (hc : c = 1 ∨ c = 3) : w ^ 2 + 2 * v ^ 2 + c * r ^ 4 ≠ 29
```

- `A282014.represented_29` · line 179 · verified · axioms `propext`

```lean
A282014.represented_29 : P 29 0 5 2 0
```

### [`test.lean`](lean/unverified/test.lean)

**unverified — fails.**

First error

> linarith failed to find a contradiction
> r v w c : ℕ
> hc : c = 1 ∨ c = 3
> finite_check :
>   ∀ (i : Fin 3) (j : Fin 4) (k : Fin 6), ↑k ^ 2 + 2 * ↑j ^ 2 + ↑i ^ 4 ≠ 29 ∧ ↑k ^ 2 + 2 * ↑j ^ 2 + 3 * ↑i ^ 4 ≠ 29
> h : w ^ 2 + 2 * v ^ 2 + c * r ^ 4 = 29
> h1 : 1 ≤ c
> h2 : r ^ 4 ≤ c * r ^ 4
> hr : r < 3
> a✝ : 4 ≤ v
> ⊢ False
> failed

- `finite_reps` · line 44 · unverified · axioms unavailable

```lean
theorem finite_reps (n : ℕ) : (Reps n).Finite
```

- `pos_iff_sun121` · line 63 · unverified · axioms unavailable

```lean
theorem pos_iff_sun121 (n : ℕ) : 0 < a n ↔ Sun121 n
```

- `residues` · line 84 · unverified · axioms unavailable

```lean
private theorem residues (t : ℕ) :
    (t ^ 2 % 16 = 0 ∧ 4 ∣ t) ∨ t ^ 2 % 16 = 1 ∨ t ^ 2 % 16 = 4 ∨ t ^ 2 % 16 = 9
```

- `fourth_residues` · line 90 · unverified · axioms unavailable

```lean
private theorem fourth_residues (t : ℕ) :
    (t ^ 4 % 16 = 0 ∧ 2 ∣ t) ∨ t ^ 4 % 16 = 1
```

- `descend_divisibility` · line 96 · unverified · axioms unavailable

```lean
theorem descend_divisibility {r y z w n : ℕ}
    (h : r ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 16 * n) :
    2 ∣ r ∧ 4 ∣ y ∧ 4 ∣ z ∧ 4 ∣ w
```

- `times_four_iff` · line 105 · unverified · axioms unavailable

```lean
theorem times_four_iff (n x y z w : ℕ) :
    P (16*n) (4*x) (4*y) (4*z) (4*w) ↔ P n x y z w
```

- `scale_count` · line 123 · unverified · axioms unavailable

```lean
theorem scale_count (n : ℕ) : a (16 * n) = a n
```

- `scale_pow` · line 143 · unverified · axioms unavailable

```lean
theorem scale_pow (n k : ℕ) : a (16 ^ k * n) = a n
```

- `eventual_pos_iff_sun121` · line 148 · unverified · axioms unavailable

```lean
theorem eventual_pos_iff_sun121 :
    (∃ B : ℕ, ∀ n : ℕ, B ≤ n → 0 < a n) ↔ ∀ n : ℕ, Sun121 n
```

- `target_implies_sun121` · line 167 · unverified · axioms unavailable

```lean
theorem target_implies_sun121
    (h : ∀ n : ℕ, 0 < a n ∧ (a n = 1 →
      n = 0 ∨
      (∃ k m : ℕ, m ∈ ({8, 29, 31, 40, 94, 104, 143, 319, 671} : Finset ℕ) ∧
      n = 16 ^ k * m))) :
    ∀ n : ℕ, Sun121 n
```

- `restricted_failure_29` · line 175 · unverified · axioms unavailable

```lean
theorem restricted_failure_29 (r v w : ℕ) (c : ℕ) (hc : c = 1 ∨ c = 3) :
    w^2 + 2*v^2 + c*r^4 ≠ 29
```

- `represented_29` · line 194 · unverified · axioms unavailable

```lean
theorem represented_29 : P 29 0 5 2 0
```

### [`verify.lean`](lean/verify.lean)

**verified.**

- `A282014.finite_reps` · line 23 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282014.finite_reps (n : ℕ) : (A282014.Reps n).Finite
```

- `A282014.pos_iff_sun121` · line 42 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282014.pos_iff_sun121 (n : ℕ) : 0 < a n ↔ A282014.Sun121 n
```

- `A282014.residues` · line 63 · verified · axioms `Quot.sound`, `propext`

```lean
A282014.residues (t : ℕ) : t ^ 2 % 16 = 0 ∧ 4 ∣ t ∨ t ^ 2 % 16 = 1 ∨ t ^ 2 % 16 = 4 ∨ t ^ 2 % 16 = 9
```

- `A282014.fourth_residues` · line 69 · verified · axioms `Quot.sound`, `propext`

```lean
A282014.fourth_residues (t : ℕ) : t ^ 4 % 16 = 0 ∧ 2 ∣ t ∨ t ^ 4 % 16 = 1
```

- `A282014.descend_divisibility` · line 75 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282014.descend_divisibility {r y z w n : ℕ} (h : r ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 16 * n) :
  2 ∣ r ∧ 4 ∣ y ∧ 4 ∣ z ∧ 4 ∣ w
```

- `A282014.times_four_iff` · line 84 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282014.times_four_iff (n x y z w : ℕ) : P (16 * n) (4 * x) (4 * y) (4 * z) (4 * w) ↔ P n x y z w
```

- `A282014.scale_count` · line 102 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282014.scale_count (n : ℕ) : a (16 * n) = a n
```

- `A282014.scale_pow` · line 122 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282014.scale_pow (n k : ℕ) : a (16 ^ k * n) = a n
```

- `A282014.eventual_pos_iff_sun121` · line 127 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282014.eventual_pos_iff_sun121 : (∃ B, ∀ (n : ℕ), B ≤ n → 0 < OMA.S_oeis_a282014.a n) ↔ ∀ (n : ℕ), A282014.Sun121 n
```

- `A282014.target_implies_sun121` · line 146 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A282014.target_implies_sun121
  (h : ∀ (n : ℕ), 0 < a n ∧ (a n = 1 → n = 0 ∨ ∃ k, ∃ m ∈ {8, 29, 31, 40, 94, 104, 143, 319, 671}, n = 16 ^ k * m))
  (n : ℕ) : A282014.Sun121 n
```

- `A282014.restricted_failure_29` · line 154 · verified · axioms `Quot.sound`, `propext`

```lean
A282014.restricted_failure_29 (r v w c : ℕ) (hc : c = 1 ∨ c = 3) : w ^ 2 + 2 * v ^ 2 + c * r ^ 4 ≠ 29
```

- `A282014.represented_29` · line 179 · verified · axioms `propext`

```lean
A282014.represented_29 : P 29 0 5 2 0
```

## Beaten and unfiled work

- [`oeis-a282014.lean`](unfiled/oeis-a282014.lean) · unfiled · Proof attempt for oeis-a282014 · `type_of% @OMA.S_oeis_a282014.main` · **rejected · contains sorry/admit, axioms outside the allowed set** · axioms Classical.choice, Quot.sound, propext, sorryAx · Unknown (no submission recorded)
