# oeis-a270390

A270390: Greatest common divisor of 2^n-1 and 5^n-1.

[Left to Solve](https://lefttosolve.com/p/oeis-a270390) · [OEIS A270390](https://oeis.org/A270390)

Status · **abandoned**

## Attempts

### Attempt 1

- Date in UTC · 2026-12-14T08:07:38Z
- Time spent · unknown
- Outcome · no outcome logged

**Approach.** Unrecorded.

**Where it broke.** Unrecorded.

**Salvage.** Unrecorded.

**Closeness (self-estimate).** Unrecorded.

**Dead-end summary.**

No surviving summary.

**Lean files.** [`2026-12-14-01-check.lean`](lean/2026-12-14-01-check.lean), [`2026-12-14-01-more.lean`](lean/unverified/2026-12-14-01-more.lean), [`2026-12-14-01-Salvage.lean`](lean/2026-12-14-01-Salvage.lean)

### Attempt 2

- Date in UTC · 2026-12-14T10:37:58Z
- Time spent · 3 min
- Outcome · released (known_barrier)

**Approach.** Identify the (2,5) instance of Ailon–Rudnick Conjecture A and prove that it implies Conjecture B for the nonsingular primitive integer matrix A = [[6,4],[4,6]] with multiplicatively independent eigenvalues 2 and 10.

**Where it broke.** The missing infinitude is exactly that of positive n with A^n primitive. For A^n = [[x,y],[y,x]], any common divisor of x-1 and y divides 2^n-1 and 10^n-1, hence also 5^n-1. Conversely each common divisor of 2^n-1 and 5^n-1 is odd and divides both 2(x-1) and 2y, so it divides x-1 and y. This gives equality of the positive index sets.

**Salvage.** `A270390.power_entries`, `A270390.cast_pow_sub_one`, `A270390.entries_dvd_gcd`, `A270390.cancel_two`, `A270390.gcd_dvd_entries`, `A270390.primitive_iff`, `A270390.conjectureB_iff`

**Closeness (self-estimate).** 0/100

**Dead-end summary.**

DEAD END: The desired infinitude would settle Ailon–Rudnick Conjecture B for the matrix
\(A=\begin{pmatrix}6&4\\4&6\end{pmatrix}\), as well as Conjecture A for \((2,5)\).
See [Ailon and Rudnick, pp. 1–2](https://arxiv.org/pdf/math/0202102).

The determinant is 20. The entries 5 and 4 of \(A-I\) are coprime, and the eigenvalues 2 and 10 are multiplicatively independent by unique factorization. Conjecture B for this matrix asks for infinitely many positive \(n\) such that the entries of \(A^n-I\) are coprime.

Write \(A^n=\begin{pmatrix}x&y\\y&x\end{pmatrix}\). Then \(x+y=10^n\) and \(x-y=2^n\). Any common divisor of \(x-1,y\) divides \(2^n-1\) and \(10^n-1\), hence divides \((10^n-1)-5^n(2^n-1)=5^n-1\). Conversely any common divisor of \(2^n-1,5^n-1\) divides \(10^n-1\), so it divides \(2(x-1)\) and \(2y\). It is odd for positive \(n\), giving the converse.

The equivalence is proved in `A270390.conjectureB_iff`. The missing step is infinitude itself. The function-field theorem in the cited paper treats polynomials. At prime indices alone one still needs an avoidance argument, since for instance \(\gcd(2^{179}-1,5^{179}-1)=359\).

**Logged details.**

- 2026-12-14T10:37:58Z · released · 3m

**Lean files.** [`2026-12-14-02-Salvage.lean`](lean/2026-12-14-02-Salvage.lean), [`2026-12-14-02-test.lean`](lean/2026-12-14-02-test.lean)

## Lemma index

### [`2026-12-14-01-check.lean`](lean/2026-12-14-01-check.lean)

**verified.**

No named theorems or lemmas found.

### [`2026-12-14-01-more.lean`](lean/unverified/2026-12-14-01-more.lean)

**unverified — fails.**

First error

> Unknown constant `Matrix.pow_apply`

No named theorems or lemmas found.

### [`2026-12-14-01-Salvage.lean`](lean/2026-12-14-01-Salvage.lean)

**verified.**

- `A270390.upper_power` · line 16 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A270390.upper_power.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  (A : Matrix ι ι ℤ) (B : Matrix κ κ ℤ) (C : Matrix ι κ ℤ) (n : ℕ) :
  ∃ X, Matrix.fromBlocks A C 0 B ^ n = Matrix.fromBlocks (A ^ n) X 0 (B ^ n)
```

- `A270390.dvd_det_power` · line 24 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A270390.dvd_det_power.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℤ} {d t n : ℕ} (ha : A.det = ↑t)
  (ht : 0 < t) (h : ∀ (i j : ι), ↑d ∣ (A ^ n - 1) i j) : d ∣ t ^ n - 1
```

- `A270390.primitive_of_gcd` · line 37 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A270390.primitive_of_gcd.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [DecidableEq κ] {A : Matrix ι ι ℤ} {B : Matrix κ κ ℤ} (C : Matrix ι κ ℤ) (ha : A.det = 2) (hb : B.det = 5) {n : ℕ}
  (hn : (2 ^ n - 1).gcd (5 ^ n - 1) = 1) : A270390.Primitive (Matrix.fromBlocks A C 0 B ^ n)
```

- `A270390.target_implies_block_family` · line 56 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A270390.target_implies_block_family.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [DecidableEq κ] (h : {n | 0 < n ∧ (2 ^ n - 1).gcd (5 ^ n - 1) = 1}.Infinite) :
  {n |
      0 < n ∧
        ∀ (A : Matrix ι ι ℤ) (B : Matrix κ κ ℤ) (C : Matrix ι κ ℤ),
          A.det = 2 → B.det = 5 → A270390.Primitive (Matrix.fromBlocks A C 0 B ^ n)}.Infinite
```

- `A270390.singleton_det` · line 69 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A270390.singleton_det (t : ℤ) : (A270390.singletonBlock t).det = t
```

- `A270390.singleton_iff` · line 73 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A270390.singleton_iff {n : ℕ} (hn : 0 < n) :
  A270390.Primitive (Matrix.fromBlocks (A270390.singletonBlock 2) 0 0 (A270390.singletonBlock 5) ^ n) ↔
    (2 ^ n - 1).gcd (5 ^ n - 1) = 1
```

- `A270390.block_family_iff` · line 93 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A270390.block_family_iff :
  {n |
        0 < n ∧
          ∀ (I J : Type) [inst : Fintype I] [inst_1 : DecidableEq I] [inst_2 : Fintype J] [inst_3 : DecidableEq J]
            (A : Matrix I I ℤ) (B : Matrix J J ℤ) (C : Matrix I J ℤ),
            A.det = 2 → B.det = 5 → A270390.Primitive (Matrix.fromBlocks A C 0 B ^ n)}.Infinite ↔
    {n | 0 < n ∧ (2 ^ n - 1).gcd (5 ^ n - 1) = 1}.Infinite
```

### [`2026-12-14-02-Salvage.lean`](lean/2026-12-14-02-Salvage.lean)

**verified.**

- `A270390.power_entries` · line 14 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A270390.power_entries (n : ℕ) : ∃ x y, A270390.A ^ n = !![x, y; y, x] ∧ x + y = 10 ^ n ∧ x - y = 2 ^ n
```

- `A270390.cast_pow_sub_one` · line 34 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A270390.cast_pow_sub_one (d b n : ℕ) (hb : 0 < b) : d ∣ b ^ n - 1 ↔ ↑d ∣ ↑b ^ n - 1
```

- `A270390.entries_dvd_gcd` · line 39 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A270390.entries_dvd_gcd (n d : ℕ) (h : ∀ (i j : Fin 2), ↑d ∣ (A270390.A ^ n - 1) i j) : d ∣ (2 ^ n - 1).gcd (5 ^ n - 1)
```

- `A270390.cancel_two` · line 63 · verified · axioms `Quot.sound`, `propext`

```lean
A270390.cancel_two {n : ℕ} (hn : 0 < n) {d z : ℤ} (hd : d ∣ 2 ^ n - 1) (hz : d ∣ 2 * z) : d ∣ z
```

- `A270390.gcd_dvd_entries` · line 71 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A270390.gcd_dvd_entries {n d : ℕ} (hn : 0 < n) (h : d ∣ (2 ^ n - 1).gcd (5 ^ n - 1)) (i j : Fin 2) :
  ↑d ∣ (A270390.A ^ n - 1) i j
```

- `A270390.primitive_iff` · line 95 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A270390.primitive_iff {n : ℕ} (hn : 0 < n) : A270390.PrimitivePower n ↔ (2 ^ n - 1).gcd (5 ^ n - 1) = 1
```

- `A270390.conjectureB_iff` · line 103 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A270390.conjectureB_iff :
  {n | 0 < n ∧ A270390.PrimitivePower n}.Infinite ↔ {n | 0 < n ∧ (2 ^ n - 1).gcd (5 ^ n - 1) = 1}.Infinite
```

### [`2026-12-14-02-test.lean`](lean/2026-12-14-02-test.lean)

**verified.**

- `A270390.power_entries` · line 14 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A270390.power_entries (n : ℕ) : ∃ x y, A270390.A ^ n = !![x, y; y, x] ∧ x + y = 10 ^ n ∧ x - y = 2 ^ n
```

- `A270390.cast_pow_sub_one` · line 34 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A270390.cast_pow_sub_one (d b n : ℕ) (hb : 0 < b) : d ∣ b ^ n - 1 ↔ ↑d ∣ ↑b ^ n - 1
```

- `A270390.entries_dvd_gcd` · line 39 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A270390.entries_dvd_gcd (n d : ℕ) (h : ∀ (i j : Fin 2), ↑d ∣ (A270390.A ^ n - 1) i j) : d ∣ (2 ^ n - 1).gcd (5 ^ n - 1)
```

- `A270390.cancel_two` · line 63 · verified · axioms `Quot.sound`, `propext`

```lean
A270390.cancel_two {n : ℕ} (hn : 0 < n) {d z : ℤ} (hd : d ∣ 2 ^ n - 1) (hz : d ∣ 2 * z) : d ∣ z
```

- `A270390.gcd_dvd_entries` · line 71 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A270390.gcd_dvd_entries {n d : ℕ} (hn : 0 < n) (h : d ∣ (2 ^ n - 1).gcd (5 ^ n - 1)) (i j : Fin 2) :
  ↑d ∣ (A270390.A ^ n - 1) i j
```

- `A270390.primitive_iff` · line 95 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A270390.primitive_iff {n : ℕ} (hn : 0 < n) : A270390.PrimitivePower n ↔ (2 ^ n - 1).gcd (5 ^ n - 1) = 1
```

- `A270390.conjectureB_iff` · line 103 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A270390.conjectureB_iff :
  {n | 0 < n ∧ A270390.PrimitivePower n}.Infinite ↔ {n | 0 < n ∧ (2 ^ n - 1).gcd (5 ^ n - 1) = 1}.Infinite
```

## Beaten and unfiled work

- [`oeis-a270390.lean`](unfiled/oeis-a270390.lean) · unfiled · Proof attempt for A270390: Greatest common divisor of 2^n-1 and 5^n-1. · `type_of% @OMA.S_oeis_a270390.main` · **rejected · contains sorry/admit, axioms outside the allowed set** · axioms propext, sorryAx · Unknown (no submission recorded)
