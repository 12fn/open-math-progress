# oeis-a245204

A245204: The unique integer r with |r| < prime(n)/2 such that E{prime(n)-3}(1/4) == r (mod prime(n)), where Em(x) denotes the Euler polynom

[Left to Solve](https://lefttosolve.com/p/oeis-a245204) · [OEIS A245204](https://oeis.org/A245204)

Status · **abandoned**

## Attempts

### Attempt 1

- Date in UTC · 2026-12-09T13:09:56Z
- Time spent · 24 min
- Outcome · capacity → released

**Approach.** Unrecorded.

**Where it broke.** Unrecorded.

**Salvage.** Unrecorded.

**Closeness (self-estimate).** Unrecorded.

**Dead-end summary.**

No surviving summary.

**Logged details.**

- 2026-12-09T13:10:00Z · released · 24m

**Lean files.** [`A245204Defs.lean`](lean/A245204Defs.lean), [`Query.lean`](lean/Query.lean), [`Verify.lean`](lean/Verify.lean), [`Salvage.lean`](lean/Salvage.lean)

## Lemma index

### [`A245204Defs.lean`](lean/A245204Defs.lean)

**verified.**

No named theorems or lemmas found.

### [`Query.lean`](lean/Query.lean)

**verified.**

No named theorems or lemmas found.

### [`Verify.lean`](lean/Verify.lean)

**verified (not standalone, imports `A245204Defs.lean`).**

- `A245204.tab_length` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A245204.tab_length (n : ℕ) : (OMA.S_oeis_a245204.eulerTab n).length = n
```

- `A245204.tab_agrees` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A245204.tab_agrees {k n : ℕ} (h : k < n) : (OMA.S_oeis_a245204.eulerTab n).getD k 0 = OMA.S_oeis_a245204.eulerQuarter k
```

- `A245204.quarter_rec` · line 20 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A245204.quarter_rec (n : ℕ) :
  OMA.S_oeis_a245204.eulerQuarter n =
    (1 / 4) ^ n - 1 / 2 * ∑ k ∈ Finset.range n, ↑(n.choose k) * OMA.S_oeis_a245204.eulerQuarter k
```

- `A245204.U_rec` · line 43 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A245204.U_rec (n : ℕ) : A245204.U n = 1 - ∑ k ∈ Finset.range n, A245204.coeff n k * A245204.U k
```

- `A245204.twice_coeff` · line 46 · verified · axioms `Quot.sound`, `propext`

```lean
A245204.twice_coeff {n k : ℕ} (hk : k < n) : 2 * A245204.coeff n k = ↑(n.choose k) * 4 ^ (n - k)
```

- `A245204.scale_quarter` · line 52 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A245204.scale_quarter (n : ℕ) : 4 ^ n * OMA.S_oeis_a245204.eulerQuarter n = ↑(A245204.U n)
```

- `A245204.U_odd` · line 77 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A245204.U_odd (n : ℕ) : Odd (A245204.U n)
```

- `A245204.quarter_num` · line 85 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A245204.quarter_num (n : ℕ) : (OMA.S_oeis_a245204.eulerQuarter n).num = A245204.U n
```

- `A245204.alt_telescope` · line 97 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A245204.alt_telescope (f : ℕ → ℤ) (q : ℕ) : ∑ j ∈ Finset.range q, (-1) ^ j * (f j + f (j + 1)) = f 0 - (-1) ^ q * f q
```

- `A245204.shifted_moment` · line 103 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A245204.shifted_moment (n q : ℕ) :
  ∑ k ∈ Finset.range (n + 1), ↑(n.choose k) * 4 ^ (n - k) * A245204.M k q =
    ∑ j ∈ Finset.range q, (-1) ^ j * (4 * ↑j + 1 + 4) ^ n
```

- `A245204.moment_boundary` · line 115 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A245204.moment_boundary (n q : ℕ) :
  2 * A245204.M n q + ∑ k ∈ Finset.range n, 2 * A245204.coeff n k * A245204.M k q = 1 - (-1) ^ q * (4 * ↑q + 1) ^ n
```

- `A245204.U_mod_odd` · line 144 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A245204.U_mod_odd (n q : ℕ) (hq : Odd q) : ↑(A245204.U n) = ↑(A245204.M n q)
```

- `A245204.num_mod_moment` · line 165 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A245204.num_mod_moment (n q : ℕ) (hq : Odd q) :
  ↑(OMA.S_oeis_a245204.eulerQuarter n).num = ∑ j ∈ Finset.range q, (-1) ^ j * (4 * ↑j + 1) ^ n
```

- `A245204.num_period` · line 176 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A245204.num_period {p a b : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) (ha : 0 < a) (hb : 0 < b) (hab : a ≡ b [MOD p - 1]) :
  ↑(OMA.S_oeis_a245204.eulerQuarter a).num = ↑(OMA.S_oeis_a245204.eulerQuarter b).num
```

- `A245204.dvd_at_multiple` · line 189 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A245204.dvd_at_multiple {p m : ℕ} (hp : Nat.Prime p) (hp3 : 3 < p) (hm : 2 < m) (hd : p - 1 ∣ m) :
  ↑p ∣ (OMA.S_oeis_a245204.eulerQuarter (m - 2)).num ↔ ↑p ∣ (OMA.S_oeis_a245204.eulerQuarter (p - 3)).num
```

- `A245204.prime_dvd_factorialGcd` · line 200 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A245204.prime_dvd_factorialGcd {r p : ℕ} (hp : Nat.Prime p) (hp3 : 3 < p) :
  p ∣ A245204.factorialGcd r ↔ p ≤ r ∧ ↑p ∣ (OMA.S_oeis_a245204.eulerQuarter (p - 3)).num
```

- `A245204.infinite_iff_factorialGcd` · line 210 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A245204.infinite_iff_factorialGcd :
  {p | Nat.Prime p ∧ p ≠ 2 ∧ ↑p ∣ (OMA.S_oeis_a245204.eulerQuarter (p - 3)).num}.Infinite ↔
    ∀ (B : ℕ), ∃ r p, B < p ∧ Nat.Prime p ∧ p ∣ A245204.factorialGcd r
```

- `A245204.momentResidue_spec` · line 233 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A245204.momentResidue_spec (n q j : ℕ) : ↑(A245204.momentResidue n q j) = ↑(A245204.M n j)
```

- `A245204.quarter_num_residue` · line 240 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A245204.quarter_num_residue (n q : ℕ) (hq : Odd q) :
  ↑(OMA.S_oeis_a245204.eulerQuarter n).num = ↑(A245204.momentResidue n q q)
```

- `A245204.witness_1019` · line 246 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A245204.witness_1019 : 1019 ∣ (OMA.S_oeis_a245204.eulerQuarter 1016).num
```

- `A245204.L_pow` · line 260 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A245204.L_pow (n : ℕ) : A245204.L (Polynomial.X ^ n) = OMA.S_oeis_a245204.eulerQuarter n
```

- `A245204.L_pow_shift` · line 263 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A245204.L_pow_shift (n : ℕ) : A245204.L ((1 + Polynomial.X) ^ n) + A245204.L (Polynomial.X ^ n) = 2 * (1 / 4) ^ n
```

- `A245204.L_shift` · line 273 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A245204.L_shift (f : Polynomial ℚ) : A245204.L (f.comp (1 + Polynomial.X) + f) = 2 * Polynomial.eval (1 / 4) f
```

- `A245204.bernoulli_difference` · line 289 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A245204.bernoulli_difference (n : ℕ) :
  (↑n + 1) * OMA.S_oeis_a245204.eulerQuarter n =
    2 ^ (n + 1) *
      (Polynomial.eval (5 / 8) (Polynomial.bernoulli (n + 1)) - Polynomial.eval (1 / 8) (Polynomial.bernoulli (n + 1)))
```

- `A245204.BminusEight_even` · line 329 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A245204.BminusEight_even {n : ℕ} (hn : Even n) : A245204.BminusEight n = -((↑n + 1) * ↑(A245204.U n))
```

- `A245204.divided_BminusEight` · line 343 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A245204.divided_BminusEight {n : ℕ} (hn : Even n) :
  -A245204.BminusEight n / (↑n + 1) = ↑(OMA.S_oeis_a245204.eulerQuarter n).num
```

- `A245204.translated_pair` · line 355 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A245204.translated_pair (n : ℕ) (a : ℤ) :
  A245204.translatedMoment n a + A245204.translatedMoment n (a + 4) = 2 * (1 + ↑a) ^ n
```

- `A245204.translated_expansion` · line 367 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A245204.translated_expansion (n : ℕ) (a : ℤ) :
  A245204.translatedMoment n a = ↑(∑ k ∈ Finset.range (n + 1), ↑(n.choose k) * a ^ (n - k) * A245204.U k)
```

- `A245204.centered_endpoints` · line 384 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A245204.centered_endpoints (n q : ℕ) (hq : Odd q) :
  2 * ↑(A245204.centered n q) = A245204.translatedMoment n (-(2 * ↑q)) + A245204.translatedMoment n (2 * ↑q)
```

- `A245204.centered_error_term` · line 413 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A245204.centered_error_term {q d : ℕ} (hd : 0 < d) : 2 * ↑q ^ 2 ∣ (-(2 * ↑q)) ^ d + (2 * ↑q) ^ d
```

- `A245204.centered_congruence` · line 422 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A245204.centered_congruence (n q : ℕ) (hq : Odd q) : ↑q ^ 2 ∣ A245204.centered n q - A245204.U n
```

- `A245204.num_mod_centered` · line 440 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A245204.num_mod_centered (n q : ℕ) (hq : Odd q) : ↑(OMA.S_oeis_a245204.eulerQuarter n).num = ↑(A245204.centered n q)
```

- `A245204.zero_at_full_exponent` · line 450 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A245204.zero_at_full_exponent {p j n : ℕ} (hp : Nat.Prime p) (h2 : p ≠ 2) (hj : j < p) (he : Even j)
  (hz : 4 * ↑j + 1 = 0) (hn : 0 < n) (hper : p - 1 ∣ n) : ↑p ∣ (OMA.S_oeis_a245204.eulerQuarter n).num
```

- `A245204.triple_prime_divides` · line 481 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A245204.triple_prime_divides {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 < p) (h8 : p ≡ 1 [MOD 8]) :
  ↑(3 * p) ∣ (OMA.S_oeis_a245204.eulerQuarter (3 * p - 3)).num
```

- `A245204.infinite_composite_diagonal` · line 498 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A245204.infinite_composite_diagonal :
  {m | Odd m ∧ ¬Nat.Prime m ∧ ↑m ∣ (OMA.S_oeis_a245204.eulerQuarter (m - 3)).num}.Infinite
```

- `A245204.binaryResidue_spec` · line 519 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A245204.binaryResidue_spec (q : ℕ) (x : ℤ) (bs : List Bool) :
  ↑(A245204.binaryResidue q x bs) = ↑x ^ A245204.digitExponent bs
```

- `A245204.centeredResidue_spec` · line 532 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A245204.centeredResidue_spec (q : ℕ) (bs : List Bool) (j : ℕ) :
  ↑(A245204.centeredResidue q bs j) = ∑ r ∈ Finset.range j, (-1) ^ r * (4 * ↑r + 1 - 2 * ↑q) ^ A245204.digitExponent bs
```

- `A245204.num_mod_centeredResidue` · line 544 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A245204.num_mod_centeredResidue {n q : ℕ} (hq : Odd q) (bs : List Bool) (hn : A245204.digitExponent bs = n) :
  ↑(OMA.S_oeis_a245204.eulerQuarter n).num = ↑(A245204.centeredResidue q bs q)
```

- `A245204.residue_1016_mod_1019_sq` · line 558 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A245204.residue_1016_mod_1019_sq : ↑(OMA.S_oeis_a245204.eulerQuarter 1016).num = 524785
```

- `A245204.residue_2034_mod_1019_sq` · line 568 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A245204.residue_2034_mod_1019_sq : ↑(OMA.S_oeis_a245204.eulerQuarter 2034).num = 614457
```

- `A245204.residue_1037340_mod_1019_sq` · line 578 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A245204.residue_1037340_mod_1019_sq : ↑(OMA.S_oeis_a245204.eulerQuarter 1037340).num = 435113
```

- `A245204.residue_195454_mod_1019_sq` · line 588 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A245204.residue_195454_mod_1019_sq : ↑(OMA.S_oeis_a245204.eulerQuarter 195454).num = 0
```

### [`Salvage.lean`](lean/Salvage.lean)

**verified.**

- `A245204.tab_length` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A245204.tab_length (n : ℕ) : (OMA.S_oeis_a245204.eulerTab n).length = n
```

- `A245204.tab_agrees` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A245204.tab_agrees {k n : ℕ} (h : k < n) : (OMA.S_oeis_a245204.eulerTab n).getD k 0 = OMA.S_oeis_a245204.eulerQuarter k
```

- `A245204.quarter_rec` · line 20 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A245204.quarter_rec (n : ℕ) :
  OMA.S_oeis_a245204.eulerQuarter n =
    (1 / 4) ^ n - 1 / 2 * ∑ k ∈ Finset.range n, ↑(n.choose k) * OMA.S_oeis_a245204.eulerQuarter k
```

- `A245204.U_rec` · line 43 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A245204.U_rec (n : ℕ) : A245204.U n = 1 - ∑ k ∈ Finset.range n, A245204.coeff n k * A245204.U k
```

- `A245204.twice_coeff` · line 46 · verified · axioms `Quot.sound`, `propext`

```lean
A245204.twice_coeff {n k : ℕ} (hk : k < n) : 2 * A245204.coeff n k = ↑(n.choose k) * 4 ^ (n - k)
```

- `A245204.scale_quarter` · line 52 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A245204.scale_quarter (n : ℕ) : 4 ^ n * OMA.S_oeis_a245204.eulerQuarter n = ↑(A245204.U n)
```

- `A245204.U_odd` · line 77 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A245204.U_odd (n : ℕ) : Odd (A245204.U n)
```

- `A245204.quarter_num` · line 85 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A245204.quarter_num (n : ℕ) : (OMA.S_oeis_a245204.eulerQuarter n).num = A245204.U n
```

- `A245204.alt_telescope` · line 97 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A245204.alt_telescope (f : ℕ → ℤ) (q : ℕ) : ∑ j ∈ Finset.range q, (-1) ^ j * (f j + f (j + 1)) = f 0 - (-1) ^ q * f q
```

- `A245204.shifted_moment` · line 103 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A245204.shifted_moment (n q : ℕ) :
  ∑ k ∈ Finset.range (n + 1), ↑(n.choose k) * 4 ^ (n - k) * A245204.M k q =
    ∑ j ∈ Finset.range q, (-1) ^ j * (4 * ↑j + 1 + 4) ^ n
```

- `A245204.moment_boundary` · line 115 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A245204.moment_boundary (n q : ℕ) :
  2 * A245204.M n q + ∑ k ∈ Finset.range n, 2 * A245204.coeff n k * A245204.M k q = 1 - (-1) ^ q * (4 * ↑q + 1) ^ n
```

- `A245204.U_mod_odd` · line 144 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A245204.U_mod_odd (n q : ℕ) (hq : Odd q) : ↑(A245204.U n) = ↑(A245204.M n q)
```

- `A245204.num_mod_moment` · line 165 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A245204.num_mod_moment (n q : ℕ) (hq : Odd q) :
  ↑(OMA.S_oeis_a245204.eulerQuarter n).num = ∑ j ∈ Finset.range q, (-1) ^ j * (4 * ↑j + 1) ^ n
```

- `A245204.num_period` · line 176 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A245204.num_period {p a b : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) (ha : 0 < a) (hb : 0 < b) (hab : a ≡ b [MOD p - 1]) :
  ↑(OMA.S_oeis_a245204.eulerQuarter a).num = ↑(OMA.S_oeis_a245204.eulerQuarter b).num
```

- `A245204.dvd_at_multiple` · line 189 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A245204.dvd_at_multiple {p m : ℕ} (hp : Nat.Prime p) (hp3 : 3 < p) (hm : 2 < m) (hd : p - 1 ∣ m) :
  ↑p ∣ (OMA.S_oeis_a245204.eulerQuarter (m - 2)).num ↔ ↑p ∣ (OMA.S_oeis_a245204.eulerQuarter (p - 3)).num
```

- `A245204.prime_dvd_factorialGcd` · line 200 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A245204.prime_dvd_factorialGcd {r p : ℕ} (hp : Nat.Prime p) (hp3 : 3 < p) :
  p ∣ A245204.factorialGcd r ↔ p ≤ r ∧ ↑p ∣ (OMA.S_oeis_a245204.eulerQuarter (p - 3)).num
```

- `A245204.infinite_iff_factorialGcd` · line 210 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A245204.infinite_iff_factorialGcd :
  {p | Nat.Prime p ∧ p ≠ 2 ∧ ↑p ∣ (OMA.S_oeis_a245204.eulerQuarter (p - 3)).num}.Infinite ↔
    ∀ (B : ℕ), ∃ r p, B < p ∧ Nat.Prime p ∧ p ∣ A245204.factorialGcd r
```

- `A245204.momentResidue_spec` · line 233 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A245204.momentResidue_spec (n q j : ℕ) : ↑(A245204.momentResidue n q j) = ↑(A245204.M n j)
```

- `A245204.quarter_num_residue` · line 240 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A245204.quarter_num_residue (n q : ℕ) (hq : Odd q) :
  ↑(OMA.S_oeis_a245204.eulerQuarter n).num = ↑(A245204.momentResidue n q q)
```

- `A245204.witness_1019` · line 246 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A245204.witness_1019 : 1019 ∣ (OMA.S_oeis_a245204.eulerQuarter 1016).num
```

- `A245204.L_pow` · line 260 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A245204.L_pow (n : ℕ) : A245204.L (Polynomial.X ^ n) = OMA.S_oeis_a245204.eulerQuarter n
```

- `A245204.L_pow_shift` · line 263 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A245204.L_pow_shift (n : ℕ) : A245204.L ((1 + Polynomial.X) ^ n) + A245204.L (Polynomial.X ^ n) = 2 * (1 / 4) ^ n
```

- `A245204.L_shift` · line 273 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A245204.L_shift (f : Polynomial ℚ) : A245204.L (f.comp (1 + Polynomial.X) + f) = 2 * Polynomial.eval (1 / 4) f
```

- `A245204.bernoulli_difference` · line 289 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A245204.bernoulli_difference (n : ℕ) :
  (↑n + 1) * OMA.S_oeis_a245204.eulerQuarter n =
    2 ^ (n + 1) *
      (Polynomial.eval (5 / 8) (Polynomial.bernoulli (n + 1)) - Polynomial.eval (1 / 8) (Polynomial.bernoulli (n + 1)))
```

- `A245204.BminusEight_even` · line 329 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A245204.BminusEight_even {n : ℕ} (hn : Even n) : A245204.BminusEight n = -((↑n + 1) * ↑(A245204.U n))
```

- `A245204.divided_BminusEight` · line 343 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A245204.divided_BminusEight {n : ℕ} (hn : Even n) :
  -A245204.BminusEight n / (↑n + 1) = ↑(OMA.S_oeis_a245204.eulerQuarter n).num
```

- `A245204.translated_pair` · line 355 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A245204.translated_pair (n : ℕ) (a : ℤ) :
  A245204.translatedMoment n a + A245204.translatedMoment n (a + 4) = 2 * (1 + ↑a) ^ n
```

- `A245204.translated_expansion` · line 367 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A245204.translated_expansion (n : ℕ) (a : ℤ) :
  A245204.translatedMoment n a = ↑(∑ k ∈ Finset.range (n + 1), ↑(n.choose k) * a ^ (n - k) * A245204.U k)
```

- `A245204.centered_endpoints` · line 384 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A245204.centered_endpoints (n q : ℕ) (hq : Odd q) :
  2 * ↑(A245204.centered n q) = A245204.translatedMoment n (-(2 * ↑q)) + A245204.translatedMoment n (2 * ↑q)
```

- `A245204.centered_error_term` · line 413 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A245204.centered_error_term {q d : ℕ} (hd : 0 < d) : 2 * ↑q ^ 2 ∣ (-(2 * ↑q)) ^ d + (2 * ↑q) ^ d
```

- `A245204.centered_congruence` · line 422 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A245204.centered_congruence (n q : ℕ) (hq : Odd q) : ↑q ^ 2 ∣ A245204.centered n q - A245204.U n
```

- `A245204.num_mod_centered` · line 440 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A245204.num_mod_centered (n q : ℕ) (hq : Odd q) : ↑(OMA.S_oeis_a245204.eulerQuarter n).num = ↑(A245204.centered n q)
```

- `A245204.zero_at_full_exponent` · line 450 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A245204.zero_at_full_exponent {p j n : ℕ} (hp : Nat.Prime p) (h2 : p ≠ 2) (hj : j < p) (he : Even j)
  (hz : 4 * ↑j + 1 = 0) (hn : 0 < n) (hper : p - 1 ∣ n) : ↑p ∣ (OMA.S_oeis_a245204.eulerQuarter n).num
```

- `A245204.triple_prime_divides` · line 481 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A245204.triple_prime_divides {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 < p) (h8 : p ≡ 1 [MOD 8]) :
  ↑(3 * p) ∣ (OMA.S_oeis_a245204.eulerQuarter (3 * p - 3)).num
```

- `A245204.infinite_composite_diagonal` · line 498 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A245204.infinite_composite_diagonal :
  {m | Odd m ∧ ¬Nat.Prime m ∧ ↑m ∣ (OMA.S_oeis_a245204.eulerQuarter (m - 3)).num}.Infinite
```

- `A245204.binaryResidue_spec` · line 519 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A245204.binaryResidue_spec (q : ℕ) (x : ℤ) (bs : List Bool) :
  ↑(A245204.binaryResidue q x bs) = ↑x ^ A245204.digitExponent bs
```

- `A245204.centeredResidue_spec` · line 532 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A245204.centeredResidue_spec (q : ℕ) (bs : List Bool) (j : ℕ) :
  ↑(A245204.centeredResidue q bs j) = ∑ r ∈ Finset.range j, (-1) ^ r * (4 * ↑r + 1 - 2 * ↑q) ^ A245204.digitExponent bs
```

- `A245204.num_mod_centeredResidue` · line 544 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A245204.num_mod_centeredResidue {n q : ℕ} (hq : Odd q) (bs : List Bool) (hn : A245204.digitExponent bs = n) :
  ↑(OMA.S_oeis_a245204.eulerQuarter n).num = ↑(A245204.centeredResidue q bs q)
```

- `A245204.residue_1016_mod_1019_sq` · line 558 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A245204.residue_1016_mod_1019_sq : ↑(OMA.S_oeis_a245204.eulerQuarter 1016).num = 524785
```

- `A245204.residue_2034_mod_1019_sq` · line 568 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A245204.residue_2034_mod_1019_sq : ↑(OMA.S_oeis_a245204.eulerQuarter 2034).num = 614457
```

- `A245204.residue_1037340_mod_1019_sq` · line 578 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A245204.residue_1037340_mod_1019_sq : ↑(OMA.S_oeis_a245204.eulerQuarter 1037340).num = 435113
```

- `A245204.residue_195454_mod_1019_sq` · line 588 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A245204.residue_195454_mod_1019_sq : ↑(OMA.S_oeis_a245204.eulerQuarter 195454).num = 0
```

## Beaten and unfiled work

- [`oeis-a245204.lean`](unfiled/oeis-a245204.lean) · unfiled · Proof attempt for A245204: The unique integer r with |r| < prime(n)/2 such that E{prime(n)-3}(1/4) == r (mod prime(n)), where Em(x) denotes the Euler polynom · `type_of% @OMA.S_oeis_a245204.main` · **rejected · contains sorry/admit, axioms outside the allowed set** · axioms Classical.choice, Quot.sound, propext, sorryAx · Unknown (no submission recorded)
