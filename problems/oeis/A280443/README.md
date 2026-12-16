# oeis-a280443

A280443: a(n) = A280442(n)/A223067(n) = A067624(n)*A046161(n)/A223068(n).

[Left to Solve](https://lefttosolve.com/p/oeis-a280443) · [OEIS A280443](https://oeis.org/A280443)

Status · **abandoned**

## Attempts

### Attempt 1

- Date in UTC · 2026-12-09T04:48:46Z
- Time spent · 27 min
- Outcome · released (gap)

**Approach.** Rewrite the quotient of rational numerators as gcd(|num(c(n))|,(2n)!). Prove the numerators odd and nonzero. Apply the proved modulo-prime polynomial characterization, then seek a covering of all sufficiently large indices; also test candidate infinite families of indices with gcd 1.

**Where it broke.** The assertion that every sufficiently large n admits an odd prime p <= 2n for which the coefficient of X^n in Q_p(X)/(1-(-1)^((p-1)/2) X^((p-1)/2)) vanishes is unproved. Here Q_p is the product of (1+(2j+1)^2 X)^2 over odd j < (p-1)/2. A fixed finite set of primes cannot prove this: every sufficiently large index of the form 1+k*product_{p in P}((p-1)/2) avoids every odd prime in P, and 2 never divides the numerator. The computations do not establish an infinite family of indices avoiding all primes up to 2n.

**Salvage.** `A280443.ratio_eq_gcd: exact gcd formula for the numerator quotient of a nonzero rational.`, `A280443.ratio_factorial_ne_one_iff: prime-divisor characterization for a factorial denominator.`, `A280443.scaledInteger_odd and A280443.scaledInteger_eq: 2^n*n!*c(n) is an odd integer.`, `A280443.numerator_odd and A280443.numerator_ne_zero: all reduced numerators are odd and nonzero.`, `A280443.geomCoeff_period and A280443.geomCoeff_add_mul: periodicity up to a nonzero scalar of the finite-field coefficient criterion.`, `A280443.prime_dvd_numerator_periodic: divisibility by an odd prime repeats with period (p-1)/2 from every positive index.`, `A280443.prime_avoids_one_progression: p does not divide num(c(1+k*(p-1)/2)) for any odd prime p.`, `A280443.avoids_finite_primes: arbitrarily large indices avoid any prescribed finite set of primes.`, `A280443.ratio_ne_one_iff_odd_prime and A280443.ratio_eq_gcd_coeff: exact arithmetic characterization of the target sequence.`, `A280443.tail_iff_polynomial_cover: equivalence of the requested tail assertion with the missing prime-and-polynomial covering assertion, under the original recurrence hypotheses.`, `A280443.progression_ne_one and A280443.arbitrarily_large_nonones: a(7+5k) != 1 for all k, hence infinitely many non-one terms.`, `A280443.first_drop: kernel-checked a(7)=11 and a(8)=1.`, `A280443.mod_characterization: the existing proved H1 characterization, copied with source links to make salvage.lean standalone.`

**Closeness (self-estimate).** The algebraic reduction, parity, fixed-prime periodicity, and an infinite progression of non-one terms are proved. No threshold N or proof of eventual covering has been obtained; no refutation of the tail assertion has been obtained.

**Recorded Lean result.** The target check returns REJECTED: lint: forbidden: 'sorry'. The original target remains unproved. The standalone partial lemmas compile; the unresolved step is the mathematical polynomial-cover assertion, not a Lean elaboration error.

**Dead-end summary.**

DEAD END: fixed-prime covering is impossible; the covering by primes growing with the index remains unproved.

The numerator quotient is exactly gcd(|num(c(n))|,(2n)!). The recurrence proves that 2^n n! c(n) is an odd integer, so every reduced numerator is odd and nonzero.

The proved finite-field characterization has period (p-1)/2 from positive indices. Since c(1)=1/2, no odd prime p divides num(c(1+k*(p-1)/2)). Consequently every finite set of primes misses arbitrarily large indices. The formal lemma A280443.avoids_finite_primes rules out the finite-cover strategy proposed in the earlier notes.

There is nevertheless a proved infinite progression of non-one terms: c(2)=11/8 and periodicity give a(7+5k) != 1. The values a(7)=11 and a(8)=1 are also checked in Lean. This proves infinitely many non-one terms, not eventual absence of one terms.

The precise missing step is the right-hand side of A280443.tail_iff_polynomial_cover: for each sufficiently large n, choose an odd prime p<=2n whose finite-field polynomial quotient has zero coefficient at n. Fixed-prime periodicity alone does not supply this prime. No infinite family avoiding all primes up to 2n was proved either.

Exact rational computation through n=1000 gives 432 one terms and agrees with the modular sieve. The sieve through n=9998 gives 3190 one terms, including n=9998. These finite data do not refute an existential threshold. The earlier single-zero-residue observation is false: 241 has residues 13 and 119 modulo 120, and 1117 has three residues 101, 138 and 193 modulo 558.

The standalone salvage.lean contains the gcd formula, parity proof, periodicity, finite-prime avoidance, exact equivalence to the missing covering assertion, the progression a(7+5k)!=1, and the checked initial drop. The proved modulo-prime characterization is copied with its source links. No reduction to a specific well-known open problem is asserted.

**Logged details.**

- 2026-12-09T04:48:46Z · released · 27m

**Lean files.** [`Checks.lean`](lean/unverified/Checks.lean), [`Checks2.lean`](lean/unverified/Checks2.lean), [`Combined.lean`](lean/Combined.lean), [`Formal.lean`](lean/Formal.lean), [`Helpers.lean`](lean/Helpers.lean), [`Obstruction.lean`](lean/unverified/Obstruction.lean), [`Parity.lean`](lean/unverified/Parity.lean), [`ParityTest.lean`](lean/ParityTest.lean), [`Polynomials.lean`](lean/Polynomials.lean), [`Scratch.lean`](lean/Scratch.lean), [`SmallCases.lean`](lean/unverified/SmallCases.lean), [`SmallTest.lean`](lean/SmallTest.lean), [`Salvage.lean`](lean/Salvage.lean)

## Lemma index

### [`Checks.lean`](lean/unverified/Checks.lean)

**unverified — fails.**

First error

> Unknown constant `Odd.of_dvd`

No named theorems or lemmas found.

### [`Checks2.lean`](lean/unverified/Checks2.lean)

**unverified — fails.**

First error

> Unknown constant `Int.natCast_dvd_iff`

No named theorems or lemmas found.

### [`Combined.lean`](lean/Combined.lean)

**verified.**

- `OEIS_A280443_H1.ez_zero` · line 33 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.ez_zero : OEIS_A280443_H1.ez 0 = 1
```

- `OEIS_A280443_H1.ez_succ` · line 38 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.ez_succ (n : ℕ) :
  OEIS_A280443_H1.ez (n + 1) = -∑ k ∈ Finset.range (n + 1), ↑((2 * (n + 1)).choose (2 * k)) * OEIS_A280443_H1.ez k
```

- `OEIS_A280443_H1.E_eq_ez` · line 43 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.E_eq_ez (E : ℕ → ℚ) (hE0 : E 0 = 1)
  (hE : ∀ (n : ℕ), 1 ≤ n → ∑ k ∈ Finset.range (n + 1), ↑((2 * n).choose (2 * k)) * E k = 0) (k : ℕ) :
  E k = ↑(OEIS_A280443_H1.ez k)
```

- `OEIS_A280443_H1.even_add_sub_pow` · line 65 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.even_add_sub_pow (a : ℤ) (m : ℕ) :
  (a + 1) ^ (2 * m) + (a - 1) ^ (2 * m) = 2 * ∑ k ∈ Finset.range (m + 1), ↑((2 * m).choose (2 * k)) * a ^ (2 * k)
```

- `OEIS_A280443_H1.alt_sum_odd` · line 102 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.alt_sum_odd (k : ℕ) : ∑ j ∈ Finset.range (2 * k + 1), (-1) ^ j = 1
```

- `OEIS_A280443_H1.F_zero_of_odd` · line 113 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.F_zero_of_odd {M : ℕ} (hM : Odd M) : OEIS_A280443_H1.F M 0 = 1
```

- `OEIS_A280443_H1.F_rec` · line 118 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.F_rec {M m : ℕ} (hM : Odd M) (hm : 1 ≤ m) :
  ∑ k ∈ Finset.range (m + 1), ↑((2 * m).choose (2 * k)) * OEIS_A280443_H1.F M k = 2 ^ (2 * m - 1) * ↑M ^ (2 * m)
```

- `OEIS_A280443_H1.ez_sub_F_dvd` · line 171 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.ez_sub_F_dvd (p r : ℕ) (hodd : Odd p) (m : ℕ) :
  ↑p ^ (2 * r) ∣ OEIS_A280443_H1.ez m - OEIS_A280443_H1.F (p ^ r) m
```

- `OEIS_A280443_H1.pow_prime_pow_sub_dvd` · line 207 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.pow_prime_pow_sub_dvd (p r : ℕ) (x y : ℤ) : ↑p ∣ x - y → ↑p ^ (r + 1) ∣ x ^ p ^ r - y ^ p ^ r
```

- `OEIS_A280443_H1.le_two_mul_pow` · line 242 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.le_two_mul_pow (p r : ℕ) (hp3 : 3 ≤ p) : r + 1 ≤ 2 * p ^ r
```

- `OEIS_A280443_H1.ez_sub_b_dvd` · line 250 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.ez_sub_b_dvd (p k : ℕ) (hp : Nat.Prime p) (hodd : Odd p) (hk : 1 ≤ k) :
  ↑p ^ (k.factorization p + 1) ∣ OEIS_A280443_H1.ez k - OEIS_A280443_H1.b p k
```

- `OEIS_A280443_H1.factorial_eq_prod_Icc` · line 409 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.factorial_eq_prod_Icc (m : ℕ) : m.factorial = ∏ i ∈ Finset.Icc 1 m, i
```

- `OEIS_A280443_H1.fact_factorization_le` · line 415 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.fact_factorization_le (p : ℕ) (hp : Nat.Prime p) (hp3 : 3 ≤ p) (m : ℕ) :
  m.factorial.factorization p ≤ m / 2
```

- `OEIS_A280443_H1.isPInt_iff` · line 488 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.isPInt_iff (p : ℕ) (hp : Nat.Prime p) (x : ℚ) :
  OEIS_A280443_H1.IsPInt p x ↔ ∃ a b, 0 < b ∧ ¬p ∣ b ∧ x = ↑a / ↑b
```

- `OEIS_A280443_H1.isPInt_int'` · line 517 · verified · axioms `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.isPInt_int' (p : ℕ) (hp : Nat.Prime p) (a : ℤ) : OEIS_A280443_H1.IsPInt p ↑a
```

- `OEIS_A280443_H1.isPInt_add` · line 522 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.isPInt_add (p : ℕ) (hp : Nat.Prime p) {x y : ℚ} (hx : OEIS_A280443_H1.IsPInt p x)
  (hy : OEIS_A280443_H1.IsPInt p y) : OEIS_A280443_H1.IsPInt p (x + y)
```

- `OEIS_A280443_H1.isPInt_neg` · line 532 · verified · axioms none

```lean
OEIS_A280443_H1.isPInt_neg (p : ℕ) {x : ℚ} (hx : OEIS_A280443_H1.IsPInt p x) : OEIS_A280443_H1.IsPInt p (-x)
```

- `OEIS_A280443_H1.isPInt_sub` · line 536 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.isPInt_sub (p : ℕ) (hp : Nat.Prime p) {x y : ℚ} (hx : OEIS_A280443_H1.IsPInt p x)
  (hy : OEIS_A280443_H1.IsPInt p y) : OEIS_A280443_H1.IsPInt p (x - y)
```

- `OEIS_A280443_H1.isPInt_mul` · line 542 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.isPInt_mul (p : ℕ) (hp : Nat.Prime p) {x y : ℚ} (hx : OEIS_A280443_H1.IsPInt p x)
  (hy : OEIS_A280443_H1.IsPInt p y) : OEIS_A280443_H1.IsPInt p (x * y)
```

- `OEIS_A280443_H1.isPMulPInt_isPInt` · line 556 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.isPMulPInt_isPInt (p : ℕ) (hp : Nat.Prime p) {x : ℚ} (hx : OEIS_A280443_H1.IsPMulPInt p x) :
  OEIS_A280443_H1.IsPInt p x
```

- `OEIS_A280443_H1.isPMulPInt_zero` · line 562 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.isPMulPInt_zero (p : ℕ) (hp : Nat.Prime p) : OEIS_A280443_H1.IsPMulPInt p 0
```

- `OEIS_A280443_H1.isPMulPInt_add` · line 566 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.isPMulPInt_add (p : ℕ) (hp : Nat.Prime p) {x y : ℚ} (hx : OEIS_A280443_H1.IsPMulPInt p x)
  (hy : OEIS_A280443_H1.IsPMulPInt p y) : OEIS_A280443_H1.IsPMulPInt p (x + y)
```

- `OEIS_A280443_H1.isPMulPInt_mul_left` · line 573 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.isPMulPInt_mul_left (p : ℕ) (hp : Nat.Prime p) {a x : ℚ} (ha : OEIS_A280443_H1.IsPInt p a)
  (hx : OEIS_A280443_H1.IsPMulPInt p x) : OEIS_A280443_H1.IsPMulPInt p (a * x)
```

- `OEIS_A280443_H1.isPMulPInt_mul_right` · line 579 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.isPMulPInt_mul_right (p : ℕ) (hp : Nat.Prime p) {x a : ℚ} (hx : OEIS_A280443_H1.IsPMulPInt p x)
  (ha : OEIS_A280443_H1.IsPInt p a) : OEIS_A280443_H1.IsPMulPInt p (x * a)
```

- `OEIS_A280443_H1.isPMulPInt_pow_div_fact` · line 585 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.isPMulPInt_pow_div_fact (p m : ℕ) (hp : Nat.Prime p) (hp3 : 3 ≤ p) (hm : 1 ≤ m) :
  OEIS_A280443_H1.IsPMulPInt p (↑p ^ m / ↑m.factorial)
```

- `OEIS_A280443_H1.modX_refl.{u_1}` · line 610 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.modX_refl.{u_1} {R : Type u_1} [Semiring R] (N : ℕ) (f : Polynomial R) : OEIS_A280443_H1.ModX N f f
```

- `OEIS_A280443_H1.modX_symm.{u_1}` · line 614 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.modX_symm.{u_1} {R : Type u_1} [Semiring R] {N : ℕ} {f g : Polynomial R}
  (h : OEIS_A280443_H1.ModX N f g) : OEIS_A280443_H1.ModX N g f
```

- `OEIS_A280443_H1.modX_trans.{u_1}` · line 619 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.modX_trans.{u_1} {R : Type u_1} [Semiring R] {N : ℕ} {f g h : Polynomial R}
  (h1 : OEIS_A280443_H1.ModX N f g) (h2 : OEIS_A280443_H1.ModX N g h) : OEIS_A280443_H1.ModX N f h
```

- `OEIS_A280443_H1.modX_add.{u_1}` · line 624 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.modX_add.{u_1} {R : Type u_1} [Semiring R] {N : ℕ} {f1 f2 g1 g2 : Polynomial R}
  (h1 : OEIS_A280443_H1.ModX N f1 g1) (h2 : OEIS_A280443_H1.ModX N f2 g2) : OEIS_A280443_H1.ModX N (f1 + f2) (g1 + g2)
```

- `OEIS_A280443_H1.coeff_mul_range.{u_1}` · line 630 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.coeff_mul_range.{u_1} {R : Type u_1} [Semiring R] (f g : Polynomial R) (d : ℕ) :
  (f * g).coeff d = ∑ x ∈ Finset.range (d + 1), f.coeff x * g.coeff (d - x)
```

- `OEIS_A280443_H1.modX_mul.{u_1}` · line 635 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.modX_mul.{u_1} {R : Type u_1} [Semiring R] {N : ℕ} {f1 f2 g1 g2 : Polynomial R}
  (h1 : OEIS_A280443_H1.ModX N f1 g1) (h2 : OEIS_A280443_H1.ModX N f2 g2) : OEIS_A280443_H1.ModX N (f1 * f2) (g1 * g2)
```

- `OEIS_A280443_H1.modX_sum.{u_1,` · line 644 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.modX_sum.{u_1, u_2} {R : Type u_1} {ι : Type u_2} [Semiring R] (N : ℕ) (s : Finset ι)
  (f g : ι → Polynomial R) (h : ∀ i ∈ s, OEIS_A280443_H1.ModX N (f i) (g i)) :
  OEIS_A280443_H1.ModX N (∑ i ∈ s, f i) (∑ i ∈ s, g i)
```

- `OEIS_A280443_H1.X_mul_deriv_prod.{u_1,` · line 652 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.X_mul_deriv_prod.{u_1, u_2} {R : Type u_1} {ι : Type u_2} [CommRing R] [DecidableEq ι] (s : Finset ι)
  (f : ι → Polynomial R) :
  Polynomial.X * Polynomial.derivative (∏ i ∈ s, f i) =
    ∑ i ∈ s, Polynomial.X * Polynomial.derivative (f i) * ∏ j ∈ s.erase i, f j
```

- `OEIS_A280443_H1.deriv_prod_modX.{u_1,` · line 670 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.deriv_prod_modX.{u_1, u_2} {R : Type u_1} {ι : Type u_2} [CommRing R] [DecidableEq ι] (N : ℕ)
  (s : Finset ι) (f a : ι → Polynomial R)
  (ha : ∀ i ∈ s, OEIS_A280443_H1.ModX N (Polynomial.X * Polynomial.derivative (f i)) (a i * f i)) :
  OEIS_A280443_H1.ModX N (Polynomial.X * Polynomial.derivative (∏ i ∈ s, f i)) ((∑ i ∈ s, a i) * ∏ i ∈ s, f i)
```

- `OEIS_A280443_H1.G_coeff_zero` · line 695 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.G_coeff_zero (N j : ℕ) : (OEIS_A280443_H1.G N j).coeff 0 = 1
```

- `OEIS_A280443_H1.U_coeff_zero` · line 705 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.U_coeff_zero (p N : ℕ) : (OEIS_A280443_H1.U p N).coeff 0 = 1
```

- `OEIS_A280443_H1.G_deriv_modX` · line 714 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.G_deriv_modX (N j : ℕ) :
  OEIS_A280443_H1.ModX N (Polynomial.X * Polynomial.derivative (OEIS_A280443_H1.G N j))
    ((∑ k ∈ Finset.Icc 1 N, Polynomial.C ((-1) ^ (j + k) * ((2 * ↑j + 1) ^ 2) ^ k) * Polynomial.X ^ k) *
      OEIS_A280443_H1.G N j)
```

- `OEIS_A280443_H1.U_deriv_modX` · line 839 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.U_deriv_modX (p N : ℕ) :
  OEIS_A280443_H1.ModX N (Polynomial.X * Polynomial.derivative (OEIS_A280443_H1.U p N))
    ((∑ k ∈ Finset.Icc 1 N, Polynomial.C ((-1) ^ k * OEIS_A280443_H1.bh p k) * Polynomial.X ^ k) *
      OEIS_A280443_H1.U p N)
```

- `OEIS_A280443_H1.isPMulPInt_wQ` · line 869 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.isPMulPInt_wQ (p k : ℕ) (hp : Nat.Prime p) (hodd : Odd p) (hk : 1 ≤ k) :
  OEIS_A280443_H1.IsPMulPInt p (OEIS_A280443_H1.wQ p k)
```

- `OEIS_A280443_H1.ePoly_coeff_zero` · line 903 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.ePoly_coeff_zero (p N k : ℕ) (hk : 1 ≤ k) : (OEIS_A280443_H1.EPoly p N k).coeff 0 = 1
```

- `OEIS_A280443_H1.ePoly_isPInt` · line 913 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.ePoly_isPInt (p N k d : ℕ) (hp : Nat.Prime p) (hodd : Odd p) (hk : 1 ≤ k) :
  OEIS_A280443_H1.IsPInt p ((OEIS_A280443_H1.EPoly p N k).coeff d) ∧
    (1 ≤ d → OEIS_A280443_H1.IsPMulPInt p ((OEIS_A280443_H1.EPoly p N k).coeff d))
```

- `OEIS_A280443_H1.ePoly_deriv_modX` · line 977 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.ePoly_deriv_modX (p N k : ℕ) (hk : 1 ≤ k) :
  OEIS_A280443_H1.ModX N (Polynomial.X * Polynomial.derivative (OEIS_A280443_H1.EPoly p N k))
    (Polynomial.C (OEIS_A280443_H1.wQ p k * ↑k) * Polynomial.X ^ k * OEIS_A280443_H1.EPoly p N k)
```

- `OEIS_A280443_H1.isPInt_sum.{u_1}` · line 1051 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.isPInt_sum.{u_1} {ι : Type u_1} (p : ℕ) (hp : Nat.Prime p) (s : Finset ι) (f : ι → ℚ)
  (hf : ∀ i ∈ s, OEIS_A280443_H1.IsPInt p (f i)) : OEIS_A280443_H1.IsPInt p (∑ i ∈ s, f i)
```

- `OEIS_A280443_H1.isPMulPInt_sum.{u_1}` · line 1062 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.isPMulPInt_sum.{u_1} {ι : Type u_1} (p : ℕ) (hp : Nat.Prime p) (s : Finset ι) (f : ι → ℚ)
  (hf : ∀ i ∈ s, OEIS_A280443_H1.IsPMulPInt p (f i)) : OEIS_A280443_H1.IsPMulPInt p (∑ i ∈ s, f i)
```

- `OEIS_A280443_H1.prod_ePoly_props` · line 1073 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.prod_ePoly_props (p N : ℕ) (hp : Nat.Prime p) (hodd : Odd p) (s : Finset ℕ) :
  (∀ k ∈ s, 1 ≤ k) →
    (∏ k ∈ s, OEIS_A280443_H1.EPoly p N k).coeff 0 = 1 ∧
      ∀ (d : ℕ),
        OEIS_A280443_H1.IsPInt p ((∏ k ∈ s, OEIS_A280443_H1.EPoly p N k).coeff d) ∧
          (1 ≤ d → OEIS_A280443_H1.IsPMulPInt p ((∏ k ∈ s, OEIS_A280443_H1.EPoly p N k).coeff d))
```

- `OEIS_A280443_H1.hPoly_coeff_zero` · line 1113 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.hPoly_coeff_zero (p N : ℕ) (hp : Nat.Prime p) (hodd : Odd p) : (OEIS_A280443_H1.HPoly p N).coeff 0 = 1
```

- `OEIS_A280443_H1.hPoly_props` · line 1118 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.hPoly_props (p N d : ℕ) (hp : Nat.Prime p) (hodd : Odd p) :
  OEIS_A280443_H1.IsPInt p ((OEIS_A280443_H1.HPoly p N).coeff d) ∧
    (1 ≤ d → OEIS_A280443_H1.IsPMulPInt p ((OEIS_A280443_H1.HPoly p N).coeff d))
```

- `OEIS_A280443_H1.hPoly_deriv_modX` · line 1123 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.hPoly_deriv_modX (p N : ℕ) :
  OEIS_A280443_H1.ModX N (Polynomial.X * Polynomial.derivative (OEIS_A280443_H1.HPoly p N))
    ((∑ k ∈ Finset.Icc 1 N, Polynomial.C (OEIS_A280443_H1.wQ p k * ↑k) * Polynomial.X ^ k) * OEIS_A280443_H1.HPoly p N)
```

- `OEIS_A280443_H1.U_map_deriv_modX` · line 1132 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.U_map_deriv_modX (p N : ℕ) :
  OEIS_A280443_H1.ModX N
    (Polynomial.X * Polynomial.derivative (Polynomial.map (Int.castRingHom ℚ) (OEIS_A280443_H1.U p N)))
    ((∑ k ∈ Finset.Icc 1 N, Polynomial.C ((-1) ^ k * ↑(OEIS_A280443_H1.bh p k)) * Polynomial.X ^ k) *
      Polynomial.map (Int.castRingHom ℚ) (OEIS_A280443_H1.U p N))
```

- `OEIS_A280443_H1.UH_deriv_modX` · line 1151 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.UH_deriv_modX (p N : ℕ) :
  OEIS_A280443_H1.ModX N
    (Polynomial.X *
      Polynomial.derivative (Polynomial.map (Int.castRingHom ℚ) (OEIS_A280443_H1.U p N) * OEIS_A280443_H1.HPoly p N))
    ((∑ k ∈ Finset.Icc 1 N, Polynomial.C ((-1) ^ k * ↑(OEIS_A280443_H1.ez k) / 2) * Polynomial.X ^ k) *
      (Polynomial.map (Int.castRingHom ℚ) (OEIS_A280443_H1.U p N) * OEIS_A280443_H1.HPoly p N))
```

- `OEIS_A280443_H1.UH_coeff_eq_c` · line 1191 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.UH_coeff_eq_c (E c : ℕ → ℚ) (hE0 : E 0 = 1)
  (hE : ∀ (n : ℕ), 1 ≤ n → ∑ k ∈ Finset.range (n + 1), ↑((2 * n).choose (2 * k)) * E k = 0) (hc0 : c 0 = 1)
  (hc : ∀ (n : ℕ), 1 ≤ n → ↑n * c n = ∑ k ∈ Finset.Icc 1 n, ↑k * ((-1) ^ k * E k / (2 * ↑k)) * c (n - k)) (p N : ℕ)
  (hp : Nat.Prime p) (hodd : Odd p) (j : ℕ) :
  j ≤ N → (Polynomial.map (Int.castRingHom ℚ) (OEIS_A280443_H1.U p N) * OEIS_A280443_H1.HPoly p N).coeff j = c j
```

- `OEIS_A280443_H1.c_sub_U_isPMulPInt` · line 1255 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.c_sub_U_isPMulPInt (E c : ℕ → ℚ) (hE0 : E 0 = 1)
  (hE : ∀ (n : ℕ), 1 ≤ n → ∑ k ∈ Finset.range (n + 1), ↑((2 * n).choose (2 * k)) * E k = 0) (hc0 : c 0 = 1)
  (hc : ∀ (n : ℕ), 1 ≤ n → ↑n * c n = ∑ k ∈ Finset.Icc 1 n, ↑k * ((-1) ^ k * E k / (2 * ↑k)) * c (n - k)) (p n : ℕ)
  (hp : Nat.Prime p) (hodd : Odd p) : OEIS_A280443_H1.IsPMulPInt p (c n - ↑((OEIS_A280443_H1.U p n).coeff n))
```

- `OEIS_A280443_H1.dvd_num_iff_dvd_int` · line 1275 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.dvd_num_iff_dvd_int (p : ℕ) (hp : Nat.Prime p) (x : ℚ) (u : ℤ)
  (h : OEIS_A280443_H1.IsPMulPInt p (x - ↑u)) : ↑p ∣ x.num ↔ ↑p ∣ u
```

- `OEIS_A280443_H1.prod_X_sub_C_dvd_of_roots.{u_1}` · line 1319 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.prod_X_sub_C_dvd_of_roots.{u_1} {F : Type u_1} [Field F] (s : Finset F) (f : Polynomial F) :
  (∀ r ∈ s, f.IsRoot r) → ∏ r ∈ s, (Polynomial.X - Polynomial.C r) ∣ f
```

- `OEIS_A280443_H1.revPoly_coeff.{u_1}` · line 1346 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.revPoly_coeff.{u_1} {R : Type u_1} [Semiring R] (m : ℕ) (f : Polynomial R) (d : ℕ) :
  (OEIS_A280443_H1.revPoly m f).coeff d = if d ≤ m then f.coeff (m - d) else 0
```

- `OEIS_A280443_H1.revPoly_mul.{u_1}` · line 1361 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.revPoly_mul.{u_1} {R : Type u_1} [CommRing R] (a b : ℕ) (f g : Polynomial R)
  (hf : ∀ (i : ℕ), a < i → f.coeff i = 0) (hg : ∀ (j : ℕ), b < j → g.coeff j = 0) :
  OEIS_A280443_H1.revPoly (a + b) (f * g) = OEIS_A280443_H1.revPoly a f * OEIS_A280443_H1.revPoly b g
```

- `OEIS_A280443_H1.prod_one_add_X_eq` · line 1428 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.prod_one_add_X_eq (p : ℕ) (hp : Nat.Prime p) (hodd : Odd p) :
  have t := (p - 1) / 2;
  ∏ j ∈ Finset.range t, (1 + Polynomial.C (↑(2 * j + 1) ^ 2) * Polynomial.X) =
    1 - Polynomial.C ((-1) ^ t) * Polynomial.X ^ t
```

- `OEIS_A280443_H1.U_mod_p_coeff` · line 1562 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.U_mod_p_coeff (p n : ℕ) (hp : Nat.Prime p) (hodd : Odd p) :
  have t := (p - 1) / 2;
  have Q := ∏ j ∈ Finset.range t with j % 2 = 1, (1 + Polynomial.C (↑(2 * j + 1) ^ 2) * Polynomial.X) ^ 2;
  ↑((OEIS_A280443_H1.U p n).coeff n) = ∑ i ∈ Finset.range (n / t + 1), ((-1) ^ t) ^ i * Q.coeff (n - i * t)
```

- `A280443.mod_characterization` · line 1778 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A280443.mod_characterization : OMA.R_oeis_a280443_R1.H1
```

- `A280443.ratio_eq_gcd` · line 1791 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A280443.ratio_eq_gcd (x : ℚ) (m : ℕ) (hm : 0 < m) (hx : x.num ≠ 0) : A280443.ratio x m = ↑(x.num.natAbs.gcd m)
```

- `A280443.ratio_ne_one_of_num_zero` · line 1814 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A280443.ratio_ne_one_of_num_zero (x : ℚ) (m : ℕ) (hx : x.num = 0) : A280443.ratio x m ≠ 1
```

- `A280443.ratio_eq_one_iff` · line 1817 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A280443.ratio_eq_one_iff (x : ℚ) (m : ℕ) (hm : 0 < m) : A280443.ratio x m = 1 ↔ x.num ≠ 0 ∧ x.num.natAbs.Coprime m
```

- `A280443.ratio_factorial_ne_one_iff` · line 1824 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A280443.ratio_factorial_ne_one_iff (x : ℚ) (m : ℕ) (hx : x.num ≠ 0) :
  A280443.ratio x m.factorial ≠ 1 ↔ ∃ p, Nat.Prime p ∧ p ≤ m ∧ ↑p ∣ x.num
```

- `A280443.geomCoeff_step` · line 1843 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A280443.geomCoeff_step.{u_1} {R : Type u_1} [CommRing R] (t : ℕ) (ht : 0 < t) (α : R) (Q : Polynomial R) (n : ℕ) :
  A280443.geomCoeff t α Q (n + t) = Q.coeff (n + t) + α * A280443.geomCoeff t α Q n
```

- `A280443.geomCoeff_period` · line 1858 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A280443.geomCoeff_period.{u_1} {R : Type u_1} [CommRing R] (t : ℕ) (ht : 0 < t) (α : R) (Q : Polynomial R)
  (hQ : Q.natDegree ≤ t) (n : ℕ) (hn : 1 ≤ n) : A280443.geomCoeff t α Q (n + t) = α * A280443.geomCoeff t α Q n
```

- `A280443.geomCoeff_one_add_mul` · line 1863 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A280443.geomCoeff_one_add_mul.{u_1} {R : Type u_1} [CommRing R] (t : ℕ) (ht : 0 < t) (α : R) (Q : Polynomial R)
  (hQ : Q.natDegree ≤ t) (k : ℕ) : A280443.geomCoeff t α Q (1 + k * t) = α ^ k * A280443.geomCoeff t α Q 1
```

- `A280443.geomCoeff_add_mul` · line 1873 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A280443.geomCoeff_add_mul.{u_1} {R : Type u_1} [CommRing R] (t : ℕ) (ht : 0 < t) (α : R) (Q : Polynomial R)
  (hQ : Q.natDegree ≤ t) (n : ℕ) (hn : 1 ≤ n) (k : ℕ) :
  A280443.geomCoeff t α Q (n + k * t) = α ^ k * A280443.geomCoeff t α Q n
```

- `A280443.odd_filter_card` · line 1883 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A280443.odd_filter_card (t : ℕ) : {j ∈ Finset.range t | j % 2 = 1}.card = t / 2
```

- `A280443.Q_degree` · line 1895 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A280443.Q_degree (p t : ℕ) :
  (∏ j ∈ Finset.range t with j % 2 = 1, (1 + Polynomial.C (↑(2 * j + 1) ^ 2) * Polynomial.X) ^ 2).natDegree ≤ t
```

- `A280443.scaledInteger_zero` · line 1921 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A280443.scaledInteger_zero : A280443.scaledInteger 0 = 1
```

- `A280443.scaledInteger_succ` · line 1923 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A280443.scaledInteger_succ (n : ℕ) :
  A280443.scaledInteger (n + 1) =
    ∑ k ∈ Finset.range (n + 1),
      ↑(n.descFactorial k) * 2 ^ k * (-1) ^ (k + 1) * OEIS_A280443_H1.ez (k + 1) * A280443.scaledInteger (n - k)
```

- `A280443.ez_one` · line 1929 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A280443.ez_one : OEIS_A280443_H1.ez 1 = -1
```

- `A280443.scaledInteger_odd` · line 1931 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A280443.scaledInteger_odd (n : ℕ) : Odd (A280443.scaledInteger n)
```

- `A280443.c_recurrence` · line 1956 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A280443.c_recurrence (E c : ℕ → ℚ)
  (hc : ∀ (n : ℕ), 1 ≤ n → ↑n * c n = ∑ k ∈ Finset.Icc 1 n, ↑k * ((-1) ^ k * E k / (2 * ↑k)) * c (n - k)) (n : ℕ) :
  2 * (↑n + 1) * c (n + 1) = ∑ k ∈ Finset.range (n + 1), (-1) ^ (k + 1) * E (k + 1) * c (n - k)
```

- `A280443.scaledInteger_eq` · line 1977 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A280443.scaledInteger_eq (E c : ℕ → ℚ) (hE0 : E 0 = 1)
  (hE : ∀ (n : ℕ), 1 ≤ n → ∑ k ∈ Finset.range (n + 1), ↑((2 * n).choose (2 * k)) * E k = 0) (hc0 : c 0 = 1)
  (hc : ∀ (n : ℕ), 1 ≤ n → ↑n * c n = ∑ k ∈ Finset.Icc 1 n, ↑k * ((-1) ^ k * E k / (2 * ↑k)) * c (n - k)) (n : ℕ) :
  ↑(A280443.scaledInteger n) = 2 ^ n * ↑n.factorial * c n
```

- `A280443.numerator_odd` · line 2006 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A280443.numerator_odd (E c : ℕ → ℚ) (hE0 : E 0 = 1)
  (hE : ∀ (n : ℕ), 1 ≤ n → ∑ k ∈ Finset.range (n + 1), ↑((2 * n).choose (2 * k)) * E k = 0) (hc0 : c 0 = 1)
  (hc : ∀ (n : ℕ), 1 ≤ n → ↑n * c n = ∑ k ∈ Finset.Icc 1 n, ↑k * ((-1) ^ k * E k / (2 * ↑k)) * c (n - k)) (n : ℕ) :
  Odd (c n).num
```

- `A280443.numerator_ne_zero` · line 2019 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A280443.numerator_ne_zero (E c : ℕ → ℚ) (hE0 : E 0 = 1)
  (hE : ∀ (n : ℕ), 1 ≤ n → ∑ k ∈ Finset.range (n + 1), ↑((2 * n).choose (2 * k)) * E k = 0) (hc0 : c 0 = 1)
  (hc : ∀ (n : ℕ), 1 ≤ n → ↑n * c n = ∑ k ∈ Finset.Icc 1 n, ↑k * ((-1) ^ k * E k / (2 * ↑k)) * c (n - k)) (n : ℕ) :
  (c n).num ≠ 0
```

- `A280443.c_one` · line 2039 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A280443.c_one (E c : ℕ → ℚ) (hE0 : E 0 = 1)
  (hE : ∀ (n : ℕ), 1 ≤ n → ∑ k ∈ Finset.range (n + 1), ↑((2 * n).choose (2 * k)) * E k = 0) (hc0 : c 0 = 1)
  (hc : ∀ (n : ℕ), 1 ≤ n → ↑n * c n = ∑ k ∈ Finset.Icc 1 n, ↑k * ((-1) ^ k * E k / (2 * ↑k)) * c (n - k)) : c 1 = 1 / 2
```

- `A280443.c_two` · line 2046 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A280443.c_two (E c : ℕ → ℚ) (hE0 : E 0 = 1)
  (hE : ∀ (n : ℕ), 1 ≤ n → ∑ k ∈ Finset.range (n + 1), ↑((2 * n).choose (2 * k)) * E k = 0) (hc0 : c 0 = 1)
  (hc : ∀ (n : ℕ), 1 ≤ n → ↑n * c n = ∑ k ∈ Finset.Icc 1 n, ↑k * ((-1) ^ k * E k / (2 * ↑k)) * c (n - k)) : c 2 = 11 / 8
```

- `A280443.prime_dvd_numerator_periodic` · line 2056 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A280443.prime_dvd_numerator_periodic (E c : ℕ → ℚ) (hE0 : E 0 = 1)
  (hE : ∀ (n : ℕ), 1 ≤ n → ∑ k ∈ Finset.range (n + 1), ↑((2 * n).choose (2 * k)) * E k = 0) (hc0 : c 0 = 1)
  (hc : ∀ (n : ℕ), 1 ≤ n → ↑n * c n = ∑ k ∈ Finset.Icc 1 n, ↑k * ((-1) ^ k * E k / (2 * ↑k)) * c (n - k)) (p : ℕ)
  (hp : Nat.Prime p) (ho : Odd p) (n : ℕ) (hn : 1 ≤ n) (k : ℕ) : ↑p ∣ (c (n + k * ((p - 1) / 2))).num ↔ ↑p ∣ (c n).num
```

- `A280443.prime_avoids_one_progression` · line 2076 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A280443.prime_avoids_one_progression (E c : ℕ → ℚ) (hE0 : E 0 = 1)
  (hE : ∀ (n : ℕ), 1 ≤ n → ∑ k ∈ Finset.range (n + 1), ↑((2 * n).choose (2 * k)) * E k = 0) (hc0 : c 0 = 1)
  (hc : ∀ (n : ℕ), 1 ≤ n → ↑n * c n = ∑ k ∈ Finset.Icc 1 n, ↑k * ((-1) ^ k * E k / (2 * ↑k)) * c (n - k)) (p : ℕ)
  (hp : Nat.Prime p) (ho : Odd p) (k : ℕ) : ¬↑p ∣ (c (1 + k * ((p - 1) / 2))).num
```

- `A280443.avoids_finite_odd_primes` · line 2098 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A280443.avoids_finite_odd_primes (E c : ℕ → ℚ) (hE0 : E 0 = 1)
  (hE : ∀ (n : ℕ), 1 ≤ n → ∑ k ∈ Finset.range (n + 1), ↑((2 * n).choose (2 * k)) * E k = 0) (hc0 : c 0 = 1)
  (hc : ∀ (n : ℕ), 1 ≤ n → ↑n * c n = ∑ k ∈ Finset.Icc 1 n, ↑k * ((-1) ^ k * E k / (2 * ↑k)) * c (n - k)) (P : Finset ℕ)
  (hP : ∀ p ∈ P, Nat.Prime p ∧ Odd p) (B : ℕ) : ∃ n, B ≤ n ∧ ∀ p ∈ P, ¬↑p ∣ (c n).num
```

- `A280443.avoids_finite_primes` · line 2118 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A280443.avoids_finite_primes (E c : ℕ → ℚ) (hE0 : E 0 = 1)
  (hE : ∀ (n : ℕ), 1 ≤ n → ∑ k ∈ Finset.range (n + 1), ↑((2 * n).choose (2 * k)) * E k = 0) (hc0 : c 0 = 1)
  (hc : ∀ (n : ℕ), 1 ≤ n → ↑n * c n = ∑ k ∈ Finset.Icc 1 n, ↑k * ((-1) ^ k * E k / (2 * ↑k)) * c (n - k)) (P : Finset ℕ)
  (hP : ∀ p ∈ P, Nat.Prime p) (B : ℕ) : ∃ n, B ≤ n ∧ ∀ p ∈ P, ¬↑p ∣ (c n).num
```

- `A280443.ratio_ne_one_iff_odd_prime` · line 2134 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A280443.ratio_ne_one_iff_odd_prime (E c : ℕ → ℚ) (hE0 : E 0 = 1)
  (hE : ∀ (n : ℕ), 1 ≤ n → ∑ k ∈ Finset.range (n + 1), ↑((2 * n).choose (2 * k)) * E k = 0) (hc0 : c 0 = 1)
  (hc : ∀ (n : ℕ), 1 ≤ n → ↑n * c n = ∑ k ∈ Finset.Icc 1 n, ↑k * ((-1) ^ k * E k / (2 * ↑k)) * c (n - k)) (n : ℕ) :
  A280443.ratio (c n) (2 * n).factorial ≠ 1 ↔ ∃ p, Nat.Prime p ∧ Odd p ∧ p ≤ 2 * n ∧ ↑p ∣ (c n).num
```

- `A280443.ratio_eq_gcd_coeff` · line 2150 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A280443.ratio_eq_gcd_coeff (E c : ℕ → ℚ) (hE0 : E 0 = 1)
  (hE : ∀ (n : ℕ), 1 ≤ n → ∑ k ∈ Finset.range (n + 1), ↑((2 * n).choose (2 * k)) * E k = 0) (hc0 : c 0 = 1)
  (hc : ∀ (n : ℕ), 1 ≤ n → ↑n * c n = ∑ k ∈ Finset.Icc 1 n, ↑k * ((-1) ^ k * E k / (2 * ↑k)) * c (n - k)) (n : ℕ) :
  A280443.ratio (c n) (2 * n).factorial = ↑((c n).num.natAbs.gcd (2 * n).factorial)
```

- `A280443.tail_iff_polynomial_cover` · line 2154 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A280443.tail_iff_polynomial_cover (E c : ℕ → ℚ) (hE0 : E 0 = 1)
  (hE : ∀ (n : ℕ), 1 ≤ n → ∑ k ∈ Finset.range (n + 1), ↑((2 * n).choose (2 * k)) * E k = 0) (hc0 : c 0 = 1)
  (hc : ∀ (n : ℕ), 1 ≤ n → ↑n * c n = ∑ k ∈ Finset.Icc 1 n, ↑k * ((-1) ^ k * E k / (2 * ↑k)) * c (n - k)) :
  (∃ N, ∀ (n : ℕ), N ≤ n → A280443.ratio (c n) (2 * n).factorial ≠ 1) ↔
    ∃ N,
      ∀ (n : ℕ),
        N ≤ n →
          ∃ p,
            Nat.Prime p ∧
              Odd p ∧
                p ≤ 2 * n ∧
                  have t := (p - 1) / 2;
                  have Q :=
                    ∏ j ∈ Finset.range t with j % 2 = 1, (1 + Polynomial.C (↑(2 * j + 1) ^ 2) * Polynomial.X) ^ 2;
                  A280443.geomCoeff t ((-1) ^ t) Q n = 0
```

- `A280443.progression_ne_one` · line 2181 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A280443.progression_ne_one (E c : ℕ → ℚ) (hE0 : E 0 = 1)
  (hE : ∀ (n : ℕ), 1 ≤ n → ∑ k ∈ Finset.range (n + 1), ↑((2 * n).choose (2 * k)) * E k = 0) (hc0 : c 0 = 1)
  (hc : ∀ (n : ℕ), 1 ≤ n → ↑n * c n = ∑ k ∈ Finset.Icc 1 n, ↑k * ((-1) ^ k * E k / (2 * ↑k)) * c (n - k)) (k : ℕ) :
  A280443.ratio (c (7 + 5 * k)) (2 * (7 + 5 * k)).factorial ≠ 1
```

- `A280443.arbitrarily_large_nonones` · line 2191 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A280443.arbitrarily_large_nonones (E c : ℕ → ℚ) (hE0 : E 0 = 1)
  (hE : ∀ (n : ℕ), 1 ≤ n → ∑ k ∈ Finset.range (n + 1), ↑((2 * n).choose (2 * k)) * E k = 0) (hc0 : c 0 = 1)
  (hc : ∀ (n : ℕ), 1 ≤ n → ↑n * c n = ∑ k ∈ Finset.Icc 1 n, ↑k * ((-1) ^ k * E k / (2 * ↑k)) * c (n - k)) (B : ℕ) :
  ∃ n, B ≤ n ∧ A280443.ratio (c n) (2 * n).factorial ≠ 1
```

### [`Formal.lean`](lean/Formal.lean)

**verified.**

- `OEIS_A280443_H1.ez_zero` · line 33 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.ez_zero : OEIS_A280443_H1.ez 0 = 1
```

- `OEIS_A280443_H1.ez_succ` · line 38 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.ez_succ (n : ℕ) :
  OEIS_A280443_H1.ez (n + 1) = -∑ k ∈ Finset.range (n + 1), ↑((2 * (n + 1)).choose (2 * k)) * OEIS_A280443_H1.ez k
```

- `OEIS_A280443_H1.E_eq_ez` · line 43 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.E_eq_ez (E : ℕ → ℚ) (hE0 : E 0 = 1)
  (hE : ∀ (n : ℕ), 1 ≤ n → ∑ k ∈ Finset.range (n + 1), ↑((2 * n).choose (2 * k)) * E k = 0) (k : ℕ) :
  E k = ↑(OEIS_A280443_H1.ez k)
```

- `OEIS_A280443_H1.even_add_sub_pow` · line 65 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.even_add_sub_pow (a : ℤ) (m : ℕ) :
  (a + 1) ^ (2 * m) + (a - 1) ^ (2 * m) = 2 * ∑ k ∈ Finset.range (m + 1), ↑((2 * m).choose (2 * k)) * a ^ (2 * k)
```

- `OEIS_A280443_H1.alt_sum_odd` · line 102 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.alt_sum_odd (k : ℕ) : ∑ j ∈ Finset.range (2 * k + 1), (-1) ^ j = 1
```

- `OEIS_A280443_H1.F_zero_of_odd` · line 113 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.F_zero_of_odd {M : ℕ} (hM : Odd M) : OEIS_A280443_H1.F M 0 = 1
```

- `OEIS_A280443_H1.F_rec` · line 118 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.F_rec {M m : ℕ} (hM : Odd M) (hm : 1 ≤ m) :
  ∑ k ∈ Finset.range (m + 1), ↑((2 * m).choose (2 * k)) * OEIS_A280443_H1.F M k = 2 ^ (2 * m - 1) * ↑M ^ (2 * m)
```

- `OEIS_A280443_H1.ez_sub_F_dvd` · line 171 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.ez_sub_F_dvd (p r : ℕ) (hodd : Odd p) (m : ℕ) :
  ↑p ^ (2 * r) ∣ OEIS_A280443_H1.ez m - OEIS_A280443_H1.F (p ^ r) m
```

- `OEIS_A280443_H1.pow_prime_pow_sub_dvd` · line 207 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.pow_prime_pow_sub_dvd (p r : ℕ) (x y : ℤ) : ↑p ∣ x - y → ↑p ^ (r + 1) ∣ x ^ p ^ r - y ^ p ^ r
```

- `OEIS_A280443_H1.le_two_mul_pow` · line 242 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.le_two_mul_pow (p r : ℕ) (hp3 : 3 ≤ p) : r + 1 ≤ 2 * p ^ r
```

- `OEIS_A280443_H1.ez_sub_b_dvd` · line 250 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.ez_sub_b_dvd (p k : ℕ) (hp : Nat.Prime p) (hodd : Odd p) (hk : 1 ≤ k) :
  ↑p ^ (k.factorization p + 1) ∣ OEIS_A280443_H1.ez k - OEIS_A280443_H1.b p k
```

- `OEIS_A280443_H1.factorial_eq_prod_Icc` · line 409 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.factorial_eq_prod_Icc (m : ℕ) : m.factorial = ∏ i ∈ Finset.Icc 1 m, i
```

- `OEIS_A280443_H1.fact_factorization_le` · line 415 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.fact_factorization_le (p : ℕ) (hp : Nat.Prime p) (hp3 : 3 ≤ p) (m : ℕ) :
  m.factorial.factorization p ≤ m / 2
```

- `OEIS_A280443_H1.isPInt_iff` · line 488 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.isPInt_iff (p : ℕ) (hp : Nat.Prime p) (x : ℚ) :
  OEIS_A280443_H1.IsPInt p x ↔ ∃ a b, 0 < b ∧ ¬p ∣ b ∧ x = ↑a / ↑b
```

- `OEIS_A280443_H1.isPInt_int'` · line 517 · verified · axioms `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.isPInt_int' (p : ℕ) (hp : Nat.Prime p) (a : ℤ) : OEIS_A280443_H1.IsPInt p ↑a
```

- `OEIS_A280443_H1.isPInt_add` · line 522 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.isPInt_add (p : ℕ) (hp : Nat.Prime p) {x y : ℚ} (hx : OEIS_A280443_H1.IsPInt p x)
  (hy : OEIS_A280443_H1.IsPInt p y) : OEIS_A280443_H1.IsPInt p (x + y)
```

- `OEIS_A280443_H1.isPInt_neg` · line 532 · verified · axioms none

```lean
OEIS_A280443_H1.isPInt_neg (p : ℕ) {x : ℚ} (hx : OEIS_A280443_H1.IsPInt p x) : OEIS_A280443_H1.IsPInt p (-x)
```

- `OEIS_A280443_H1.isPInt_sub` · line 536 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.isPInt_sub (p : ℕ) (hp : Nat.Prime p) {x y : ℚ} (hx : OEIS_A280443_H1.IsPInt p x)
  (hy : OEIS_A280443_H1.IsPInt p y) : OEIS_A280443_H1.IsPInt p (x - y)
```

- `OEIS_A280443_H1.isPInt_mul` · line 542 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.isPInt_mul (p : ℕ) (hp : Nat.Prime p) {x y : ℚ} (hx : OEIS_A280443_H1.IsPInt p x)
  (hy : OEIS_A280443_H1.IsPInt p y) : OEIS_A280443_H1.IsPInt p (x * y)
```

- `OEIS_A280443_H1.isPMulPInt_isPInt` · line 556 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.isPMulPInt_isPInt (p : ℕ) (hp : Nat.Prime p) {x : ℚ} (hx : OEIS_A280443_H1.IsPMulPInt p x) :
  OEIS_A280443_H1.IsPInt p x
```

- `OEIS_A280443_H1.isPMulPInt_zero` · line 562 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.isPMulPInt_zero (p : ℕ) (hp : Nat.Prime p) : OEIS_A280443_H1.IsPMulPInt p 0
```

- `OEIS_A280443_H1.isPMulPInt_add` · line 566 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.isPMulPInt_add (p : ℕ) (hp : Nat.Prime p) {x y : ℚ} (hx : OEIS_A280443_H1.IsPMulPInt p x)
  (hy : OEIS_A280443_H1.IsPMulPInt p y) : OEIS_A280443_H1.IsPMulPInt p (x + y)
```

- `OEIS_A280443_H1.isPMulPInt_mul_left` · line 573 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.isPMulPInt_mul_left (p : ℕ) (hp : Nat.Prime p) {a x : ℚ} (ha : OEIS_A280443_H1.IsPInt p a)
  (hx : OEIS_A280443_H1.IsPMulPInt p x) : OEIS_A280443_H1.IsPMulPInt p (a * x)
```

- `OEIS_A280443_H1.isPMulPInt_mul_right` · line 579 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.isPMulPInt_mul_right (p : ℕ) (hp : Nat.Prime p) {x a : ℚ} (hx : OEIS_A280443_H1.IsPMulPInt p x)
  (ha : OEIS_A280443_H1.IsPInt p a) : OEIS_A280443_H1.IsPMulPInt p (x * a)
```

- `OEIS_A280443_H1.isPMulPInt_pow_div_fact` · line 585 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.isPMulPInt_pow_div_fact (p m : ℕ) (hp : Nat.Prime p) (hp3 : 3 ≤ p) (hm : 1 ≤ m) :
  OEIS_A280443_H1.IsPMulPInt p (↑p ^ m / ↑m.factorial)
```

- `OEIS_A280443_H1.modX_refl.{u_1}` · line 610 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.modX_refl.{u_1} {R : Type u_1} [Semiring R] (N : ℕ) (f : Polynomial R) : OEIS_A280443_H1.ModX N f f
```

- `OEIS_A280443_H1.modX_symm.{u_1}` · line 614 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.modX_symm.{u_1} {R : Type u_1} [Semiring R] {N : ℕ} {f g : Polynomial R}
  (h : OEIS_A280443_H1.ModX N f g) : OEIS_A280443_H1.ModX N g f
```

- `OEIS_A280443_H1.modX_trans.{u_1}` · line 619 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.modX_trans.{u_1} {R : Type u_1} [Semiring R] {N : ℕ} {f g h : Polynomial R}
  (h1 : OEIS_A280443_H1.ModX N f g) (h2 : OEIS_A280443_H1.ModX N g h) : OEIS_A280443_H1.ModX N f h
```

- `OEIS_A280443_H1.modX_add.{u_1}` · line 624 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.modX_add.{u_1} {R : Type u_1} [Semiring R] {N : ℕ} {f1 f2 g1 g2 : Polynomial R}
  (h1 : OEIS_A280443_H1.ModX N f1 g1) (h2 : OEIS_A280443_H1.ModX N f2 g2) : OEIS_A280443_H1.ModX N (f1 + f2) (g1 + g2)
```

- `OEIS_A280443_H1.coeff_mul_range.{u_1}` · line 630 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.coeff_mul_range.{u_1} {R : Type u_1} [Semiring R] (f g : Polynomial R) (d : ℕ) :
  (f * g).coeff d = ∑ x ∈ Finset.range (d + 1), f.coeff x * g.coeff (d - x)
```

- `OEIS_A280443_H1.modX_mul.{u_1}` · line 635 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.modX_mul.{u_1} {R : Type u_1} [Semiring R] {N : ℕ} {f1 f2 g1 g2 : Polynomial R}
  (h1 : OEIS_A280443_H1.ModX N f1 g1) (h2 : OEIS_A280443_H1.ModX N f2 g2) : OEIS_A280443_H1.ModX N (f1 * f2) (g1 * g2)
```

- `OEIS_A280443_H1.modX_sum.{u_1,` · line 644 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.modX_sum.{u_1, u_2} {R : Type u_1} {ι : Type u_2} [Semiring R] (N : ℕ) (s : Finset ι)
  (f g : ι → Polynomial R) (h : ∀ i ∈ s, OEIS_A280443_H1.ModX N (f i) (g i)) :
  OEIS_A280443_H1.ModX N (∑ i ∈ s, f i) (∑ i ∈ s, g i)
```

- `OEIS_A280443_H1.X_mul_deriv_prod.{u_1,` · line 652 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.X_mul_deriv_prod.{u_1, u_2} {R : Type u_1} {ι : Type u_2} [CommRing R] [DecidableEq ι] (s : Finset ι)
  (f : ι → Polynomial R) :
  Polynomial.X * Polynomial.derivative (∏ i ∈ s, f i) =
    ∑ i ∈ s, Polynomial.X * Polynomial.derivative (f i) * ∏ j ∈ s.erase i, f j
```

- `OEIS_A280443_H1.deriv_prod_modX.{u_1,` · line 670 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.deriv_prod_modX.{u_1, u_2} {R : Type u_1} {ι : Type u_2} [CommRing R] [DecidableEq ι] (N : ℕ)
  (s : Finset ι) (f a : ι → Polynomial R)
  (ha : ∀ i ∈ s, OEIS_A280443_H1.ModX N (Polynomial.X * Polynomial.derivative (f i)) (a i * f i)) :
  OEIS_A280443_H1.ModX N (Polynomial.X * Polynomial.derivative (∏ i ∈ s, f i)) ((∑ i ∈ s, a i) * ∏ i ∈ s, f i)
```

- `OEIS_A280443_H1.G_coeff_zero` · line 695 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.G_coeff_zero (N j : ℕ) : (OEIS_A280443_H1.G N j).coeff 0 = 1
```

- `OEIS_A280443_H1.U_coeff_zero` · line 705 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.U_coeff_zero (p N : ℕ) : (OEIS_A280443_H1.U p N).coeff 0 = 1
```

- `OEIS_A280443_H1.G_deriv_modX` · line 714 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.G_deriv_modX (N j : ℕ) :
  OEIS_A280443_H1.ModX N (Polynomial.X * Polynomial.derivative (OEIS_A280443_H1.G N j))
    ((∑ k ∈ Finset.Icc 1 N, Polynomial.C ((-1) ^ (j + k) * ((2 * ↑j + 1) ^ 2) ^ k) * Polynomial.X ^ k) *
      OEIS_A280443_H1.G N j)
```

- `OEIS_A280443_H1.U_deriv_modX` · line 839 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.U_deriv_modX (p N : ℕ) :
  OEIS_A280443_H1.ModX N (Polynomial.X * Polynomial.derivative (OEIS_A280443_H1.U p N))
    ((∑ k ∈ Finset.Icc 1 N, Polynomial.C ((-1) ^ k * OEIS_A280443_H1.bh p k) * Polynomial.X ^ k) *
      OEIS_A280443_H1.U p N)
```

- `OEIS_A280443_H1.isPMulPInt_wQ` · line 869 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.isPMulPInt_wQ (p k : ℕ) (hp : Nat.Prime p) (hodd : Odd p) (hk : 1 ≤ k) :
  OEIS_A280443_H1.IsPMulPInt p (OEIS_A280443_H1.wQ p k)
```

- `OEIS_A280443_H1.ePoly_coeff_zero` · line 903 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.ePoly_coeff_zero (p N k : ℕ) (hk : 1 ≤ k) : (OEIS_A280443_H1.EPoly p N k).coeff 0 = 1
```

- `OEIS_A280443_H1.ePoly_isPInt` · line 913 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.ePoly_isPInt (p N k d : ℕ) (hp : Nat.Prime p) (hodd : Odd p) (hk : 1 ≤ k) :
  OEIS_A280443_H1.IsPInt p ((OEIS_A280443_H1.EPoly p N k).coeff d) ∧
    (1 ≤ d → OEIS_A280443_H1.IsPMulPInt p ((OEIS_A280443_H1.EPoly p N k).coeff d))
```

- `OEIS_A280443_H1.ePoly_deriv_modX` · line 977 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.ePoly_deriv_modX (p N k : ℕ) (hk : 1 ≤ k) :
  OEIS_A280443_H1.ModX N (Polynomial.X * Polynomial.derivative (OEIS_A280443_H1.EPoly p N k))
    (Polynomial.C (OEIS_A280443_H1.wQ p k * ↑k) * Polynomial.X ^ k * OEIS_A280443_H1.EPoly p N k)
```

- `OEIS_A280443_H1.isPInt_sum.{u_1}` · line 1051 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.isPInt_sum.{u_1} {ι : Type u_1} (p : ℕ) (hp : Nat.Prime p) (s : Finset ι) (f : ι → ℚ)
  (hf : ∀ i ∈ s, OEIS_A280443_H1.IsPInt p (f i)) : OEIS_A280443_H1.IsPInt p (∑ i ∈ s, f i)
```

- `OEIS_A280443_H1.isPMulPInt_sum.{u_1}` · line 1062 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.isPMulPInt_sum.{u_1} {ι : Type u_1} (p : ℕ) (hp : Nat.Prime p) (s : Finset ι) (f : ι → ℚ)
  (hf : ∀ i ∈ s, OEIS_A280443_H1.IsPMulPInt p (f i)) : OEIS_A280443_H1.IsPMulPInt p (∑ i ∈ s, f i)
```

- `OEIS_A280443_H1.prod_ePoly_props` · line 1073 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.prod_ePoly_props (p N : ℕ) (hp : Nat.Prime p) (hodd : Odd p) (s : Finset ℕ) :
  (∀ k ∈ s, 1 ≤ k) →
    (∏ k ∈ s, OEIS_A280443_H1.EPoly p N k).coeff 0 = 1 ∧
      ∀ (d : ℕ),
        OEIS_A280443_H1.IsPInt p ((∏ k ∈ s, OEIS_A280443_H1.EPoly p N k).coeff d) ∧
          (1 ≤ d → OEIS_A280443_H1.IsPMulPInt p ((∏ k ∈ s, OEIS_A280443_H1.EPoly p N k).coeff d))
```

- `OEIS_A280443_H1.hPoly_coeff_zero` · line 1113 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.hPoly_coeff_zero (p N : ℕ) (hp : Nat.Prime p) (hodd : Odd p) : (OEIS_A280443_H1.HPoly p N).coeff 0 = 1
```

- `OEIS_A280443_H1.hPoly_props` · line 1118 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.hPoly_props (p N d : ℕ) (hp : Nat.Prime p) (hodd : Odd p) :
  OEIS_A280443_H1.IsPInt p ((OEIS_A280443_H1.HPoly p N).coeff d) ∧
    (1 ≤ d → OEIS_A280443_H1.IsPMulPInt p ((OEIS_A280443_H1.HPoly p N).coeff d))
```

- `OEIS_A280443_H1.hPoly_deriv_modX` · line 1123 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.hPoly_deriv_modX (p N : ℕ) :
  OEIS_A280443_H1.ModX N (Polynomial.X * Polynomial.derivative (OEIS_A280443_H1.HPoly p N))
    ((∑ k ∈ Finset.Icc 1 N, Polynomial.C (OEIS_A280443_H1.wQ p k * ↑k) * Polynomial.X ^ k) * OEIS_A280443_H1.HPoly p N)
```

- `OEIS_A280443_H1.U_map_deriv_modX` · line 1132 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.U_map_deriv_modX (p N : ℕ) :
  OEIS_A280443_H1.ModX N
    (Polynomial.X * Polynomial.derivative (Polynomial.map (Int.castRingHom ℚ) (OEIS_A280443_H1.U p N)))
    ((∑ k ∈ Finset.Icc 1 N, Polynomial.C ((-1) ^ k * ↑(OEIS_A280443_H1.bh p k)) * Polynomial.X ^ k) *
      Polynomial.map (Int.castRingHom ℚ) (OEIS_A280443_H1.U p N))
```

- `OEIS_A280443_H1.UH_deriv_modX` · line 1151 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.UH_deriv_modX (p N : ℕ) :
  OEIS_A280443_H1.ModX N
    (Polynomial.X *
      Polynomial.derivative (Polynomial.map (Int.castRingHom ℚ) (OEIS_A280443_H1.U p N) * OEIS_A280443_H1.HPoly p N))
    ((∑ k ∈ Finset.Icc 1 N, Polynomial.C ((-1) ^ k * ↑(OEIS_A280443_H1.ez k) / 2) * Polynomial.X ^ k) *
      (Polynomial.map (Int.castRingHom ℚ) (OEIS_A280443_H1.U p N) * OEIS_A280443_H1.HPoly p N))
```

- `OEIS_A280443_H1.UH_coeff_eq_c` · line 1191 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.UH_coeff_eq_c (E c : ℕ → ℚ) (hE0 : E 0 = 1)
  (hE : ∀ (n : ℕ), 1 ≤ n → ∑ k ∈ Finset.range (n + 1), ↑((2 * n).choose (2 * k)) * E k = 0) (hc0 : c 0 = 1)
  (hc : ∀ (n : ℕ), 1 ≤ n → ↑n * c n = ∑ k ∈ Finset.Icc 1 n, ↑k * ((-1) ^ k * E k / (2 * ↑k)) * c (n - k)) (p N : ℕ)
  (hp : Nat.Prime p) (hodd : Odd p) (j : ℕ) :
  j ≤ N → (Polynomial.map (Int.castRingHom ℚ) (OEIS_A280443_H1.U p N) * OEIS_A280443_H1.HPoly p N).coeff j = c j
```

- `OEIS_A280443_H1.c_sub_U_isPMulPInt` · line 1255 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.c_sub_U_isPMulPInt (E c : ℕ → ℚ) (hE0 : E 0 = 1)
  (hE : ∀ (n : ℕ), 1 ≤ n → ∑ k ∈ Finset.range (n + 1), ↑((2 * n).choose (2 * k)) * E k = 0) (hc0 : c 0 = 1)
  (hc : ∀ (n : ℕ), 1 ≤ n → ↑n * c n = ∑ k ∈ Finset.Icc 1 n, ↑k * ((-1) ^ k * E k / (2 * ↑k)) * c (n - k)) (p n : ℕ)
  (hp : Nat.Prime p) (hodd : Odd p) : OEIS_A280443_H1.IsPMulPInt p (c n - ↑((OEIS_A280443_H1.U p n).coeff n))
```

- `OEIS_A280443_H1.dvd_num_iff_dvd_int` · line 1275 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.dvd_num_iff_dvd_int (p : ℕ) (hp : Nat.Prime p) (x : ℚ) (u : ℤ)
  (h : OEIS_A280443_H1.IsPMulPInt p (x - ↑u)) : ↑p ∣ x.num ↔ ↑p ∣ u
```

- `OEIS_A280443_H1.prod_X_sub_C_dvd_of_roots.{u_1}` · line 1319 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.prod_X_sub_C_dvd_of_roots.{u_1} {F : Type u_1} [Field F] (s : Finset F) (f : Polynomial F) :
  (∀ r ∈ s, f.IsRoot r) → ∏ r ∈ s, (Polynomial.X - Polynomial.C r) ∣ f
```

- `OEIS_A280443_H1.revPoly_coeff.{u_1}` · line 1346 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.revPoly_coeff.{u_1} {R : Type u_1} [Semiring R] (m : ℕ) (f : Polynomial R) (d : ℕ) :
  (OEIS_A280443_H1.revPoly m f).coeff d = if d ≤ m then f.coeff (m - d) else 0
```

- `OEIS_A280443_H1.revPoly_mul.{u_1}` · line 1361 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.revPoly_mul.{u_1} {R : Type u_1} [CommRing R] (a b : ℕ) (f g : Polynomial R)
  (hf : ∀ (i : ℕ), a < i → f.coeff i = 0) (hg : ∀ (j : ℕ), b < j → g.coeff j = 0) :
  OEIS_A280443_H1.revPoly (a + b) (f * g) = OEIS_A280443_H1.revPoly a f * OEIS_A280443_H1.revPoly b g
```

- `OEIS_A280443_H1.prod_one_add_X_eq` · line 1428 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.prod_one_add_X_eq (p : ℕ) (hp : Nat.Prime p) (hodd : Odd p) :
  have t := (p - 1) / 2;
  ∏ j ∈ Finset.range t, (1 + Polynomial.C (↑(2 * j + 1) ^ 2) * Polynomial.X) =
    1 - Polynomial.C ((-1) ^ t) * Polynomial.X ^ t
```

- `OEIS_A280443_H1.U_mod_p_coeff` · line 1562 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.U_mod_p_coeff (p n : ℕ) (hp : Nat.Prime p) (hodd : Odd p) :
  have t := (p - 1) / 2;
  have Q := ∏ j ∈ Finset.range t with j % 2 = 1, (1 + Polynomial.C (↑(2 * j + 1) ^ 2) * Polynomial.X) ^ 2;
  ↑((OEIS_A280443_H1.U p n).coeff n) = ∑ i ∈ Finset.range (n / t + 1), ((-1) ^ t) ^ i * Q.coeff (n - i * t)
```

- `A280443.mod_characterization` · line 1778 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A280443.mod_characterization : OMA.R_oeis_a280443_R1.H1
```

### [`Helpers.lean`](lean/Helpers.lean)

**verified.**

- `A280443.ratio_eq_gcd` · line 7 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A280443.ratio_eq_gcd (x : ℚ) (m : ℕ) (hm : 0 < m) (hx : x.num ≠ 0) : A280443.ratio x m = ↑(x.num.natAbs.gcd m)
```

- `A280443.ratio_ne_one_of_num_zero` · line 30 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A280443.ratio_ne_one_of_num_zero (x : ℚ) (m : ℕ) (hx : x.num = 0) : A280443.ratio x m ≠ 1
```

- `A280443.ratio_eq_one_iff` · line 33 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A280443.ratio_eq_one_iff (x : ℚ) (m : ℕ) (hm : 0 < m) : A280443.ratio x m = 1 ↔ x.num ≠ 0 ∧ x.num.natAbs.Coprime m
```

- `A280443.ratio_factorial_ne_one_iff` · line 40 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A280443.ratio_factorial_ne_one_iff (x : ℚ) (m : ℕ) (hx : x.num ≠ 0) :
  A280443.ratio x m.factorial ≠ 1 ↔ ∃ p, Nat.Prime p ∧ p ≤ m ∧ ↑p ∣ x.num
```

### [`Obstruction.lean`](lean/unverified/Obstruction.lean)

**unverified — fails.**

First error

> failed to synthesize instance of type class
>   OfNat ℕ 0
> numerals are polymorphic in Lean, but the numeral `0` cannot be used in a context where the expected type is
>   ℕ
> due to the absence of the instance above
> 
> Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.

- `c_one` · line 14 · unverified · axioms unavailable

```lean
lemma c_one : c 1 = 1/2
```

- `c_two` · line 21 · unverified · axioms unavailable

```lean
lemma c_two : c 2 = 11/8
```

- `prime_dvd_numerator_periodic` · line 31 · unverified · axioms unavailable

```lean
lemma prime_dvd_numerator_periodic (p : ℕ) (hp : p.Prime) (ho : Odd p)
    (n : ℕ) (hn : 1 ≤ n) (k : ℕ) :
    (p:ℤ) ∣ (c (n+k*((p-1)/2))).num ↔ (p:ℤ) ∣ (c n).num
```

- `prime_avoids_one_progression` · line 51 · unverified · axioms unavailable

```lean
lemma prime_avoids_one_progression (p : ℕ) (hp : p.Prime) (ho : Odd p) (k : ℕ) :
    ¬ (p : ℤ) ∣ (c (1 + k*((p-1)/2))).num
```

- `avoids_finite_odd_primes` · line 73 · unverified · axioms unavailable

```lean
lemma avoids_finite_odd_primes (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ Odd p)
    (B : ℕ) : ∃ n : ℕ, B ≤ n ∧ ∀ p ∈ P, ¬ (p : ℤ) ∣ (c n).num
```

- `avoids_finite_primes` · line 93 · unverified · axioms unavailable

```lean
lemma avoids_finite_primes (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (B : ℕ) : ∃ n : ℕ, B ≤ n ∧ ∀ p ∈ P, ¬ (p : ℤ) ∣ (c n).num
```

- `ratio_ne_one_iff_odd_prime` · line 109 · unverified · axioms unavailable

```lean
lemma ratio_ne_one_iff_odd_prime (n : ℕ) :
    ratio (c n) (2*n).factorial ≠ 1 ↔
      ∃ p : ℕ, p.Prime ∧ Odd p ∧ p ≤ 2*n ∧ (p:ℤ) ∣ (c n).num
```

- `ratio_eq_gcd_coeff` · line 125 · unverified · axioms unavailable

```lean
lemma ratio_eq_gcd_coeff (n : ℕ) :
    ratio (c n) (2*n).factorial = (Nat.gcd (c n).num.natAbs (2*n).factorial : ℤ)
```

- `tail_iff_polynomial_cover` · line 129 · unverified · axioms unavailable

```lean
lemma tail_iff_polynomial_cover :
    (∃ N : ℕ, ∀ n : ℕ, N ≤ n → ratio (c n) (2*n).factorial ≠ 1) ↔
    (∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ p : ℕ,
      p.Prime ∧ Odd p ∧ p ≤ 2*n ∧
      let t := (p-1)/2
      let Q : Polynomial (ZMod p) :=
        ∏ j ∈ (Finset.range t).filter (fun j => j % 2 = 1),
          (1 + Polynomial.C (((2*j+1:ℕ):ZMod p)^2) * Polynomial.X)^2
      geomCoeff t ((-1:ZMod p)^t) Q n = 0)
```

- `progression_ne_one` · line 156 · unverified · axioms unavailable

```lean
lemma progression_ne_one (k : ℕ) : ratio (c (7+5*k)) (2*(7+5*k)).factorial ≠ 1
```

- `arbitrarily_large_nonones` · line 166 · unverified · axioms unavailable

```lean
lemma arbitrarily_large_nonones (B : ℕ) :
    ∃ n : ℕ, B ≤ n ∧ ratio (c n) (2*n).factorial ≠ 1
```

### [`Parity.lean`](lean/unverified/Parity.lean)

**unverified — fails.**

First error

> unknown namespace `OEIS_A280443_H1`

- `scaledInteger_zero` · line 10 · unverified · axioms unavailable

```lean
lemma scaledInteger_zero : scaledInteger 0 = 1
```

- `scaledInteger_succ` · line 12 · unverified · axioms unavailable

```lean
lemma scaledInteger_succ (n : ℕ) :
    scaledInteger (n+1) = ∑ k ∈ Finset.range (n+1),
      (n.descFactorial k : ℤ) * 2^k * (-1)^(k+1) * ez (k+1) * scaledInteger (n-k)
```

- `ez_one` · line 18 · unverified · axioms unavailable

```lean
lemma ez_one : ez 1 = -1
```

- `scaledInteger_odd` · line 20 · unverified · axioms unavailable

```lean
lemma scaledInteger_odd (n : ℕ) : Odd (scaledInteger n)
```

- `c_recurrence` · line 45 · unverified · axioms unavailable

```lean
lemma c_recurrence (n : ℕ) :
    (2*(n+1) : ℚ) * c (n+1) =
      ∑ k ∈ Finset.range (n+1), (-1)^(k+1) * E (k+1) * c (n-k)
```

- `scaledInteger_eq` · line 66 · unverified · axioms unavailable

```lean
lemma scaledInteger_eq (n : ℕ) :
    (scaledInteger n : ℚ) = (2:ℚ)^n * (n.factorial:ℚ) * c n
```

- `numerator_odd` · line 95 · unverified · axioms unavailable

```lean
lemma numerator_odd (n : ℕ) : Odd (c n).num
```

- `numerator_ne_zero` · line 108 · unverified · axioms unavailable

```lean
lemma numerator_ne_zero (n : ℕ) : (c n).num ≠ 0
```

### [`ParityTest.lean`](lean/ParityTest.lean)

**verified.**

- `OEIS_A280443_H1.ez_zero` · line 33 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.ez_zero : OEIS_A280443_H1.ez 0 = 1
```

- `OEIS_A280443_H1.ez_succ` · line 38 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.ez_succ (n : ℕ) :
  OEIS_A280443_H1.ez (n + 1) = -∑ k ∈ Finset.range (n + 1), ↑((2 * (n + 1)).choose (2 * k)) * OEIS_A280443_H1.ez k
```

- `OEIS_A280443_H1.E_eq_ez` · line 43 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.E_eq_ez (E : ℕ → ℚ) (hE0 : E 0 = 1)
  (hE : ∀ (n : ℕ), 1 ≤ n → ∑ k ∈ Finset.range (n + 1), ↑((2 * n).choose (2 * k)) * E k = 0) (k : ℕ) :
  E k = ↑(OEIS_A280443_H1.ez k)
```

- `OEIS_A280443_H1.even_add_sub_pow` · line 65 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.even_add_sub_pow (a : ℤ) (m : ℕ) :
  (a + 1) ^ (2 * m) + (a - 1) ^ (2 * m) = 2 * ∑ k ∈ Finset.range (m + 1), ↑((2 * m).choose (2 * k)) * a ^ (2 * k)
```

- `OEIS_A280443_H1.alt_sum_odd` · line 102 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.alt_sum_odd (k : ℕ) : ∑ j ∈ Finset.range (2 * k + 1), (-1) ^ j = 1
```

- `OEIS_A280443_H1.F_zero_of_odd` · line 113 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.F_zero_of_odd {M : ℕ} (hM : Odd M) : OEIS_A280443_H1.F M 0 = 1
```

- `OEIS_A280443_H1.F_rec` · line 118 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.F_rec {M m : ℕ} (hM : Odd M) (hm : 1 ≤ m) :
  ∑ k ∈ Finset.range (m + 1), ↑((2 * m).choose (2 * k)) * OEIS_A280443_H1.F M k = 2 ^ (2 * m - 1) * ↑M ^ (2 * m)
```

- `OEIS_A280443_H1.ez_sub_F_dvd` · line 171 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.ez_sub_F_dvd (p r : ℕ) (hodd : Odd p) (m : ℕ) :
  ↑p ^ (2 * r) ∣ OEIS_A280443_H1.ez m - OEIS_A280443_H1.F (p ^ r) m
```

- `OEIS_A280443_H1.pow_prime_pow_sub_dvd` · line 207 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.pow_prime_pow_sub_dvd (p r : ℕ) (x y : ℤ) : ↑p ∣ x - y → ↑p ^ (r + 1) ∣ x ^ p ^ r - y ^ p ^ r
```

- `OEIS_A280443_H1.le_two_mul_pow` · line 242 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.le_two_mul_pow (p r : ℕ) (hp3 : 3 ≤ p) : r + 1 ≤ 2 * p ^ r
```

- `OEIS_A280443_H1.ez_sub_b_dvd` · line 250 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.ez_sub_b_dvd (p k : ℕ) (hp : Nat.Prime p) (hodd : Odd p) (hk : 1 ≤ k) :
  ↑p ^ (k.factorization p + 1) ∣ OEIS_A280443_H1.ez k - OEIS_A280443_H1.b p k
```

- `OEIS_A280443_H1.factorial_eq_prod_Icc` · line 409 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.factorial_eq_prod_Icc (m : ℕ) : m.factorial = ∏ i ∈ Finset.Icc 1 m, i
```

- `OEIS_A280443_H1.fact_factorization_le` · line 415 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.fact_factorization_le (p : ℕ) (hp : Nat.Prime p) (hp3 : 3 ≤ p) (m : ℕ) :
  m.factorial.factorization p ≤ m / 2
```

- `OEIS_A280443_H1.isPInt_iff` · line 488 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.isPInt_iff (p : ℕ) (hp : Nat.Prime p) (x : ℚ) :
  OEIS_A280443_H1.IsPInt p x ↔ ∃ a b, 0 < b ∧ ¬p ∣ b ∧ x = ↑a / ↑b
```

- `OEIS_A280443_H1.isPInt_int'` · line 517 · verified · axioms `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.isPInt_int' (p : ℕ) (hp : Nat.Prime p) (a : ℤ) : OEIS_A280443_H1.IsPInt p ↑a
```

- `OEIS_A280443_H1.isPInt_add` · line 522 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.isPInt_add (p : ℕ) (hp : Nat.Prime p) {x y : ℚ} (hx : OEIS_A280443_H1.IsPInt p x)
  (hy : OEIS_A280443_H1.IsPInt p y) : OEIS_A280443_H1.IsPInt p (x + y)
```

- `OEIS_A280443_H1.isPInt_neg` · line 532 · verified · axioms none

```lean
OEIS_A280443_H1.isPInt_neg (p : ℕ) {x : ℚ} (hx : OEIS_A280443_H1.IsPInt p x) : OEIS_A280443_H1.IsPInt p (-x)
```

- `OEIS_A280443_H1.isPInt_sub` · line 536 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.isPInt_sub (p : ℕ) (hp : Nat.Prime p) {x y : ℚ} (hx : OEIS_A280443_H1.IsPInt p x)
  (hy : OEIS_A280443_H1.IsPInt p y) : OEIS_A280443_H1.IsPInt p (x - y)
```

- `OEIS_A280443_H1.isPInt_mul` · line 542 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.isPInt_mul (p : ℕ) (hp : Nat.Prime p) {x y : ℚ} (hx : OEIS_A280443_H1.IsPInt p x)
  (hy : OEIS_A280443_H1.IsPInt p y) : OEIS_A280443_H1.IsPInt p (x * y)
```

- `OEIS_A280443_H1.isPMulPInt_isPInt` · line 556 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.isPMulPInt_isPInt (p : ℕ) (hp : Nat.Prime p) {x : ℚ} (hx : OEIS_A280443_H1.IsPMulPInt p x) :
  OEIS_A280443_H1.IsPInt p x
```

- `OEIS_A280443_H1.isPMulPInt_zero` · line 562 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.isPMulPInt_zero (p : ℕ) (hp : Nat.Prime p) : OEIS_A280443_H1.IsPMulPInt p 0
```

- `OEIS_A280443_H1.isPMulPInt_add` · line 566 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.isPMulPInt_add (p : ℕ) (hp : Nat.Prime p) {x y : ℚ} (hx : OEIS_A280443_H1.IsPMulPInt p x)
  (hy : OEIS_A280443_H1.IsPMulPInt p y) : OEIS_A280443_H1.IsPMulPInt p (x + y)
```

- `OEIS_A280443_H1.isPMulPInt_mul_left` · line 573 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.isPMulPInt_mul_left (p : ℕ) (hp : Nat.Prime p) {a x : ℚ} (ha : OEIS_A280443_H1.IsPInt p a)
  (hx : OEIS_A280443_H1.IsPMulPInt p x) : OEIS_A280443_H1.IsPMulPInt p (a * x)
```

- `OEIS_A280443_H1.isPMulPInt_mul_right` · line 579 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.isPMulPInt_mul_right (p : ℕ) (hp : Nat.Prime p) {x a : ℚ} (hx : OEIS_A280443_H1.IsPMulPInt p x)
  (ha : OEIS_A280443_H1.IsPInt p a) : OEIS_A280443_H1.IsPMulPInt p (x * a)
```

- `OEIS_A280443_H1.isPMulPInt_pow_div_fact` · line 585 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.isPMulPInt_pow_div_fact (p m : ℕ) (hp : Nat.Prime p) (hp3 : 3 ≤ p) (hm : 1 ≤ m) :
  OEIS_A280443_H1.IsPMulPInt p (↑p ^ m / ↑m.factorial)
```

- `OEIS_A280443_H1.modX_refl.{u_1}` · line 610 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.modX_refl.{u_1} {R : Type u_1} [Semiring R] (N : ℕ) (f : Polynomial R) : OEIS_A280443_H1.ModX N f f
```

- `OEIS_A280443_H1.modX_symm.{u_1}` · line 614 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.modX_symm.{u_1} {R : Type u_1} [Semiring R] {N : ℕ} {f g : Polynomial R}
  (h : OEIS_A280443_H1.ModX N f g) : OEIS_A280443_H1.ModX N g f
```

- `OEIS_A280443_H1.modX_trans.{u_1}` · line 619 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.modX_trans.{u_1} {R : Type u_1} [Semiring R] {N : ℕ} {f g h : Polynomial R}
  (h1 : OEIS_A280443_H1.ModX N f g) (h2 : OEIS_A280443_H1.ModX N g h) : OEIS_A280443_H1.ModX N f h
```

- `OEIS_A280443_H1.modX_add.{u_1}` · line 624 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.modX_add.{u_1} {R : Type u_1} [Semiring R] {N : ℕ} {f1 f2 g1 g2 : Polynomial R}
  (h1 : OEIS_A280443_H1.ModX N f1 g1) (h2 : OEIS_A280443_H1.ModX N f2 g2) : OEIS_A280443_H1.ModX N (f1 + f2) (g1 + g2)
```

- `OEIS_A280443_H1.coeff_mul_range.{u_1}` · line 630 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.coeff_mul_range.{u_1} {R : Type u_1} [Semiring R] (f g : Polynomial R) (d : ℕ) :
  (f * g).coeff d = ∑ x ∈ Finset.range (d + 1), f.coeff x * g.coeff (d - x)
```

- `OEIS_A280443_H1.modX_mul.{u_1}` · line 635 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.modX_mul.{u_1} {R : Type u_1} [Semiring R] {N : ℕ} {f1 f2 g1 g2 : Polynomial R}
  (h1 : OEIS_A280443_H1.ModX N f1 g1) (h2 : OEIS_A280443_H1.ModX N f2 g2) : OEIS_A280443_H1.ModX N (f1 * f2) (g1 * g2)
```

- `OEIS_A280443_H1.modX_sum.{u_1,` · line 644 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.modX_sum.{u_1, u_2} {R : Type u_1} {ι : Type u_2} [Semiring R] (N : ℕ) (s : Finset ι)
  (f g : ι → Polynomial R) (h : ∀ i ∈ s, OEIS_A280443_H1.ModX N (f i) (g i)) :
  OEIS_A280443_H1.ModX N (∑ i ∈ s, f i) (∑ i ∈ s, g i)
```

- `OEIS_A280443_H1.X_mul_deriv_prod.{u_1,` · line 652 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.X_mul_deriv_prod.{u_1, u_2} {R : Type u_1} {ι : Type u_2} [CommRing R] [DecidableEq ι] (s : Finset ι)
  (f : ι → Polynomial R) :
  Polynomial.X * Polynomial.derivative (∏ i ∈ s, f i) =
    ∑ i ∈ s, Polynomial.X * Polynomial.derivative (f i) * ∏ j ∈ s.erase i, f j
```

- `OEIS_A280443_H1.deriv_prod_modX.{u_1,` · line 670 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.deriv_prod_modX.{u_1, u_2} {R : Type u_1} {ι : Type u_2} [CommRing R] [DecidableEq ι] (N : ℕ)
  (s : Finset ι) (f a : ι → Polynomial R)
  (ha : ∀ i ∈ s, OEIS_A280443_H1.ModX N (Polynomial.X * Polynomial.derivative (f i)) (a i * f i)) :
  OEIS_A280443_H1.ModX N (Polynomial.X * Polynomial.derivative (∏ i ∈ s, f i)) ((∑ i ∈ s, a i) * ∏ i ∈ s, f i)
```

- `OEIS_A280443_H1.G_coeff_zero` · line 695 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.G_coeff_zero (N j : ℕ) : (OEIS_A280443_H1.G N j).coeff 0 = 1
```

- `OEIS_A280443_H1.U_coeff_zero` · line 705 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.U_coeff_zero (p N : ℕ) : (OEIS_A280443_H1.U p N).coeff 0 = 1
```

- `OEIS_A280443_H1.G_deriv_modX` · line 714 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.G_deriv_modX (N j : ℕ) :
  OEIS_A280443_H1.ModX N (Polynomial.X * Polynomial.derivative (OEIS_A280443_H1.G N j))
    ((∑ k ∈ Finset.Icc 1 N, Polynomial.C ((-1) ^ (j + k) * ((2 * ↑j + 1) ^ 2) ^ k) * Polynomial.X ^ k) *
      OEIS_A280443_H1.G N j)
```

- `OEIS_A280443_H1.U_deriv_modX` · line 839 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.U_deriv_modX (p N : ℕ) :
  OEIS_A280443_H1.ModX N (Polynomial.X * Polynomial.derivative (OEIS_A280443_H1.U p N))
    ((∑ k ∈ Finset.Icc 1 N, Polynomial.C ((-1) ^ k * OEIS_A280443_H1.bh p k) * Polynomial.X ^ k) *
      OEIS_A280443_H1.U p N)
```

- `OEIS_A280443_H1.isPMulPInt_wQ` · line 869 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.isPMulPInt_wQ (p k : ℕ) (hp : Nat.Prime p) (hodd : Odd p) (hk : 1 ≤ k) :
  OEIS_A280443_H1.IsPMulPInt p (OEIS_A280443_H1.wQ p k)
```

- `OEIS_A280443_H1.ePoly_coeff_zero` · line 903 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.ePoly_coeff_zero (p N k : ℕ) (hk : 1 ≤ k) : (OEIS_A280443_H1.EPoly p N k).coeff 0 = 1
```

- `OEIS_A280443_H1.ePoly_isPInt` · line 913 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.ePoly_isPInt (p N k d : ℕ) (hp : Nat.Prime p) (hodd : Odd p) (hk : 1 ≤ k) :
  OEIS_A280443_H1.IsPInt p ((OEIS_A280443_H1.EPoly p N k).coeff d) ∧
    (1 ≤ d → OEIS_A280443_H1.IsPMulPInt p ((OEIS_A280443_H1.EPoly p N k).coeff d))
```

- `OEIS_A280443_H1.ePoly_deriv_modX` · line 977 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.ePoly_deriv_modX (p N k : ℕ) (hk : 1 ≤ k) :
  OEIS_A280443_H1.ModX N (Polynomial.X * Polynomial.derivative (OEIS_A280443_H1.EPoly p N k))
    (Polynomial.C (OEIS_A280443_H1.wQ p k * ↑k) * Polynomial.X ^ k * OEIS_A280443_H1.EPoly p N k)
```

- `OEIS_A280443_H1.isPInt_sum.{u_1}` · line 1051 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.isPInt_sum.{u_1} {ι : Type u_1} (p : ℕ) (hp : Nat.Prime p) (s : Finset ι) (f : ι → ℚ)
  (hf : ∀ i ∈ s, OEIS_A280443_H1.IsPInt p (f i)) : OEIS_A280443_H1.IsPInt p (∑ i ∈ s, f i)
```

- `OEIS_A280443_H1.isPMulPInt_sum.{u_1}` · line 1062 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.isPMulPInt_sum.{u_1} {ι : Type u_1} (p : ℕ) (hp : Nat.Prime p) (s : Finset ι) (f : ι → ℚ)
  (hf : ∀ i ∈ s, OEIS_A280443_H1.IsPMulPInt p (f i)) : OEIS_A280443_H1.IsPMulPInt p (∑ i ∈ s, f i)
```

- `OEIS_A280443_H1.prod_ePoly_props` · line 1073 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.prod_ePoly_props (p N : ℕ) (hp : Nat.Prime p) (hodd : Odd p) (s : Finset ℕ) :
  (∀ k ∈ s, 1 ≤ k) →
    (∏ k ∈ s, OEIS_A280443_H1.EPoly p N k).coeff 0 = 1 ∧
      ∀ (d : ℕ),
        OEIS_A280443_H1.IsPInt p ((∏ k ∈ s, OEIS_A280443_H1.EPoly p N k).coeff d) ∧
          (1 ≤ d → OEIS_A280443_H1.IsPMulPInt p ((∏ k ∈ s, OEIS_A280443_H1.EPoly p N k).coeff d))
```

- `OEIS_A280443_H1.hPoly_coeff_zero` · line 1113 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.hPoly_coeff_zero (p N : ℕ) (hp : Nat.Prime p) (hodd : Odd p) : (OEIS_A280443_H1.HPoly p N).coeff 0 = 1
```

- `OEIS_A280443_H1.hPoly_props` · line 1118 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.hPoly_props (p N d : ℕ) (hp : Nat.Prime p) (hodd : Odd p) :
  OEIS_A280443_H1.IsPInt p ((OEIS_A280443_H1.HPoly p N).coeff d) ∧
    (1 ≤ d → OEIS_A280443_H1.IsPMulPInt p ((OEIS_A280443_H1.HPoly p N).coeff d))
```

- `OEIS_A280443_H1.hPoly_deriv_modX` · line 1123 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.hPoly_deriv_modX (p N : ℕ) :
  OEIS_A280443_H1.ModX N (Polynomial.X * Polynomial.derivative (OEIS_A280443_H1.HPoly p N))
    ((∑ k ∈ Finset.Icc 1 N, Polynomial.C (OEIS_A280443_H1.wQ p k * ↑k) * Polynomial.X ^ k) * OEIS_A280443_H1.HPoly p N)
```

- `OEIS_A280443_H1.U_map_deriv_modX` · line 1132 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.U_map_deriv_modX (p N : ℕ) :
  OEIS_A280443_H1.ModX N
    (Polynomial.X * Polynomial.derivative (Polynomial.map (Int.castRingHom ℚ) (OEIS_A280443_H1.U p N)))
    ((∑ k ∈ Finset.Icc 1 N, Polynomial.C ((-1) ^ k * ↑(OEIS_A280443_H1.bh p k)) * Polynomial.X ^ k) *
      Polynomial.map (Int.castRingHom ℚ) (OEIS_A280443_H1.U p N))
```

- `OEIS_A280443_H1.UH_deriv_modX` · line 1151 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.UH_deriv_modX (p N : ℕ) :
  OEIS_A280443_H1.ModX N
    (Polynomial.X *
      Polynomial.derivative (Polynomial.map (Int.castRingHom ℚ) (OEIS_A280443_H1.U p N) * OEIS_A280443_H1.HPoly p N))
    ((∑ k ∈ Finset.Icc 1 N, Polynomial.C ((-1) ^ k * ↑(OEIS_A280443_H1.ez k) / 2) * Polynomial.X ^ k) *
      (Polynomial.map (Int.castRingHom ℚ) (OEIS_A280443_H1.U p N) * OEIS_A280443_H1.HPoly p N))
```

- `OEIS_A280443_H1.UH_coeff_eq_c` · line 1191 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.UH_coeff_eq_c (E c : ℕ → ℚ) (hE0 : E 0 = 1)
  (hE : ∀ (n : ℕ), 1 ≤ n → ∑ k ∈ Finset.range (n + 1), ↑((2 * n).choose (2 * k)) * E k = 0) (hc0 : c 0 = 1)
  (hc : ∀ (n : ℕ), 1 ≤ n → ↑n * c n = ∑ k ∈ Finset.Icc 1 n, ↑k * ((-1) ^ k * E k / (2 * ↑k)) * c (n - k)) (p N : ℕ)
  (hp : Nat.Prime p) (hodd : Odd p) (j : ℕ) :
  j ≤ N → (Polynomial.map (Int.castRingHom ℚ) (OEIS_A280443_H1.U p N) * OEIS_A280443_H1.HPoly p N).coeff j = c j
```

- `OEIS_A280443_H1.c_sub_U_isPMulPInt` · line 1255 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.c_sub_U_isPMulPInt (E c : ℕ → ℚ) (hE0 : E 0 = 1)
  (hE : ∀ (n : ℕ), 1 ≤ n → ∑ k ∈ Finset.range (n + 1), ↑((2 * n).choose (2 * k)) * E k = 0) (hc0 : c 0 = 1)
  (hc : ∀ (n : ℕ), 1 ≤ n → ↑n * c n = ∑ k ∈ Finset.Icc 1 n, ↑k * ((-1) ^ k * E k / (2 * ↑k)) * c (n - k)) (p n : ℕ)
  (hp : Nat.Prime p) (hodd : Odd p) : OEIS_A280443_H1.IsPMulPInt p (c n - ↑((OEIS_A280443_H1.U p n).coeff n))
```

- `OEIS_A280443_H1.dvd_num_iff_dvd_int` · line 1275 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.dvd_num_iff_dvd_int (p : ℕ) (hp : Nat.Prime p) (x : ℚ) (u : ℤ)
  (h : OEIS_A280443_H1.IsPMulPInt p (x - ↑u)) : ↑p ∣ x.num ↔ ↑p ∣ u
```

- `OEIS_A280443_H1.prod_X_sub_C_dvd_of_roots.{u_1}` · line 1319 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.prod_X_sub_C_dvd_of_roots.{u_1} {F : Type u_1} [Field F] (s : Finset F) (f : Polynomial F) :
  (∀ r ∈ s, f.IsRoot r) → ∏ r ∈ s, (Polynomial.X - Polynomial.C r) ∣ f
```

- `OEIS_A280443_H1.revPoly_coeff.{u_1}` · line 1346 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.revPoly_coeff.{u_1} {R : Type u_1} [Semiring R] (m : ℕ) (f : Polynomial R) (d : ℕ) :
  (OEIS_A280443_H1.revPoly m f).coeff d = if d ≤ m then f.coeff (m - d) else 0
```

- `OEIS_A280443_H1.revPoly_mul.{u_1}` · line 1361 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.revPoly_mul.{u_1} {R : Type u_1} [CommRing R] (a b : ℕ) (f g : Polynomial R)
  (hf : ∀ (i : ℕ), a < i → f.coeff i = 0) (hg : ∀ (j : ℕ), b < j → g.coeff j = 0) :
  OEIS_A280443_H1.revPoly (a + b) (f * g) = OEIS_A280443_H1.revPoly a f * OEIS_A280443_H1.revPoly b g
```

- `OEIS_A280443_H1.prod_one_add_X_eq` · line 1428 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.prod_one_add_X_eq (p : ℕ) (hp : Nat.Prime p) (hodd : Odd p) :
  have t := (p - 1) / 2;
  ∏ j ∈ Finset.range t, (1 + Polynomial.C (↑(2 * j + 1) ^ 2) * Polynomial.X) =
    1 - Polynomial.C ((-1) ^ t) * Polynomial.X ^ t
```

- `OEIS_A280443_H1.U_mod_p_coeff` · line 1562 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.U_mod_p_coeff (p n : ℕ) (hp : Nat.Prime p) (hodd : Odd p) :
  have t := (p - 1) / 2;
  have Q := ∏ j ∈ Finset.range t with j % 2 = 1, (1 + Polynomial.C (↑(2 * j + 1) ^ 2) * Polynomial.X) ^ 2;
  ↑((OEIS_A280443_H1.U p n).coeff n) = ∑ i ∈ Finset.range (n / t + 1), ((-1) ^ t) ^ i * Q.coeff (n - i * t)
```

- `A280443.mod_characterization` · line 1778 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A280443.mod_characterization : OMA.R_oeis_a280443_R1.H1
```

- `A280443.scaledInteger_zero` · line 1794 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A280443.scaledInteger_zero : A280443.scaledInteger 0 = 1
```

- `A280443.scaledInteger_succ` · line 1796 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A280443.scaledInteger_succ (n : ℕ) :
  A280443.scaledInteger (n + 1) =
    ∑ k ∈ Finset.range (n + 1),
      ↑(n.descFactorial k) * 2 ^ k * (-1) ^ (k + 1) * OEIS_A280443_H1.ez (k + 1) * A280443.scaledInteger (n - k)
```

- `A280443.ez_one` · line 1802 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A280443.ez_one : OEIS_A280443_H1.ez 1 = -1
```

- `A280443.scaledInteger_odd` · line 1804 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A280443.scaledInteger_odd (n : ℕ) : Odd (A280443.scaledInteger n)
```

- `A280443.c_recurrence` · line 1829 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A280443.c_recurrence (E c : ℕ → ℚ)
  (hc : ∀ (n : ℕ), 1 ≤ n → ↑n * c n = ∑ k ∈ Finset.Icc 1 n, ↑k * ((-1) ^ k * E k / (2 * ↑k)) * c (n - k)) (n : ℕ) :
  2 * (↑n + 1) * c (n + 1) = ∑ k ∈ Finset.range (n + 1), (-1) ^ (k + 1) * E (k + 1) * c (n - k)
```

- `A280443.scaledInteger_eq` · line 1850 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A280443.scaledInteger_eq (E c : ℕ → ℚ) (hE0 : E 0 = 1)
  (hE : ∀ (n : ℕ), 1 ≤ n → ∑ k ∈ Finset.range (n + 1), ↑((2 * n).choose (2 * k)) * E k = 0) (hc0 : c 0 = 1)
  (hc : ∀ (n : ℕ), 1 ≤ n → ↑n * c n = ∑ k ∈ Finset.Icc 1 n, ↑k * ((-1) ^ k * E k / (2 * ↑k)) * c (n - k)) (n : ℕ) :
  ↑(A280443.scaledInteger n) = 2 ^ n * ↑n.factorial * c n
```

- `A280443.numerator_odd` · line 1879 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A280443.numerator_odd (E c : ℕ → ℚ) (hE0 : E 0 = 1)
  (hE : ∀ (n : ℕ), 1 ≤ n → ∑ k ∈ Finset.range (n + 1), ↑((2 * n).choose (2 * k)) * E k = 0) (hc0 : c 0 = 1)
  (hc : ∀ (n : ℕ), 1 ≤ n → ↑n * c n = ∑ k ∈ Finset.Icc 1 n, ↑k * ((-1) ^ k * E k / (2 * ↑k)) * c (n - k)) (n : ℕ) :
  Odd (c n).num
```

- `A280443.numerator_ne_zero` · line 1892 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A280443.numerator_ne_zero (E c : ℕ → ℚ) (hE0 : E 0 = 1)
  (hE : ∀ (n : ℕ), 1 ≤ n → ∑ k ∈ Finset.range (n + 1), ↑((2 * n).choose (2 * k)) * E k = 0) (hc0 : c 0 = 1)
  (hc : ∀ (n : ℕ), 1 ≤ n → ↑n * c n = ∑ k ∈ Finset.Icc 1 n, ↑k * ((-1) ^ k * E k / (2 * ↑k)) * c (n - k)) (n : ℕ) :
  (c n).num ≠ 0
```

### [`Polynomials.lean`](lean/Polynomials.lean)

**verified.**

- `A280443.geomCoeff_step` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A280443.geomCoeff_step.{u_1} {R : Type u_1} [CommRing R] (t : ℕ) (ht : 0 < t) (α : R) (Q : Polynomial R) (n : ℕ) :
  A280443.geomCoeff t α Q (n + t) = Q.coeff (n + t) + α * A280443.geomCoeff t α Q n
```

- `A280443.geomCoeff_period` · line 23 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A280443.geomCoeff_period.{u_1} {R : Type u_1} [CommRing R] (t : ℕ) (ht : 0 < t) (α : R) (Q : Polynomial R)
  (hQ : Q.natDegree ≤ t) (n : ℕ) (hn : 1 ≤ n) : A280443.geomCoeff t α Q (n + t) = α * A280443.geomCoeff t α Q n
```

- `A280443.geomCoeff_one_add_mul` · line 28 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A280443.geomCoeff_one_add_mul.{u_1} {R : Type u_1} [CommRing R] (t : ℕ) (ht : 0 < t) (α : R) (Q : Polynomial R)
  (hQ : Q.natDegree ≤ t) (k : ℕ) : A280443.geomCoeff t α Q (1 + k * t) = α ^ k * A280443.geomCoeff t α Q 1
```

- `A280443.geomCoeff_add_mul` · line 38 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A280443.geomCoeff_add_mul.{u_1} {R : Type u_1} [CommRing R] (t : ℕ) (ht : 0 < t) (α : R) (Q : Polynomial R)
  (hQ : Q.natDegree ≤ t) (n : ℕ) (hn : 1 ≤ n) (k : ℕ) :
  A280443.geomCoeff t α Q (n + k * t) = α ^ k * A280443.geomCoeff t α Q n
```

- `A280443.odd_filter_card` · line 48 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A280443.odd_filter_card (t : ℕ) : {j ∈ Finset.range t | j % 2 = 1}.card = t / 2
```

- `A280443.Q_degree` · line 60 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A280443.Q_degree (p t : ℕ) :
  (∏ j ∈ Finset.range t with j % 2 = 1, (1 + Polynomial.C (↑(2 * j + 1) ^ 2) * Polynomial.X) ^ 2).natDegree ≤ t
```

### [`Scratch.lean`](lean/Scratch.lean)

**verified.**

No named theorems or lemmas found.

### [`SmallCases.lean`](lean/unverified/SmallCases.lean)

**unverified — fails.**

First error

> unexpected identifier; expected command

- `first_drop` · line 2 · unverified · axioms unavailable

```lean
lemma first_drop (E c : ℕ → ℚ) (hE0 : E 0 = 1)
    (hE : ∀ n : ℕ, 1 ≤ n →
      ∑ k ∈ Finset.range (n+1), ((Nat.choose (2*n) (2*k):ℕ):ℚ) * E k = 0)
    (hc0 : c 0 = 1)
    (hc : ∀ n : ℕ, 1 ≤ n →
      (n:ℚ) * c n = ∑ k ∈ Finset.Icc 1 n,
        (k:ℚ) * ((-1)^k * E k / (2*k:ℚ)) * c (n-k)) :
    ratio (c 7) (2*7).factorial = 11 ∧ ratio (c 8) (2*8).factorial = 1
```

### [`SmallTest.lean`](lean/SmallTest.lean)

**verified.**

- `OEIS_A280443_H1.ez_zero` · line 33 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.ez_zero : OEIS_A280443_H1.ez 0 = 1
```

- `OEIS_A280443_H1.ez_succ` · line 38 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.ez_succ (n : ℕ) :
  OEIS_A280443_H1.ez (n + 1) = -∑ k ∈ Finset.range (n + 1), ↑((2 * (n + 1)).choose (2 * k)) * OEIS_A280443_H1.ez k
```

- `OEIS_A280443_H1.E_eq_ez` · line 43 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.E_eq_ez (E : ℕ → ℚ) (hE0 : E 0 = 1)
  (hE : ∀ (n : ℕ), 1 ≤ n → ∑ k ∈ Finset.range (n + 1), ↑((2 * n).choose (2 * k)) * E k = 0) (k : ℕ) :
  E k = ↑(OEIS_A280443_H1.ez k)
```

- `OEIS_A280443_H1.even_add_sub_pow` · line 65 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.even_add_sub_pow (a : ℤ) (m : ℕ) :
  (a + 1) ^ (2 * m) + (a - 1) ^ (2 * m) = 2 * ∑ k ∈ Finset.range (m + 1), ↑((2 * m).choose (2 * k)) * a ^ (2 * k)
```

- `OEIS_A280443_H1.alt_sum_odd` · line 102 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.alt_sum_odd (k : ℕ) : ∑ j ∈ Finset.range (2 * k + 1), (-1) ^ j = 1
```

- `OEIS_A280443_H1.F_zero_of_odd` · line 113 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.F_zero_of_odd {M : ℕ} (hM : Odd M) : OEIS_A280443_H1.F M 0 = 1
```

- `OEIS_A280443_H1.F_rec` · line 118 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.F_rec {M m : ℕ} (hM : Odd M) (hm : 1 ≤ m) :
  ∑ k ∈ Finset.range (m + 1), ↑((2 * m).choose (2 * k)) * OEIS_A280443_H1.F M k = 2 ^ (2 * m - 1) * ↑M ^ (2 * m)
```

- `OEIS_A280443_H1.ez_sub_F_dvd` · line 171 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.ez_sub_F_dvd (p r : ℕ) (hodd : Odd p) (m : ℕ) :
  ↑p ^ (2 * r) ∣ OEIS_A280443_H1.ez m - OEIS_A280443_H1.F (p ^ r) m
```

- `OEIS_A280443_H1.pow_prime_pow_sub_dvd` · line 207 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.pow_prime_pow_sub_dvd (p r : ℕ) (x y : ℤ) : ↑p ∣ x - y → ↑p ^ (r + 1) ∣ x ^ p ^ r - y ^ p ^ r
```

- `OEIS_A280443_H1.le_two_mul_pow` · line 242 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.le_two_mul_pow (p r : ℕ) (hp3 : 3 ≤ p) : r + 1 ≤ 2 * p ^ r
```

- `OEIS_A280443_H1.ez_sub_b_dvd` · line 250 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.ez_sub_b_dvd (p k : ℕ) (hp : Nat.Prime p) (hodd : Odd p) (hk : 1 ≤ k) :
  ↑p ^ (k.factorization p + 1) ∣ OEIS_A280443_H1.ez k - OEIS_A280443_H1.b p k
```

- `OEIS_A280443_H1.factorial_eq_prod_Icc` · line 409 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.factorial_eq_prod_Icc (m : ℕ) : m.factorial = ∏ i ∈ Finset.Icc 1 m, i
```

- `OEIS_A280443_H1.fact_factorization_le` · line 415 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.fact_factorization_le (p : ℕ) (hp : Nat.Prime p) (hp3 : 3 ≤ p) (m : ℕ) :
  m.factorial.factorization p ≤ m / 2
```

- `OEIS_A280443_H1.isPInt_iff` · line 488 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.isPInt_iff (p : ℕ) (hp : Nat.Prime p) (x : ℚ) :
  OEIS_A280443_H1.IsPInt p x ↔ ∃ a b, 0 < b ∧ ¬p ∣ b ∧ x = ↑a / ↑b
```

- `OEIS_A280443_H1.isPInt_int'` · line 517 · verified · axioms `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.isPInt_int' (p : ℕ) (hp : Nat.Prime p) (a : ℤ) : OEIS_A280443_H1.IsPInt p ↑a
```

- `OEIS_A280443_H1.isPInt_add` · line 522 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.isPInt_add (p : ℕ) (hp : Nat.Prime p) {x y : ℚ} (hx : OEIS_A280443_H1.IsPInt p x)
  (hy : OEIS_A280443_H1.IsPInt p y) : OEIS_A280443_H1.IsPInt p (x + y)
```

- `OEIS_A280443_H1.isPInt_neg` · line 532 · verified · axioms none

```lean
OEIS_A280443_H1.isPInt_neg (p : ℕ) {x : ℚ} (hx : OEIS_A280443_H1.IsPInt p x) : OEIS_A280443_H1.IsPInt p (-x)
```

- `OEIS_A280443_H1.isPInt_sub` · line 536 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.isPInt_sub (p : ℕ) (hp : Nat.Prime p) {x y : ℚ} (hx : OEIS_A280443_H1.IsPInt p x)
  (hy : OEIS_A280443_H1.IsPInt p y) : OEIS_A280443_H1.IsPInt p (x - y)
```

- `OEIS_A280443_H1.isPInt_mul` · line 542 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.isPInt_mul (p : ℕ) (hp : Nat.Prime p) {x y : ℚ} (hx : OEIS_A280443_H1.IsPInt p x)
  (hy : OEIS_A280443_H1.IsPInt p y) : OEIS_A280443_H1.IsPInt p (x * y)
```

- `OEIS_A280443_H1.isPMulPInt_isPInt` · line 556 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.isPMulPInt_isPInt (p : ℕ) (hp : Nat.Prime p) {x : ℚ} (hx : OEIS_A280443_H1.IsPMulPInt p x) :
  OEIS_A280443_H1.IsPInt p x
```

- `OEIS_A280443_H1.isPMulPInt_zero` · line 562 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.isPMulPInt_zero (p : ℕ) (hp : Nat.Prime p) : OEIS_A280443_H1.IsPMulPInt p 0
```

- `OEIS_A280443_H1.isPMulPInt_add` · line 566 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.isPMulPInt_add (p : ℕ) (hp : Nat.Prime p) {x y : ℚ} (hx : OEIS_A280443_H1.IsPMulPInt p x)
  (hy : OEIS_A280443_H1.IsPMulPInt p y) : OEIS_A280443_H1.IsPMulPInt p (x + y)
```

- `OEIS_A280443_H1.isPMulPInt_mul_left` · line 573 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.isPMulPInt_mul_left (p : ℕ) (hp : Nat.Prime p) {a x : ℚ} (ha : OEIS_A280443_H1.IsPInt p a)
  (hx : OEIS_A280443_H1.IsPMulPInt p x) : OEIS_A280443_H1.IsPMulPInt p (a * x)
```

- `OEIS_A280443_H1.isPMulPInt_mul_right` · line 579 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.isPMulPInt_mul_right (p : ℕ) (hp : Nat.Prime p) {x a : ℚ} (hx : OEIS_A280443_H1.IsPMulPInt p x)
  (ha : OEIS_A280443_H1.IsPInt p a) : OEIS_A280443_H1.IsPMulPInt p (x * a)
```

- `OEIS_A280443_H1.isPMulPInt_pow_div_fact` · line 585 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.isPMulPInt_pow_div_fact (p m : ℕ) (hp : Nat.Prime p) (hp3 : 3 ≤ p) (hm : 1 ≤ m) :
  OEIS_A280443_H1.IsPMulPInt p (↑p ^ m / ↑m.factorial)
```

- `OEIS_A280443_H1.modX_refl.{u_1}` · line 610 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.modX_refl.{u_1} {R : Type u_1} [Semiring R] (N : ℕ) (f : Polynomial R) : OEIS_A280443_H1.ModX N f f
```

- `OEIS_A280443_H1.modX_symm.{u_1}` · line 614 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.modX_symm.{u_1} {R : Type u_1} [Semiring R] {N : ℕ} {f g : Polynomial R}
  (h : OEIS_A280443_H1.ModX N f g) : OEIS_A280443_H1.ModX N g f
```

- `OEIS_A280443_H1.modX_trans.{u_1}` · line 619 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.modX_trans.{u_1} {R : Type u_1} [Semiring R] {N : ℕ} {f g h : Polynomial R}
  (h1 : OEIS_A280443_H1.ModX N f g) (h2 : OEIS_A280443_H1.ModX N g h) : OEIS_A280443_H1.ModX N f h
```

- `OEIS_A280443_H1.modX_add.{u_1}` · line 624 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.modX_add.{u_1} {R : Type u_1} [Semiring R] {N : ℕ} {f1 f2 g1 g2 : Polynomial R}
  (h1 : OEIS_A280443_H1.ModX N f1 g1) (h2 : OEIS_A280443_H1.ModX N f2 g2) : OEIS_A280443_H1.ModX N (f1 + f2) (g1 + g2)
```

- `OEIS_A280443_H1.coeff_mul_range.{u_1}` · line 630 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.coeff_mul_range.{u_1} {R : Type u_1} [Semiring R] (f g : Polynomial R) (d : ℕ) :
  (f * g).coeff d = ∑ x ∈ Finset.range (d + 1), f.coeff x * g.coeff (d - x)
```

- `OEIS_A280443_H1.modX_mul.{u_1}` · line 635 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.modX_mul.{u_1} {R : Type u_1} [Semiring R] {N : ℕ} {f1 f2 g1 g2 : Polynomial R}
  (h1 : OEIS_A280443_H1.ModX N f1 g1) (h2 : OEIS_A280443_H1.ModX N f2 g2) : OEIS_A280443_H1.ModX N (f1 * f2) (g1 * g2)
```

- `OEIS_A280443_H1.modX_sum.{u_1,` · line 644 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.modX_sum.{u_1, u_2} {R : Type u_1} {ι : Type u_2} [Semiring R] (N : ℕ) (s : Finset ι)
  (f g : ι → Polynomial R) (h : ∀ i ∈ s, OEIS_A280443_H1.ModX N (f i) (g i)) :
  OEIS_A280443_H1.ModX N (∑ i ∈ s, f i) (∑ i ∈ s, g i)
```

- `OEIS_A280443_H1.X_mul_deriv_prod.{u_1,` · line 652 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.X_mul_deriv_prod.{u_1, u_2} {R : Type u_1} {ι : Type u_2} [CommRing R] [DecidableEq ι] (s : Finset ι)
  (f : ι → Polynomial R) :
  Polynomial.X * Polynomial.derivative (∏ i ∈ s, f i) =
    ∑ i ∈ s, Polynomial.X * Polynomial.derivative (f i) * ∏ j ∈ s.erase i, f j
```

- `OEIS_A280443_H1.deriv_prod_modX.{u_1,` · line 670 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.deriv_prod_modX.{u_1, u_2} {R : Type u_1} {ι : Type u_2} [CommRing R] [DecidableEq ι] (N : ℕ)
  (s : Finset ι) (f a : ι → Polynomial R)
  (ha : ∀ i ∈ s, OEIS_A280443_H1.ModX N (Polynomial.X * Polynomial.derivative (f i)) (a i * f i)) :
  OEIS_A280443_H1.ModX N (Polynomial.X * Polynomial.derivative (∏ i ∈ s, f i)) ((∑ i ∈ s, a i) * ∏ i ∈ s, f i)
```

- `OEIS_A280443_H1.G_coeff_zero` · line 695 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.G_coeff_zero (N j : ℕ) : (OEIS_A280443_H1.G N j).coeff 0 = 1
```

- `OEIS_A280443_H1.U_coeff_zero` · line 705 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.U_coeff_zero (p N : ℕ) : (OEIS_A280443_H1.U p N).coeff 0 = 1
```

- `OEIS_A280443_H1.G_deriv_modX` · line 714 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.G_deriv_modX (N j : ℕ) :
  OEIS_A280443_H1.ModX N (Polynomial.X * Polynomial.derivative (OEIS_A280443_H1.G N j))
    ((∑ k ∈ Finset.Icc 1 N, Polynomial.C ((-1) ^ (j + k) * ((2 * ↑j + 1) ^ 2) ^ k) * Polynomial.X ^ k) *
      OEIS_A280443_H1.G N j)
```

- `OEIS_A280443_H1.U_deriv_modX` · line 839 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.U_deriv_modX (p N : ℕ) :
  OEIS_A280443_H1.ModX N (Polynomial.X * Polynomial.derivative (OEIS_A280443_H1.U p N))
    ((∑ k ∈ Finset.Icc 1 N, Polynomial.C ((-1) ^ k * OEIS_A280443_H1.bh p k) * Polynomial.X ^ k) *
      OEIS_A280443_H1.U p N)
```

- `OEIS_A280443_H1.isPMulPInt_wQ` · line 869 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.isPMulPInt_wQ (p k : ℕ) (hp : Nat.Prime p) (hodd : Odd p) (hk : 1 ≤ k) :
  OEIS_A280443_H1.IsPMulPInt p (OEIS_A280443_H1.wQ p k)
```

- `OEIS_A280443_H1.ePoly_coeff_zero` · line 903 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.ePoly_coeff_zero (p N k : ℕ) (hk : 1 ≤ k) : (OEIS_A280443_H1.EPoly p N k).coeff 0 = 1
```

- `OEIS_A280443_H1.ePoly_isPInt` · line 913 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.ePoly_isPInt (p N k d : ℕ) (hp : Nat.Prime p) (hodd : Odd p) (hk : 1 ≤ k) :
  OEIS_A280443_H1.IsPInt p ((OEIS_A280443_H1.EPoly p N k).coeff d) ∧
    (1 ≤ d → OEIS_A280443_H1.IsPMulPInt p ((OEIS_A280443_H1.EPoly p N k).coeff d))
```

- `OEIS_A280443_H1.ePoly_deriv_modX` · line 977 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.ePoly_deriv_modX (p N k : ℕ) (hk : 1 ≤ k) :
  OEIS_A280443_H1.ModX N (Polynomial.X * Polynomial.derivative (OEIS_A280443_H1.EPoly p N k))
    (Polynomial.C (OEIS_A280443_H1.wQ p k * ↑k) * Polynomial.X ^ k * OEIS_A280443_H1.EPoly p N k)
```

- `OEIS_A280443_H1.isPInt_sum.{u_1}` · line 1051 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.isPInt_sum.{u_1} {ι : Type u_1} (p : ℕ) (hp : Nat.Prime p) (s : Finset ι) (f : ι → ℚ)
  (hf : ∀ i ∈ s, OEIS_A280443_H1.IsPInt p (f i)) : OEIS_A280443_H1.IsPInt p (∑ i ∈ s, f i)
```

- `OEIS_A280443_H1.isPMulPInt_sum.{u_1}` · line 1062 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.isPMulPInt_sum.{u_1} {ι : Type u_1} (p : ℕ) (hp : Nat.Prime p) (s : Finset ι) (f : ι → ℚ)
  (hf : ∀ i ∈ s, OEIS_A280443_H1.IsPMulPInt p (f i)) : OEIS_A280443_H1.IsPMulPInt p (∑ i ∈ s, f i)
```

- `OEIS_A280443_H1.prod_ePoly_props` · line 1073 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.prod_ePoly_props (p N : ℕ) (hp : Nat.Prime p) (hodd : Odd p) (s : Finset ℕ) :
  (∀ k ∈ s, 1 ≤ k) →
    (∏ k ∈ s, OEIS_A280443_H1.EPoly p N k).coeff 0 = 1 ∧
      ∀ (d : ℕ),
        OEIS_A280443_H1.IsPInt p ((∏ k ∈ s, OEIS_A280443_H1.EPoly p N k).coeff d) ∧
          (1 ≤ d → OEIS_A280443_H1.IsPMulPInt p ((∏ k ∈ s, OEIS_A280443_H1.EPoly p N k).coeff d))
```

- `OEIS_A280443_H1.hPoly_coeff_zero` · line 1113 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.hPoly_coeff_zero (p N : ℕ) (hp : Nat.Prime p) (hodd : Odd p) : (OEIS_A280443_H1.HPoly p N).coeff 0 = 1
```

- `OEIS_A280443_H1.hPoly_props` · line 1118 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.hPoly_props (p N d : ℕ) (hp : Nat.Prime p) (hodd : Odd p) :
  OEIS_A280443_H1.IsPInt p ((OEIS_A280443_H1.HPoly p N).coeff d) ∧
    (1 ≤ d → OEIS_A280443_H1.IsPMulPInt p ((OEIS_A280443_H1.HPoly p N).coeff d))
```

- `OEIS_A280443_H1.hPoly_deriv_modX` · line 1123 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.hPoly_deriv_modX (p N : ℕ) :
  OEIS_A280443_H1.ModX N (Polynomial.X * Polynomial.derivative (OEIS_A280443_H1.HPoly p N))
    ((∑ k ∈ Finset.Icc 1 N, Polynomial.C (OEIS_A280443_H1.wQ p k * ↑k) * Polynomial.X ^ k) * OEIS_A280443_H1.HPoly p N)
```

- `OEIS_A280443_H1.U_map_deriv_modX` · line 1132 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.U_map_deriv_modX (p N : ℕ) :
  OEIS_A280443_H1.ModX N
    (Polynomial.X * Polynomial.derivative (Polynomial.map (Int.castRingHom ℚ) (OEIS_A280443_H1.U p N)))
    ((∑ k ∈ Finset.Icc 1 N, Polynomial.C ((-1) ^ k * ↑(OEIS_A280443_H1.bh p k)) * Polynomial.X ^ k) *
      Polynomial.map (Int.castRingHom ℚ) (OEIS_A280443_H1.U p N))
```

- `OEIS_A280443_H1.UH_deriv_modX` · line 1151 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.UH_deriv_modX (p N : ℕ) :
  OEIS_A280443_H1.ModX N
    (Polynomial.X *
      Polynomial.derivative (Polynomial.map (Int.castRingHom ℚ) (OEIS_A280443_H1.U p N) * OEIS_A280443_H1.HPoly p N))
    ((∑ k ∈ Finset.Icc 1 N, Polynomial.C ((-1) ^ k * ↑(OEIS_A280443_H1.ez k) / 2) * Polynomial.X ^ k) *
      (Polynomial.map (Int.castRingHom ℚ) (OEIS_A280443_H1.U p N) * OEIS_A280443_H1.HPoly p N))
```

- `OEIS_A280443_H1.UH_coeff_eq_c` · line 1191 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.UH_coeff_eq_c (E c : ℕ → ℚ) (hE0 : E 0 = 1)
  (hE : ∀ (n : ℕ), 1 ≤ n → ∑ k ∈ Finset.range (n + 1), ↑((2 * n).choose (2 * k)) * E k = 0) (hc0 : c 0 = 1)
  (hc : ∀ (n : ℕ), 1 ≤ n → ↑n * c n = ∑ k ∈ Finset.Icc 1 n, ↑k * ((-1) ^ k * E k / (2 * ↑k)) * c (n - k)) (p N : ℕ)
  (hp : Nat.Prime p) (hodd : Odd p) (j : ℕ) :
  j ≤ N → (Polynomial.map (Int.castRingHom ℚ) (OEIS_A280443_H1.U p N) * OEIS_A280443_H1.HPoly p N).coeff j = c j
```

- `OEIS_A280443_H1.c_sub_U_isPMulPInt` · line 1255 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.c_sub_U_isPMulPInt (E c : ℕ → ℚ) (hE0 : E 0 = 1)
  (hE : ∀ (n : ℕ), 1 ≤ n → ∑ k ∈ Finset.range (n + 1), ↑((2 * n).choose (2 * k)) * E k = 0) (hc0 : c 0 = 1)
  (hc : ∀ (n : ℕ), 1 ≤ n → ↑n * c n = ∑ k ∈ Finset.Icc 1 n, ↑k * ((-1) ^ k * E k / (2 * ↑k)) * c (n - k)) (p n : ℕ)
  (hp : Nat.Prime p) (hodd : Odd p) : OEIS_A280443_H1.IsPMulPInt p (c n - ↑((OEIS_A280443_H1.U p n).coeff n))
```

- `OEIS_A280443_H1.dvd_num_iff_dvd_int` · line 1275 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.dvd_num_iff_dvd_int (p : ℕ) (hp : Nat.Prime p) (x : ℚ) (u : ℤ)
  (h : OEIS_A280443_H1.IsPMulPInt p (x - ↑u)) : ↑p ∣ x.num ↔ ↑p ∣ u
```

- `OEIS_A280443_H1.prod_X_sub_C_dvd_of_roots.{u_1}` · line 1319 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.prod_X_sub_C_dvd_of_roots.{u_1} {F : Type u_1} [Field F] (s : Finset F) (f : Polynomial F) :
  (∀ r ∈ s, f.IsRoot r) → ∏ r ∈ s, (Polynomial.X - Polynomial.C r) ∣ f
```

- `OEIS_A280443_H1.revPoly_coeff.{u_1}` · line 1346 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.revPoly_coeff.{u_1} {R : Type u_1} [Semiring R] (m : ℕ) (f : Polynomial R) (d : ℕ) :
  (OEIS_A280443_H1.revPoly m f).coeff d = if d ≤ m then f.coeff (m - d) else 0
```

- `OEIS_A280443_H1.revPoly_mul.{u_1}` · line 1361 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.revPoly_mul.{u_1} {R : Type u_1} [CommRing R] (a b : ℕ) (f g : Polynomial R)
  (hf : ∀ (i : ℕ), a < i → f.coeff i = 0) (hg : ∀ (j : ℕ), b < j → g.coeff j = 0) :
  OEIS_A280443_H1.revPoly (a + b) (f * g) = OEIS_A280443_H1.revPoly a f * OEIS_A280443_H1.revPoly b g
```

- `OEIS_A280443_H1.prod_one_add_X_eq` · line 1428 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.prod_one_add_X_eq (p : ℕ) (hp : Nat.Prime p) (hodd : Odd p) :
  have t := (p - 1) / 2;
  ∏ j ∈ Finset.range t, (1 + Polynomial.C (↑(2 * j + 1) ^ 2) * Polynomial.X) =
    1 - Polynomial.C ((-1) ^ t) * Polynomial.X ^ t
```

- `OEIS_A280443_H1.U_mod_p_coeff` · line 1562 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.U_mod_p_coeff (p n : ℕ) (hp : Nat.Prime p) (hodd : Odd p) :
  have t := (p - 1) / 2;
  have Q := ∏ j ∈ Finset.range t with j % 2 = 1, (1 + Polynomial.C (↑(2 * j + 1) ^ 2) * Polynomial.X) ^ 2;
  ↑((OEIS_A280443_H1.U p n).coeff n) = ∑ i ∈ Finset.range (n / t + 1), ((-1) ^ t) ^ i * Q.coeff (n - i * t)
```

- `A280443.mod_characterization` · line 1778 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A280443.mod_characterization : OMA.R_oeis_a280443_R1.H1
```

- `A280443.ratio_eq_gcd` · line 1791 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A280443.ratio_eq_gcd (x : ℚ) (m : ℕ) (hm : 0 < m) (hx : x.num ≠ 0) : A280443.ratio x m = ↑(x.num.natAbs.gcd m)
```

- `A280443.ratio_ne_one_of_num_zero` · line 1814 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A280443.ratio_ne_one_of_num_zero (x : ℚ) (m : ℕ) (hx : x.num = 0) : A280443.ratio x m ≠ 1
```

- `A280443.ratio_eq_one_iff` · line 1817 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A280443.ratio_eq_one_iff (x : ℚ) (m : ℕ) (hm : 0 < m) : A280443.ratio x m = 1 ↔ x.num ≠ 0 ∧ x.num.natAbs.Coprime m
```

- `A280443.ratio_factorial_ne_one_iff` · line 1824 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A280443.ratio_factorial_ne_one_iff (x : ℚ) (m : ℕ) (hx : x.num ≠ 0) :
  A280443.ratio x m.factorial ≠ 1 ↔ ∃ p, Nat.Prime p ∧ p ≤ m ∧ ↑p ∣ x.num
```

- `A280443.geomCoeff_step` · line 1843 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A280443.geomCoeff_step.{u_1} {R : Type u_1} [CommRing R] (t : ℕ) (ht : 0 < t) (α : R) (Q : Polynomial R) (n : ℕ) :
  A280443.geomCoeff t α Q (n + t) = Q.coeff (n + t) + α * A280443.geomCoeff t α Q n
```

- `A280443.geomCoeff_period` · line 1858 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A280443.geomCoeff_period.{u_1} {R : Type u_1} [CommRing R] (t : ℕ) (ht : 0 < t) (α : R) (Q : Polynomial R)
  (hQ : Q.natDegree ≤ t) (n : ℕ) (hn : 1 ≤ n) : A280443.geomCoeff t α Q (n + t) = α * A280443.geomCoeff t α Q n
```

- `A280443.geomCoeff_one_add_mul` · line 1863 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A280443.geomCoeff_one_add_mul.{u_1} {R : Type u_1} [CommRing R] (t : ℕ) (ht : 0 < t) (α : R) (Q : Polynomial R)
  (hQ : Q.natDegree ≤ t) (k : ℕ) : A280443.geomCoeff t α Q (1 + k * t) = α ^ k * A280443.geomCoeff t α Q 1
```

- `A280443.geomCoeff_add_mul` · line 1873 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A280443.geomCoeff_add_mul.{u_1} {R : Type u_1} [CommRing R] (t : ℕ) (ht : 0 < t) (α : R) (Q : Polynomial R)
  (hQ : Q.natDegree ≤ t) (n : ℕ) (hn : 1 ≤ n) (k : ℕ) :
  A280443.geomCoeff t α Q (n + k * t) = α ^ k * A280443.geomCoeff t α Q n
```

- `A280443.odd_filter_card` · line 1883 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A280443.odd_filter_card (t : ℕ) : {j ∈ Finset.range t | j % 2 = 1}.card = t / 2
```

- `A280443.Q_degree` · line 1895 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A280443.Q_degree (p t : ℕ) :
  (∏ j ∈ Finset.range t with j % 2 = 1, (1 + Polynomial.C (↑(2 * j + 1) ^ 2) * Polynomial.X) ^ 2).natDegree ≤ t
```

- `A280443.scaledInteger_zero` · line 1921 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A280443.scaledInteger_zero : A280443.scaledInteger 0 = 1
```

- `A280443.scaledInteger_succ` · line 1923 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A280443.scaledInteger_succ (n : ℕ) :
  A280443.scaledInteger (n + 1) =
    ∑ k ∈ Finset.range (n + 1),
      ↑(n.descFactorial k) * 2 ^ k * (-1) ^ (k + 1) * OEIS_A280443_H1.ez (k + 1) * A280443.scaledInteger (n - k)
```

- `A280443.ez_one` · line 1929 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A280443.ez_one : OEIS_A280443_H1.ez 1 = -1
```

- `A280443.scaledInteger_odd` · line 1931 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A280443.scaledInteger_odd (n : ℕ) : Odd (A280443.scaledInteger n)
```

- `A280443.c_recurrence` · line 1956 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A280443.c_recurrence (E c : ℕ → ℚ)
  (hc : ∀ (n : ℕ), 1 ≤ n → ↑n * c n = ∑ k ∈ Finset.Icc 1 n, ↑k * ((-1) ^ k * E k / (2 * ↑k)) * c (n - k)) (n : ℕ) :
  2 * (↑n + 1) * c (n + 1) = ∑ k ∈ Finset.range (n + 1), (-1) ^ (k + 1) * E (k + 1) * c (n - k)
```

- `A280443.scaledInteger_eq` · line 1977 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A280443.scaledInteger_eq (E c : ℕ → ℚ) (hE0 : E 0 = 1)
  (hE : ∀ (n : ℕ), 1 ≤ n → ∑ k ∈ Finset.range (n + 1), ↑((2 * n).choose (2 * k)) * E k = 0) (hc0 : c 0 = 1)
  (hc : ∀ (n : ℕ), 1 ≤ n → ↑n * c n = ∑ k ∈ Finset.Icc 1 n, ↑k * ((-1) ^ k * E k / (2 * ↑k)) * c (n - k)) (n : ℕ) :
  ↑(A280443.scaledInteger n) = 2 ^ n * ↑n.factorial * c n
```

- `A280443.numerator_odd` · line 2006 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A280443.numerator_odd (E c : ℕ → ℚ) (hE0 : E 0 = 1)
  (hE : ∀ (n : ℕ), 1 ≤ n → ∑ k ∈ Finset.range (n + 1), ↑((2 * n).choose (2 * k)) * E k = 0) (hc0 : c 0 = 1)
  (hc : ∀ (n : ℕ), 1 ≤ n → ↑n * c n = ∑ k ∈ Finset.Icc 1 n, ↑k * ((-1) ^ k * E k / (2 * ↑k)) * c (n - k)) (n : ℕ) :
  Odd (c n).num
```

- `A280443.numerator_ne_zero` · line 2019 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A280443.numerator_ne_zero (E c : ℕ → ℚ) (hE0 : E 0 = 1)
  (hE : ∀ (n : ℕ), 1 ≤ n → ∑ k ∈ Finset.range (n + 1), ↑((2 * n).choose (2 * k)) * E k = 0) (hc0 : c 0 = 1)
  (hc : ∀ (n : ℕ), 1 ≤ n → ↑n * c n = ∑ k ∈ Finset.Icc 1 n, ↑k * ((-1) ^ k * E k / (2 * ↑k)) * c (n - k)) (n : ℕ) :
  (c n).num ≠ 0
```

- `A280443.c_one` · line 2039 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A280443.c_one (E c : ℕ → ℚ) (hE0 : E 0 = 1)
  (hE : ∀ (n : ℕ), 1 ≤ n → ∑ k ∈ Finset.range (n + 1), ↑((2 * n).choose (2 * k)) * E k = 0) (hc0 : c 0 = 1)
  (hc : ∀ (n : ℕ), 1 ≤ n → ↑n * c n = ∑ k ∈ Finset.Icc 1 n, ↑k * ((-1) ^ k * E k / (2 * ↑k)) * c (n - k)) : c 1 = 1 / 2
```

- `A280443.c_two` · line 2046 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A280443.c_two (E c : ℕ → ℚ) (hE0 : E 0 = 1)
  (hE : ∀ (n : ℕ), 1 ≤ n → ∑ k ∈ Finset.range (n + 1), ↑((2 * n).choose (2 * k)) * E k = 0) (hc0 : c 0 = 1)
  (hc : ∀ (n : ℕ), 1 ≤ n → ↑n * c n = ∑ k ∈ Finset.Icc 1 n, ↑k * ((-1) ^ k * E k / (2 * ↑k)) * c (n - k)) : c 2 = 11 / 8
```

- `A280443.prime_dvd_numerator_periodic` · line 2056 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A280443.prime_dvd_numerator_periodic (E c : ℕ → ℚ) (hE0 : E 0 = 1)
  (hE : ∀ (n : ℕ), 1 ≤ n → ∑ k ∈ Finset.range (n + 1), ↑((2 * n).choose (2 * k)) * E k = 0) (hc0 : c 0 = 1)
  (hc : ∀ (n : ℕ), 1 ≤ n → ↑n * c n = ∑ k ∈ Finset.Icc 1 n, ↑k * ((-1) ^ k * E k / (2 * ↑k)) * c (n - k)) (p : ℕ)
  (hp : Nat.Prime p) (ho : Odd p) (n : ℕ) (hn : 1 ≤ n) (k : ℕ) : ↑p ∣ (c (n + k * ((p - 1) / 2))).num ↔ ↑p ∣ (c n).num
```

- `A280443.prime_avoids_one_progression` · line 2076 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A280443.prime_avoids_one_progression (E c : ℕ → ℚ) (hE0 : E 0 = 1)
  (hE : ∀ (n : ℕ), 1 ≤ n → ∑ k ∈ Finset.range (n + 1), ↑((2 * n).choose (2 * k)) * E k = 0) (hc0 : c 0 = 1)
  (hc : ∀ (n : ℕ), 1 ≤ n → ↑n * c n = ∑ k ∈ Finset.Icc 1 n, ↑k * ((-1) ^ k * E k / (2 * ↑k)) * c (n - k)) (p : ℕ)
  (hp : Nat.Prime p) (ho : Odd p) (k : ℕ) : ¬↑p ∣ (c (1 + k * ((p - 1) / 2))).num
```

- `A280443.avoids_finite_odd_primes` · line 2098 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A280443.avoids_finite_odd_primes (E c : ℕ → ℚ) (hE0 : E 0 = 1)
  (hE : ∀ (n : ℕ), 1 ≤ n → ∑ k ∈ Finset.range (n + 1), ↑((2 * n).choose (2 * k)) * E k = 0) (hc0 : c 0 = 1)
  (hc : ∀ (n : ℕ), 1 ≤ n → ↑n * c n = ∑ k ∈ Finset.Icc 1 n, ↑k * ((-1) ^ k * E k / (2 * ↑k)) * c (n - k)) (P : Finset ℕ)
  (hP : ∀ p ∈ P, Nat.Prime p ∧ Odd p) (B : ℕ) : ∃ n, B ≤ n ∧ ∀ p ∈ P, ¬↑p ∣ (c n).num
```

- `A280443.avoids_finite_primes` · line 2118 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A280443.avoids_finite_primes (E c : ℕ → ℚ) (hE0 : E 0 = 1)
  (hE : ∀ (n : ℕ), 1 ≤ n → ∑ k ∈ Finset.range (n + 1), ↑((2 * n).choose (2 * k)) * E k = 0) (hc0 : c 0 = 1)
  (hc : ∀ (n : ℕ), 1 ≤ n → ↑n * c n = ∑ k ∈ Finset.Icc 1 n, ↑k * ((-1) ^ k * E k / (2 * ↑k)) * c (n - k)) (P : Finset ℕ)
  (hP : ∀ p ∈ P, Nat.Prime p) (B : ℕ) : ∃ n, B ≤ n ∧ ∀ p ∈ P, ¬↑p ∣ (c n).num
```

- `A280443.ratio_ne_one_iff_odd_prime` · line 2134 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A280443.ratio_ne_one_iff_odd_prime (E c : ℕ → ℚ) (hE0 : E 0 = 1)
  (hE : ∀ (n : ℕ), 1 ≤ n → ∑ k ∈ Finset.range (n + 1), ↑((2 * n).choose (2 * k)) * E k = 0) (hc0 : c 0 = 1)
  (hc : ∀ (n : ℕ), 1 ≤ n → ↑n * c n = ∑ k ∈ Finset.Icc 1 n, ↑k * ((-1) ^ k * E k / (2 * ↑k)) * c (n - k)) (n : ℕ) :
  A280443.ratio (c n) (2 * n).factorial ≠ 1 ↔ ∃ p, Nat.Prime p ∧ Odd p ∧ p ≤ 2 * n ∧ ↑p ∣ (c n).num
```

- `A280443.ratio_eq_gcd_coeff` · line 2150 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A280443.ratio_eq_gcd_coeff (E c : ℕ → ℚ) (hE0 : E 0 = 1)
  (hE : ∀ (n : ℕ), 1 ≤ n → ∑ k ∈ Finset.range (n + 1), ↑((2 * n).choose (2 * k)) * E k = 0) (hc0 : c 0 = 1)
  (hc : ∀ (n : ℕ), 1 ≤ n → ↑n * c n = ∑ k ∈ Finset.Icc 1 n, ↑k * ((-1) ^ k * E k / (2 * ↑k)) * c (n - k)) (n : ℕ) :
  A280443.ratio (c n) (2 * n).factorial = ↑((c n).num.natAbs.gcd (2 * n).factorial)
```

- `A280443.tail_iff_polynomial_cover` · line 2154 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A280443.tail_iff_polynomial_cover (E c : ℕ → ℚ) (hE0 : E 0 = 1)
  (hE : ∀ (n : ℕ), 1 ≤ n → ∑ k ∈ Finset.range (n + 1), ↑((2 * n).choose (2 * k)) * E k = 0) (hc0 : c 0 = 1)
  (hc : ∀ (n : ℕ), 1 ≤ n → ↑n * c n = ∑ k ∈ Finset.Icc 1 n, ↑k * ((-1) ^ k * E k / (2 * ↑k)) * c (n - k)) :
  (∃ N, ∀ (n : ℕ), N ≤ n → A280443.ratio (c n) (2 * n).factorial ≠ 1) ↔
    ∃ N,
      ∀ (n : ℕ),
        N ≤ n →
          ∃ p,
            Nat.Prime p ∧
              Odd p ∧
                p ≤ 2 * n ∧
                  have t := (p - 1) / 2;
                  have Q :=
                    ∏ j ∈ Finset.range t with j % 2 = 1, (1 + Polynomial.C (↑(2 * j + 1) ^ 2) * Polynomial.X) ^ 2;
                  A280443.geomCoeff t ((-1) ^ t) Q n = 0
```

- `A280443.progression_ne_one` · line 2181 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A280443.progression_ne_one (E c : ℕ → ℚ) (hE0 : E 0 = 1)
  (hE : ∀ (n : ℕ), 1 ≤ n → ∑ k ∈ Finset.range (n + 1), ↑((2 * n).choose (2 * k)) * E k = 0) (hc0 : c 0 = 1)
  (hc : ∀ (n : ℕ), 1 ≤ n → ↑n * c n = ∑ k ∈ Finset.Icc 1 n, ↑k * ((-1) ^ k * E k / (2 * ↑k)) * c (n - k)) (k : ℕ) :
  A280443.ratio (c (7 + 5 * k)) (2 * (7 + 5 * k)).factorial ≠ 1
```

- `A280443.arbitrarily_large_nonones` · line 2191 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A280443.arbitrarily_large_nonones (E c : ℕ → ℚ) (hE0 : E 0 = 1)
  (hE : ∀ (n : ℕ), 1 ≤ n → ∑ k ∈ Finset.range (n + 1), ↑((2 * n).choose (2 * k)) * E k = 0) (hc0 : c 0 = 1)
  (hc : ∀ (n : ℕ), 1 ≤ n → ↑n * c n = ∑ k ∈ Finset.Icc 1 n, ↑k * ((-1) ^ k * E k / (2 * ↑k)) * c (n - k)) (B : ℕ) :
  ∃ n, B ≤ n ∧ A280443.ratio (c n) (2 * n).factorial ≠ 1
```

- `A280443.first_drop` · line 2198 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A280443.first_drop (E c : ℕ → ℚ) (hE0 : E 0 = 1)
  (hE : ∀ (n : ℕ), 1 ≤ n → ∑ k ∈ Finset.range (n + 1), ↑((2 * n).choose (2 * k)) * E k = 0) (hc0 : c 0 = 1)
  (hc : ∀ (n : ℕ), 1 ≤ n → ↑n * c n = ∑ k ∈ Finset.Icc 1 n, ↑k * ((-1) ^ k * E k / (2 * ↑k)) * c (n - k)) :
  A280443.ratio (c 7) (2 * 7).factorial = 11 ∧ A280443.ratio (c 8) (2 * 8).factorial = 1
```

### [`Salvage.lean`](lean/Salvage.lean)

**verified.**

- `OEIS_A280443_H1.ez_zero` · line 14 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.ez_zero : OEIS_A280443_H1.ez 0 = 1
```

- `OEIS_A280443_H1.ez_succ` · line 19 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.ez_succ (n : ℕ) :
  OEIS_A280443_H1.ez (n + 1) = -∑ k ∈ Finset.range (n + 1), ↑((2 * (n + 1)).choose (2 * k)) * OEIS_A280443_H1.ez k
```

- `OEIS_A280443_H1.E_eq_ez` · line 24 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.E_eq_ez (E : ℕ → ℚ) (hE0 : E 0 = 1)
  (hE : ∀ (n : ℕ), 1 ≤ n → ∑ k ∈ Finset.range (n + 1), ↑((2 * n).choose (2 * k)) * E k = 0) (k : ℕ) :
  E k = ↑(OEIS_A280443_H1.ez k)
```

- `OEIS_A280443_H1.even_add_sub_pow` · line 46 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.even_add_sub_pow (a : ℤ) (m : ℕ) :
  (a + 1) ^ (2 * m) + (a - 1) ^ (2 * m) = 2 * ∑ k ∈ Finset.range (m + 1), ↑((2 * m).choose (2 * k)) * a ^ (2 * k)
```

- `OEIS_A280443_H1.alt_sum_odd` · line 83 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.alt_sum_odd (k : ℕ) : ∑ j ∈ Finset.range (2 * k + 1), (-1) ^ j = 1
```

- `OEIS_A280443_H1.F_zero_of_odd` · line 94 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.F_zero_of_odd {M : ℕ} (hM : Odd M) : OEIS_A280443_H1.F M 0 = 1
```

- `OEIS_A280443_H1.F_rec` · line 99 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.F_rec {M m : ℕ} (hM : Odd M) (hm : 1 ≤ m) :
  ∑ k ∈ Finset.range (m + 1), ↑((2 * m).choose (2 * k)) * OEIS_A280443_H1.F M k = 2 ^ (2 * m - 1) * ↑M ^ (2 * m)
```

- `OEIS_A280443_H1.ez_sub_F_dvd` · line 152 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.ez_sub_F_dvd (p r : ℕ) (hodd : Odd p) (m : ℕ) :
  ↑p ^ (2 * r) ∣ OEIS_A280443_H1.ez m - OEIS_A280443_H1.F (p ^ r) m
```

- `OEIS_A280443_H1.pow_prime_pow_sub_dvd` · line 188 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.pow_prime_pow_sub_dvd (p r : ℕ) (x y : ℤ) : ↑p ∣ x - y → ↑p ^ (r + 1) ∣ x ^ p ^ r - y ^ p ^ r
```

- `OEIS_A280443_H1.le_two_mul_pow` · line 223 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.le_two_mul_pow (p r : ℕ) (hp3 : 3 ≤ p) : r + 1 ≤ 2 * p ^ r
```

- `OEIS_A280443_H1.ez_sub_b_dvd` · line 231 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.ez_sub_b_dvd (p k : ℕ) (hp : Nat.Prime p) (hodd : Odd p) (hk : 1 ≤ k) :
  ↑p ^ (k.factorization p + 1) ∣ OEIS_A280443_H1.ez k - OEIS_A280443_H1.b p k
```

- `OEIS_A280443_H1.factorial_eq_prod_Icc` · line 390 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.factorial_eq_prod_Icc (m : ℕ) : m.factorial = ∏ i ∈ Finset.Icc 1 m, i
```

- `OEIS_A280443_H1.fact_factorization_le` · line 396 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.fact_factorization_le (p : ℕ) (hp : Nat.Prime p) (hp3 : 3 ≤ p) (m : ℕ) :
  m.factorial.factorization p ≤ m / 2
```

- `OEIS_A280443_H1.isPInt_iff` · line 469 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.isPInt_iff (p : ℕ) (hp : Nat.Prime p) (x : ℚ) :
  OEIS_A280443_H1.IsPInt p x ↔ ∃ a b, 0 < b ∧ ¬p ∣ b ∧ x = ↑a / ↑b
```

- `OEIS_A280443_H1.isPInt_int'` · line 498 · verified · axioms `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.isPInt_int' (p : ℕ) (hp : Nat.Prime p) (a : ℤ) : OEIS_A280443_H1.IsPInt p ↑a
```

- `OEIS_A280443_H1.isPInt_add` · line 503 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.isPInt_add (p : ℕ) (hp : Nat.Prime p) {x y : ℚ} (hx : OEIS_A280443_H1.IsPInt p x)
  (hy : OEIS_A280443_H1.IsPInt p y) : OEIS_A280443_H1.IsPInt p (x + y)
```

- `OEIS_A280443_H1.isPInt_neg` · line 513 · verified · axioms none

```lean
OEIS_A280443_H1.isPInt_neg (p : ℕ) {x : ℚ} (hx : OEIS_A280443_H1.IsPInt p x) : OEIS_A280443_H1.IsPInt p (-x)
```

- `OEIS_A280443_H1.isPInt_sub` · line 517 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.isPInt_sub (p : ℕ) (hp : Nat.Prime p) {x y : ℚ} (hx : OEIS_A280443_H1.IsPInt p x)
  (hy : OEIS_A280443_H1.IsPInt p y) : OEIS_A280443_H1.IsPInt p (x - y)
```

- `OEIS_A280443_H1.isPInt_mul` · line 523 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.isPInt_mul (p : ℕ) (hp : Nat.Prime p) {x y : ℚ} (hx : OEIS_A280443_H1.IsPInt p x)
  (hy : OEIS_A280443_H1.IsPInt p y) : OEIS_A280443_H1.IsPInt p (x * y)
```

- `OEIS_A280443_H1.isPMulPInt_isPInt` · line 537 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.isPMulPInt_isPInt (p : ℕ) (hp : Nat.Prime p) {x : ℚ} (hx : OEIS_A280443_H1.IsPMulPInt p x) :
  OEIS_A280443_H1.IsPInt p x
```

- `OEIS_A280443_H1.isPMulPInt_zero` · line 543 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.isPMulPInt_zero (p : ℕ) (hp : Nat.Prime p) : OEIS_A280443_H1.IsPMulPInt p 0
```

- `OEIS_A280443_H1.isPMulPInt_add` · line 547 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.isPMulPInt_add (p : ℕ) (hp : Nat.Prime p) {x y : ℚ} (hx : OEIS_A280443_H1.IsPMulPInt p x)
  (hy : OEIS_A280443_H1.IsPMulPInt p y) : OEIS_A280443_H1.IsPMulPInt p (x + y)
```

- `OEIS_A280443_H1.isPMulPInt_mul_left` · line 554 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.isPMulPInt_mul_left (p : ℕ) (hp : Nat.Prime p) {a x : ℚ} (ha : OEIS_A280443_H1.IsPInt p a)
  (hx : OEIS_A280443_H1.IsPMulPInt p x) : OEIS_A280443_H1.IsPMulPInt p (a * x)
```

- `OEIS_A280443_H1.isPMulPInt_mul_right` · line 560 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.isPMulPInt_mul_right (p : ℕ) (hp : Nat.Prime p) {x a : ℚ} (hx : OEIS_A280443_H1.IsPMulPInt p x)
  (ha : OEIS_A280443_H1.IsPInt p a) : OEIS_A280443_H1.IsPMulPInt p (x * a)
```

- `OEIS_A280443_H1.isPMulPInt_pow_div_fact` · line 566 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.isPMulPInt_pow_div_fact (p m : ℕ) (hp : Nat.Prime p) (hp3 : 3 ≤ p) (hm : 1 ≤ m) :
  OEIS_A280443_H1.IsPMulPInt p (↑p ^ m / ↑m.factorial)
```

- `OEIS_A280443_H1.modX_refl.{u_1}` · line 591 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.modX_refl.{u_1} {R : Type u_1} [Semiring R] (N : ℕ) (f : Polynomial R) : OEIS_A280443_H1.ModX N f f
```

- `OEIS_A280443_H1.modX_symm.{u_1}` · line 595 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.modX_symm.{u_1} {R : Type u_1} [Semiring R] {N : ℕ} {f g : Polynomial R}
  (h : OEIS_A280443_H1.ModX N f g) : OEIS_A280443_H1.ModX N g f
```

- `OEIS_A280443_H1.modX_trans.{u_1}` · line 600 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.modX_trans.{u_1} {R : Type u_1} [Semiring R] {N : ℕ} {f g h : Polynomial R}
  (h1 : OEIS_A280443_H1.ModX N f g) (h2 : OEIS_A280443_H1.ModX N g h) : OEIS_A280443_H1.ModX N f h
```

- `OEIS_A280443_H1.modX_add.{u_1}` · line 605 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.modX_add.{u_1} {R : Type u_1} [Semiring R] {N : ℕ} {f1 f2 g1 g2 : Polynomial R}
  (h1 : OEIS_A280443_H1.ModX N f1 g1) (h2 : OEIS_A280443_H1.ModX N f2 g2) : OEIS_A280443_H1.ModX N (f1 + f2) (g1 + g2)
```

- `OEIS_A280443_H1.coeff_mul_range.{u_1}` · line 611 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.coeff_mul_range.{u_1} {R : Type u_1} [Semiring R] (f g : Polynomial R) (d : ℕ) :
  (f * g).coeff d = ∑ x ∈ Finset.range (d + 1), f.coeff x * g.coeff (d - x)
```

- `OEIS_A280443_H1.modX_mul.{u_1}` · line 616 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.modX_mul.{u_1} {R : Type u_1} [Semiring R] {N : ℕ} {f1 f2 g1 g2 : Polynomial R}
  (h1 : OEIS_A280443_H1.ModX N f1 g1) (h2 : OEIS_A280443_H1.ModX N f2 g2) : OEIS_A280443_H1.ModX N (f1 * f2) (g1 * g2)
```

- `OEIS_A280443_H1.modX_sum.{u_1,` · line 625 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.modX_sum.{u_1, u_2} {R : Type u_1} {ι : Type u_2} [Semiring R] (N : ℕ) (s : Finset ι)
  (f g : ι → Polynomial R) (h : ∀ i ∈ s, OEIS_A280443_H1.ModX N (f i) (g i)) :
  OEIS_A280443_H1.ModX N (∑ i ∈ s, f i) (∑ i ∈ s, g i)
```

- `OEIS_A280443_H1.X_mul_deriv_prod.{u_1,` · line 633 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.X_mul_deriv_prod.{u_1, u_2} {R : Type u_1} {ι : Type u_2} [CommRing R] [DecidableEq ι] (s : Finset ι)
  (f : ι → Polynomial R) :
  Polynomial.X * Polynomial.derivative (∏ i ∈ s, f i) =
    ∑ i ∈ s, Polynomial.X * Polynomial.derivative (f i) * ∏ j ∈ s.erase i, f j
```

- `OEIS_A280443_H1.deriv_prod_modX.{u_1,` · line 651 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.deriv_prod_modX.{u_1, u_2} {R : Type u_1} {ι : Type u_2} [CommRing R] [DecidableEq ι] (N : ℕ)
  (s : Finset ι) (f a : ι → Polynomial R)
  (ha : ∀ i ∈ s, OEIS_A280443_H1.ModX N (Polynomial.X * Polynomial.derivative (f i)) (a i * f i)) :
  OEIS_A280443_H1.ModX N (Polynomial.X * Polynomial.derivative (∏ i ∈ s, f i)) ((∑ i ∈ s, a i) * ∏ i ∈ s, f i)
```

- `OEIS_A280443_H1.G_coeff_zero` · line 676 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.G_coeff_zero (N j : ℕ) : (OEIS_A280443_H1.G N j).coeff 0 = 1
```

- `OEIS_A280443_H1.U_coeff_zero` · line 686 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.U_coeff_zero (p N : ℕ) : (OEIS_A280443_H1.U p N).coeff 0 = 1
```

- `OEIS_A280443_H1.G_deriv_modX` · line 695 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.G_deriv_modX (N j : ℕ) :
  OEIS_A280443_H1.ModX N (Polynomial.X * Polynomial.derivative (OEIS_A280443_H1.G N j))
    ((∑ k ∈ Finset.Icc 1 N, Polynomial.C ((-1) ^ (j + k) * ((2 * ↑j + 1) ^ 2) ^ k) * Polynomial.X ^ k) *
      OEIS_A280443_H1.G N j)
```

- `OEIS_A280443_H1.U_deriv_modX` · line 820 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.U_deriv_modX (p N : ℕ) :
  OEIS_A280443_H1.ModX N (Polynomial.X * Polynomial.derivative (OEIS_A280443_H1.U p N))
    ((∑ k ∈ Finset.Icc 1 N, Polynomial.C ((-1) ^ k * OEIS_A280443_H1.bh p k) * Polynomial.X ^ k) *
      OEIS_A280443_H1.U p N)
```

- `OEIS_A280443_H1.isPMulPInt_wQ` · line 850 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.isPMulPInt_wQ (p k : ℕ) (hp : Nat.Prime p) (hodd : Odd p) (hk : 1 ≤ k) :
  OEIS_A280443_H1.IsPMulPInt p (OEIS_A280443_H1.wQ p k)
```

- `OEIS_A280443_H1.ePoly_coeff_zero` · line 884 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.ePoly_coeff_zero (p N k : ℕ) (hk : 1 ≤ k) : (OEIS_A280443_H1.EPoly p N k).coeff 0 = 1
```

- `OEIS_A280443_H1.ePoly_isPInt` · line 894 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.ePoly_isPInt (p N k d : ℕ) (hp : Nat.Prime p) (hodd : Odd p) (hk : 1 ≤ k) :
  OEIS_A280443_H1.IsPInt p ((OEIS_A280443_H1.EPoly p N k).coeff d) ∧
    (1 ≤ d → OEIS_A280443_H1.IsPMulPInt p ((OEIS_A280443_H1.EPoly p N k).coeff d))
```

- `OEIS_A280443_H1.ePoly_deriv_modX` · line 958 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.ePoly_deriv_modX (p N k : ℕ) (hk : 1 ≤ k) :
  OEIS_A280443_H1.ModX N (Polynomial.X * Polynomial.derivative (OEIS_A280443_H1.EPoly p N k))
    (Polynomial.C (OEIS_A280443_H1.wQ p k * ↑k) * Polynomial.X ^ k * OEIS_A280443_H1.EPoly p N k)
```

- `OEIS_A280443_H1.isPInt_sum.{u_1}` · line 1032 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.isPInt_sum.{u_1} {ι : Type u_1} (p : ℕ) (hp : Nat.Prime p) (s : Finset ι) (f : ι → ℚ)
  (hf : ∀ i ∈ s, OEIS_A280443_H1.IsPInt p (f i)) : OEIS_A280443_H1.IsPInt p (∑ i ∈ s, f i)
```

- `OEIS_A280443_H1.isPMulPInt_sum.{u_1}` · line 1043 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.isPMulPInt_sum.{u_1} {ι : Type u_1} (p : ℕ) (hp : Nat.Prime p) (s : Finset ι) (f : ι → ℚ)
  (hf : ∀ i ∈ s, OEIS_A280443_H1.IsPMulPInt p (f i)) : OEIS_A280443_H1.IsPMulPInt p (∑ i ∈ s, f i)
```

- `OEIS_A280443_H1.prod_ePoly_props` · line 1054 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.prod_ePoly_props (p N : ℕ) (hp : Nat.Prime p) (hodd : Odd p) (s : Finset ℕ) :
  (∀ k ∈ s, 1 ≤ k) →
    (∏ k ∈ s, OEIS_A280443_H1.EPoly p N k).coeff 0 = 1 ∧
      ∀ (d : ℕ),
        OEIS_A280443_H1.IsPInt p ((∏ k ∈ s, OEIS_A280443_H1.EPoly p N k).coeff d) ∧
          (1 ≤ d → OEIS_A280443_H1.IsPMulPInt p ((∏ k ∈ s, OEIS_A280443_H1.EPoly p N k).coeff d))
```

- `OEIS_A280443_H1.hPoly_coeff_zero` · line 1094 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.hPoly_coeff_zero (p N : ℕ) (hp : Nat.Prime p) (hodd : Odd p) : (OEIS_A280443_H1.HPoly p N).coeff 0 = 1
```

- `OEIS_A280443_H1.hPoly_props` · line 1099 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.hPoly_props (p N d : ℕ) (hp : Nat.Prime p) (hodd : Odd p) :
  OEIS_A280443_H1.IsPInt p ((OEIS_A280443_H1.HPoly p N).coeff d) ∧
    (1 ≤ d → OEIS_A280443_H1.IsPMulPInt p ((OEIS_A280443_H1.HPoly p N).coeff d))
```

- `OEIS_A280443_H1.hPoly_deriv_modX` · line 1104 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.hPoly_deriv_modX (p N : ℕ) :
  OEIS_A280443_H1.ModX N (Polynomial.X * Polynomial.derivative (OEIS_A280443_H1.HPoly p N))
    ((∑ k ∈ Finset.Icc 1 N, Polynomial.C (OEIS_A280443_H1.wQ p k * ↑k) * Polynomial.X ^ k) * OEIS_A280443_H1.HPoly p N)
```

- `OEIS_A280443_H1.U_map_deriv_modX` · line 1113 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.U_map_deriv_modX (p N : ℕ) :
  OEIS_A280443_H1.ModX N
    (Polynomial.X * Polynomial.derivative (Polynomial.map (Int.castRingHom ℚ) (OEIS_A280443_H1.U p N)))
    ((∑ k ∈ Finset.Icc 1 N, Polynomial.C ((-1) ^ k * ↑(OEIS_A280443_H1.bh p k)) * Polynomial.X ^ k) *
      Polynomial.map (Int.castRingHom ℚ) (OEIS_A280443_H1.U p N))
```

- `OEIS_A280443_H1.UH_deriv_modX` · line 1132 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.UH_deriv_modX (p N : ℕ) :
  OEIS_A280443_H1.ModX N
    (Polynomial.X *
      Polynomial.derivative (Polynomial.map (Int.castRingHom ℚ) (OEIS_A280443_H1.U p N) * OEIS_A280443_H1.HPoly p N))
    ((∑ k ∈ Finset.Icc 1 N, Polynomial.C ((-1) ^ k * ↑(OEIS_A280443_H1.ez k) / 2) * Polynomial.X ^ k) *
      (Polynomial.map (Int.castRingHom ℚ) (OEIS_A280443_H1.U p N) * OEIS_A280443_H1.HPoly p N))
```

- `OEIS_A280443_H1.UH_coeff_eq_c` · line 1172 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.UH_coeff_eq_c (E c : ℕ → ℚ) (hE0 : E 0 = 1)
  (hE : ∀ (n : ℕ), 1 ≤ n → ∑ k ∈ Finset.range (n + 1), ↑((2 * n).choose (2 * k)) * E k = 0) (hc0 : c 0 = 1)
  (hc : ∀ (n : ℕ), 1 ≤ n → ↑n * c n = ∑ k ∈ Finset.Icc 1 n, ↑k * ((-1) ^ k * E k / (2 * ↑k)) * c (n - k)) (p N : ℕ)
  (hp : Nat.Prime p) (hodd : Odd p) (j : ℕ) :
  j ≤ N → (Polynomial.map (Int.castRingHom ℚ) (OEIS_A280443_H1.U p N) * OEIS_A280443_H1.HPoly p N).coeff j = c j
```

- `OEIS_A280443_H1.c_sub_U_isPMulPInt` · line 1236 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.c_sub_U_isPMulPInt (E c : ℕ → ℚ) (hE0 : E 0 = 1)
  (hE : ∀ (n : ℕ), 1 ≤ n → ∑ k ∈ Finset.range (n + 1), ↑((2 * n).choose (2 * k)) * E k = 0) (hc0 : c 0 = 1)
  (hc : ∀ (n : ℕ), 1 ≤ n → ↑n * c n = ∑ k ∈ Finset.Icc 1 n, ↑k * ((-1) ^ k * E k / (2 * ↑k)) * c (n - k)) (p n : ℕ)
  (hp : Nat.Prime p) (hodd : Odd p) : OEIS_A280443_H1.IsPMulPInt p (c n - ↑((OEIS_A280443_H1.U p n).coeff n))
```

- `OEIS_A280443_H1.dvd_num_iff_dvd_int` · line 1256 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.dvd_num_iff_dvd_int (p : ℕ) (hp : Nat.Prime p) (x : ℚ) (u : ℤ)
  (h : OEIS_A280443_H1.IsPMulPInt p (x - ↑u)) : ↑p ∣ x.num ↔ ↑p ∣ u
```

- `OEIS_A280443_H1.prod_X_sub_C_dvd_of_roots.{u_1}` · line 1300 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.prod_X_sub_C_dvd_of_roots.{u_1} {F : Type u_1} [Field F] (s : Finset F) (f : Polynomial F) :
  (∀ r ∈ s, f.IsRoot r) → ∏ r ∈ s, (Polynomial.X - Polynomial.C r) ∣ f
```

- `OEIS_A280443_H1.revPoly_coeff.{u_1}` · line 1327 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.revPoly_coeff.{u_1} {R : Type u_1} [Semiring R] (m : ℕ) (f : Polynomial R) (d : ℕ) :
  (OEIS_A280443_H1.revPoly m f).coeff d = if d ≤ m then f.coeff (m - d) else 0
```

- `OEIS_A280443_H1.revPoly_mul.{u_1}` · line 1342 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.revPoly_mul.{u_1} {R : Type u_1} [CommRing R] (a b : ℕ) (f g : Polynomial R)
  (hf : ∀ (i : ℕ), a < i → f.coeff i = 0) (hg : ∀ (j : ℕ), b < j → g.coeff j = 0) :
  OEIS_A280443_H1.revPoly (a + b) (f * g) = OEIS_A280443_H1.revPoly a f * OEIS_A280443_H1.revPoly b g
```

- `OEIS_A280443_H1.prod_one_add_X_eq` · line 1409 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.prod_one_add_X_eq (p : ℕ) (hp : Nat.Prime p) (hodd : Odd p) :
  have t := (p - 1) / 2;
  ∏ j ∈ Finset.range t, (1 + Polynomial.C (↑(2 * j + 1) ^ 2) * Polynomial.X) =
    1 - Polynomial.C ((-1) ^ t) * Polynomial.X ^ t
```

- `OEIS_A280443_H1.U_mod_p_coeff` · line 1543 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OEIS_A280443_H1.U_mod_p_coeff (p n : ℕ) (hp : Nat.Prime p) (hodd : Odd p) :
  have t := (p - 1) / 2;
  have Q := ∏ j ∈ Finset.range t with j % 2 = 1, (1 + Polynomial.C (↑(2 * j + 1) ^ 2) * Polynomial.X) ^ 2;
  ↑((OEIS_A280443_H1.U p n).coeff n) = ∑ i ∈ Finset.range (n / t + 1), ((-1) ^ t) ^ i * Q.coeff (n - i * t)
```

- `A280443.mod_characterization` · line 1759 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A280443.mod_characterization (E c : ℕ → ℚ) :
  E 0 = 1 →
    (∀ (n : ℕ), 1 ≤ n → ∑ k ∈ Finset.range (n + 1), ↑((2 * n).choose (2 * k)) * E k = 0) →
      c 0 = 1 →
        (∀ (n : ℕ), 1 ≤ n → ↑n * c n = ∑ k ∈ Finset.Icc 1 n, ↑k * ((-1) ^ k * E k / (2 * ↑k)) * c (n - k)) →
          ∀ (p n : ℕ),
            Nat.Prime p →
              Odd p →
                1 ≤ n →
                  (↑p ∣ (c n).num ↔
                    have t := (p - 1) / 2;
                    have Q :=
                      ∏ j ∈ Finset.range t with j % 2 = 1, (1 + Polynomial.C (↑(2 * j + 1) ^ 2) * Polynomial.X) ^ 2;
                    ∑ i ∈ Finset.range (n / t + 1), ((-1) ^ t) ^ i * Q.coeff (n - i * t) = 0)
```

- `A280443.ratio_eq_gcd` · line 1788 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A280443.ratio_eq_gcd (x : ℚ) (m : ℕ) (hm : 0 < m) (hx : x.num ≠ 0) : A280443.ratio x m = ↑(x.num.natAbs.gcd m)
```

- `A280443.ratio_ne_one_of_num_zero` · line 1811 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A280443.ratio_ne_one_of_num_zero (x : ℚ) (m : ℕ) (hx : x.num = 0) : A280443.ratio x m ≠ 1
```

- `A280443.ratio_eq_one_iff` · line 1814 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A280443.ratio_eq_one_iff (x : ℚ) (m : ℕ) (hm : 0 < m) : A280443.ratio x m = 1 ↔ x.num ≠ 0 ∧ x.num.natAbs.Coprime m
```

- `A280443.ratio_factorial_ne_one_iff` · line 1821 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A280443.ratio_factorial_ne_one_iff (x : ℚ) (m : ℕ) (hx : x.num ≠ 0) :
  A280443.ratio x m.factorial ≠ 1 ↔ ∃ p, Nat.Prime p ∧ p ≤ m ∧ ↑p ∣ x.num
```

- `A280443.geomCoeff_step` · line 1840 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A280443.geomCoeff_step.{u_1} {R : Type u_1} [CommRing R] (t : ℕ) (ht : 0 < t) (α : R) (Q : Polynomial R) (n : ℕ) :
  A280443.geomCoeff t α Q (n + t) = Q.coeff (n + t) + α * A280443.geomCoeff t α Q n
```

- `A280443.geomCoeff_period` · line 1855 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A280443.geomCoeff_period.{u_1} {R : Type u_1} [CommRing R] (t : ℕ) (ht : 0 < t) (α : R) (Q : Polynomial R)
  (hQ : Q.natDegree ≤ t) (n : ℕ) (hn : 1 ≤ n) : A280443.geomCoeff t α Q (n + t) = α * A280443.geomCoeff t α Q n
```

- `A280443.geomCoeff_one_add_mul` · line 1860 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A280443.geomCoeff_one_add_mul.{u_1} {R : Type u_1} [CommRing R] (t : ℕ) (ht : 0 < t) (α : R) (Q : Polynomial R)
  (hQ : Q.natDegree ≤ t) (k : ℕ) : A280443.geomCoeff t α Q (1 + k * t) = α ^ k * A280443.geomCoeff t α Q 1
```

- `A280443.geomCoeff_add_mul` · line 1870 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A280443.geomCoeff_add_mul.{u_1} {R : Type u_1} [CommRing R] (t : ℕ) (ht : 0 < t) (α : R) (Q : Polynomial R)
  (hQ : Q.natDegree ≤ t) (n : ℕ) (hn : 1 ≤ n) (k : ℕ) :
  A280443.geomCoeff t α Q (n + k * t) = α ^ k * A280443.geomCoeff t α Q n
```

- `A280443.odd_filter_card` · line 1880 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A280443.odd_filter_card (t : ℕ) : {j ∈ Finset.range t | j % 2 = 1}.card = t / 2
```

- `A280443.Q_degree` · line 1892 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A280443.Q_degree (p t : ℕ) :
  (∏ j ∈ Finset.range t with j % 2 = 1, (1 + Polynomial.C (↑(2 * j + 1) ^ 2) * Polynomial.X) ^ 2).natDegree ≤ t
```

- `A280443.scaledInteger_zero` · line 1918 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A280443.scaledInteger_zero : A280443.scaledInteger 0 = 1
```

- `A280443.scaledInteger_succ` · line 1920 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A280443.scaledInteger_succ (n : ℕ) :
  A280443.scaledInteger (n + 1) =
    ∑ k ∈ Finset.range (n + 1),
      ↑(n.descFactorial k) * 2 ^ k * (-1) ^ (k + 1) * OEIS_A280443_H1.ez (k + 1) * A280443.scaledInteger (n - k)
```

- `A280443.ez_one` · line 1926 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A280443.ez_one : OEIS_A280443_H1.ez 1 = -1
```

- `A280443.scaledInteger_odd` · line 1928 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A280443.scaledInteger_odd (n : ℕ) : Odd (A280443.scaledInteger n)
```

- `A280443.c_recurrence` · line 1953 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A280443.c_recurrence (E c : ℕ → ℚ)
  (hc : ∀ (n : ℕ), 1 ≤ n → ↑n * c n = ∑ k ∈ Finset.Icc 1 n, ↑k * ((-1) ^ k * E k / (2 * ↑k)) * c (n - k)) (n : ℕ) :
  2 * (↑n + 1) * c (n + 1) = ∑ k ∈ Finset.range (n + 1), (-1) ^ (k + 1) * E (k + 1) * c (n - k)
```

- `A280443.scaledInteger_eq` · line 1974 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A280443.scaledInteger_eq (E c : ℕ → ℚ) (hE0 : E 0 = 1)
  (hE : ∀ (n : ℕ), 1 ≤ n → ∑ k ∈ Finset.range (n + 1), ↑((2 * n).choose (2 * k)) * E k = 0) (hc0 : c 0 = 1)
  (hc : ∀ (n : ℕ), 1 ≤ n → ↑n * c n = ∑ k ∈ Finset.Icc 1 n, ↑k * ((-1) ^ k * E k / (2 * ↑k)) * c (n - k)) (n : ℕ) :
  ↑(A280443.scaledInteger n) = 2 ^ n * ↑n.factorial * c n
```

- `A280443.numerator_odd` · line 2003 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A280443.numerator_odd (E c : ℕ → ℚ) (hE0 : E 0 = 1)
  (hE : ∀ (n : ℕ), 1 ≤ n → ∑ k ∈ Finset.range (n + 1), ↑((2 * n).choose (2 * k)) * E k = 0) (hc0 : c 0 = 1)
  (hc : ∀ (n : ℕ), 1 ≤ n → ↑n * c n = ∑ k ∈ Finset.Icc 1 n, ↑k * ((-1) ^ k * E k / (2 * ↑k)) * c (n - k)) (n : ℕ) :
  Odd (c n).num
```

- `A280443.numerator_ne_zero` · line 2016 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A280443.numerator_ne_zero (E c : ℕ → ℚ) (hE0 : E 0 = 1)
  (hE : ∀ (n : ℕ), 1 ≤ n → ∑ k ∈ Finset.range (n + 1), ↑((2 * n).choose (2 * k)) * E k = 0) (hc0 : c 0 = 1)
  (hc : ∀ (n : ℕ), 1 ≤ n → ↑n * c n = ∑ k ∈ Finset.Icc 1 n, ↑k * ((-1) ^ k * E k / (2 * ↑k)) * c (n - k)) (n : ℕ) :
  (c n).num ≠ 0
```

- `A280443.c_one` · line 2036 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A280443.c_one (E c : ℕ → ℚ) (hE0 : E 0 = 1)
  (hE : ∀ (n : ℕ), 1 ≤ n → ∑ k ∈ Finset.range (n + 1), ↑((2 * n).choose (2 * k)) * E k = 0) (hc0 : c 0 = 1)
  (hc : ∀ (n : ℕ), 1 ≤ n → ↑n * c n = ∑ k ∈ Finset.Icc 1 n, ↑k * ((-1) ^ k * E k / (2 * ↑k)) * c (n - k)) : c 1 = 1 / 2
```

- `A280443.c_two` · line 2043 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A280443.c_two (E c : ℕ → ℚ) (hE0 : E 0 = 1)
  (hE : ∀ (n : ℕ), 1 ≤ n → ∑ k ∈ Finset.range (n + 1), ↑((2 * n).choose (2 * k)) * E k = 0) (hc0 : c 0 = 1)
  (hc : ∀ (n : ℕ), 1 ≤ n → ↑n * c n = ∑ k ∈ Finset.Icc 1 n, ↑k * ((-1) ^ k * E k / (2 * ↑k)) * c (n - k)) : c 2 = 11 / 8
```

- `A280443.prime_dvd_numerator_periodic` · line 2053 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A280443.prime_dvd_numerator_periodic (E c : ℕ → ℚ) (hE0 : E 0 = 1)
  (hE : ∀ (n : ℕ), 1 ≤ n → ∑ k ∈ Finset.range (n + 1), ↑((2 * n).choose (2 * k)) * E k = 0) (hc0 : c 0 = 1)
  (hc : ∀ (n : ℕ), 1 ≤ n → ↑n * c n = ∑ k ∈ Finset.Icc 1 n, ↑k * ((-1) ^ k * E k / (2 * ↑k)) * c (n - k)) (p : ℕ)
  (hp : Nat.Prime p) (ho : Odd p) (n : ℕ) (hn : 1 ≤ n) (k : ℕ) : ↑p ∣ (c (n + k * ((p - 1) / 2))).num ↔ ↑p ∣ (c n).num
```

- `A280443.prime_avoids_one_progression` · line 2073 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A280443.prime_avoids_one_progression (E c : ℕ → ℚ) (hE0 : E 0 = 1)
  (hE : ∀ (n : ℕ), 1 ≤ n → ∑ k ∈ Finset.range (n + 1), ↑((2 * n).choose (2 * k)) * E k = 0) (hc0 : c 0 = 1)
  (hc : ∀ (n : ℕ), 1 ≤ n → ↑n * c n = ∑ k ∈ Finset.Icc 1 n, ↑k * ((-1) ^ k * E k / (2 * ↑k)) * c (n - k)) (p : ℕ)
  (hp : Nat.Prime p) (ho : Odd p) (k : ℕ) : ¬↑p ∣ (c (1 + k * ((p - 1) / 2))).num
```

- `A280443.avoids_finite_odd_primes` · line 2095 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A280443.avoids_finite_odd_primes (E c : ℕ → ℚ) (hE0 : E 0 = 1)
  (hE : ∀ (n : ℕ), 1 ≤ n → ∑ k ∈ Finset.range (n + 1), ↑((2 * n).choose (2 * k)) * E k = 0) (hc0 : c 0 = 1)
  (hc : ∀ (n : ℕ), 1 ≤ n → ↑n * c n = ∑ k ∈ Finset.Icc 1 n, ↑k * ((-1) ^ k * E k / (2 * ↑k)) * c (n - k)) (P : Finset ℕ)
  (hP : ∀ p ∈ P, Nat.Prime p ∧ Odd p) (B : ℕ) : ∃ n, B ≤ n ∧ ∀ p ∈ P, ¬↑p ∣ (c n).num
```

- `A280443.avoids_finite_primes` · line 2115 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A280443.avoids_finite_primes (E c : ℕ → ℚ) (hE0 : E 0 = 1)
  (hE : ∀ (n : ℕ), 1 ≤ n → ∑ k ∈ Finset.range (n + 1), ↑((2 * n).choose (2 * k)) * E k = 0) (hc0 : c 0 = 1)
  (hc : ∀ (n : ℕ), 1 ≤ n → ↑n * c n = ∑ k ∈ Finset.Icc 1 n, ↑k * ((-1) ^ k * E k / (2 * ↑k)) * c (n - k)) (P : Finset ℕ)
  (hP : ∀ p ∈ P, Nat.Prime p) (B : ℕ) : ∃ n, B ≤ n ∧ ∀ p ∈ P, ¬↑p ∣ (c n).num
```

- `A280443.ratio_ne_one_iff_odd_prime` · line 2131 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A280443.ratio_ne_one_iff_odd_prime (E c : ℕ → ℚ) (hE0 : E 0 = 1)
  (hE : ∀ (n : ℕ), 1 ≤ n → ∑ k ∈ Finset.range (n + 1), ↑((2 * n).choose (2 * k)) * E k = 0) (hc0 : c 0 = 1)
  (hc : ∀ (n : ℕ), 1 ≤ n → ↑n * c n = ∑ k ∈ Finset.Icc 1 n, ↑k * ((-1) ^ k * E k / (2 * ↑k)) * c (n - k)) (n : ℕ) :
  A280443.ratio (c n) (2 * n).factorial ≠ 1 ↔ ∃ p, Nat.Prime p ∧ Odd p ∧ p ≤ 2 * n ∧ ↑p ∣ (c n).num
```

- `A280443.ratio_eq_gcd_coeff` · line 2147 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A280443.ratio_eq_gcd_coeff (E c : ℕ → ℚ) (hE0 : E 0 = 1)
  (hE : ∀ (n : ℕ), 1 ≤ n → ∑ k ∈ Finset.range (n + 1), ↑((2 * n).choose (2 * k)) * E k = 0) (hc0 : c 0 = 1)
  (hc : ∀ (n : ℕ), 1 ≤ n → ↑n * c n = ∑ k ∈ Finset.Icc 1 n, ↑k * ((-1) ^ k * E k / (2 * ↑k)) * c (n - k)) (n : ℕ) :
  A280443.ratio (c n) (2 * n).factorial = ↑((c n).num.natAbs.gcd (2 * n).factorial)
```

- `A280443.tail_iff_polynomial_cover` · line 2151 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A280443.tail_iff_polynomial_cover (E c : ℕ → ℚ) (hE0 : E 0 = 1)
  (hE : ∀ (n : ℕ), 1 ≤ n → ∑ k ∈ Finset.range (n + 1), ↑((2 * n).choose (2 * k)) * E k = 0) (hc0 : c 0 = 1)
  (hc : ∀ (n : ℕ), 1 ≤ n → ↑n * c n = ∑ k ∈ Finset.Icc 1 n, ↑k * ((-1) ^ k * E k / (2 * ↑k)) * c (n - k)) :
  (∃ N, ∀ (n : ℕ), N ≤ n → A280443.ratio (c n) (2 * n).factorial ≠ 1) ↔
    ∃ N,
      ∀ (n : ℕ),
        N ≤ n →
          ∃ p,
            Nat.Prime p ∧
              Odd p ∧
                p ≤ 2 * n ∧
                  have t := (p - 1) / 2;
                  have Q :=
                    ∏ j ∈ Finset.range t with j % 2 = 1, (1 + Polynomial.C (↑(2 * j + 1) ^ 2) * Polynomial.X) ^ 2;
                  A280443.geomCoeff t ((-1) ^ t) Q n = 0
```

- `A280443.progression_ne_one` · line 2178 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A280443.progression_ne_one (E c : ℕ → ℚ) (hE0 : E 0 = 1)
  (hE : ∀ (n : ℕ), 1 ≤ n → ∑ k ∈ Finset.range (n + 1), ↑((2 * n).choose (2 * k)) * E k = 0) (hc0 : c 0 = 1)
  (hc : ∀ (n : ℕ), 1 ≤ n → ↑n * c n = ∑ k ∈ Finset.Icc 1 n, ↑k * ((-1) ^ k * E k / (2 * ↑k)) * c (n - k)) (k : ℕ) :
  A280443.ratio (c (7 + 5 * k)) (2 * (7 + 5 * k)).factorial ≠ 1
```

- `A280443.arbitrarily_large_nonones` · line 2188 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A280443.arbitrarily_large_nonones (E c : ℕ → ℚ) (hE0 : E 0 = 1)
  (hE : ∀ (n : ℕ), 1 ≤ n → ∑ k ∈ Finset.range (n + 1), ↑((2 * n).choose (2 * k)) * E k = 0) (hc0 : c 0 = 1)
  (hc : ∀ (n : ℕ), 1 ≤ n → ↑n * c n = ∑ k ∈ Finset.Icc 1 n, ↑k * ((-1) ^ k * E k / (2 * ↑k)) * c (n - k)) (B : ℕ) :
  ∃ n, B ≤ n ∧ A280443.ratio (c n) (2 * n).factorial ≠ 1
```

- `A280443.first_drop` · line 2195 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A280443.first_drop (E c : ℕ → ℚ) (hE0 : E 0 = 1)
  (hE : ∀ (n : ℕ), 1 ≤ n → ∑ k ∈ Finset.range (n + 1), ↑((2 * n).choose (2 * k)) * E k = 0) (hc0 : c 0 = 1)
  (hc : ∀ (n : ℕ), 1 ≤ n → ↑n * c n = ∑ k ∈ Finset.Icc 1 n, ↑k * ((-1) ^ k * E k / (2 * ↑k)) * c (n - k)) :
  A280443.ratio (c 7) (2 * 7).factorial = 11 ∧ A280443.ratio (c 8) (2 * 8).factorial = 1
```

## Beaten and unfiled work

- [`oeis-a280443.lean`](unfiled/oeis-a280443.lean) · unfiled · Proof attempt for A280443: a(n) = A280442(n)/A223067(n) = A067624(n)*A046161(n)/A223068(n). · `type_of% @OMA.S_oeis_a280443.main` · **rejected · contains sorry/admit, axioms outside the allowed set** · axioms Classical.choice, Quot.sound, propext, sorryAx · Unknown (no submission recorded)
