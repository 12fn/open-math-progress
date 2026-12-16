# oeis-a245089

A245089: The unique integer r with |r| < prime(n)/2 such that B{prime(n)-2}(1/3) == r (mod prime(n)), where Bm(x) denotes the Bernoulli pol

[Left to Solve](https://lefttosolve.com/p/oeis-a245089) · [OEIS A245089](https://oeis.org/A245089)

Status · **abandoned**

## Attempts

### Attempt 1

- Date in UTC · 2026-12-09T12:51:25Z
- Time spent · 5 min
- Outcome · released (known_barrier)

**Approach.** Reduce divisibility of the reduced Bernoulli numerator first to a zero in the residue field, then to the exceptional cubic congruence for the central trinomial coefficient T_p.

**Where it broke.** For every N one needs a prime p > max(N,3) with p³ dividing T_p−1. By Sun, Theorem 1.3(i) and Remark 1.3(i), this is equivalent prime by prime to the open infinitude conjecture of A245089.

**Salvage.** `A245089.denominator_coprime_of_dvd_num`, `A245089.dvd_num_iff_zero_residue`, `A245089.cube_dvd_sub_one_of_congruence`, `A245089.unbounded_zero_residues`, `A245089.infinitely_many_cubic_of_congruence`

**Closeness (self-estimate).** 0/100

**Recorded Lean result.** The reduction lemmas typecheck. The unproved mathematical assertion is the existence of an exceptional prime beyond each bound.

**Dead-end summary.**

DEAD END: The target implies that infinitely many primes p satisfy p³ ∣ T_p−1, where T_p is the coefficient of X^p in (1+X+X²)^p.

Write B_{p−2}(1/3) = a/d in lowest terms. Whenever p divides a, the denominator d is a unit modulo p. Sun's Theorem 1.3(i), equation (1.16), gives 6d(T_p−1) ≡ p² (p/3) a (mod p³), where (p/3) is the Legendre symbol. The right side vanishes modulo p³. Since p > 3, cancellation of 6d gives the cubic congruence for the same p. Sun's Remark 1.3(i) also identifies the converse, so infinitude here is equivalent to Sun's published conjecture about zeros of A245089. The reported search below 20,000,000 found only 205129. Existence of a prime with the cubic congruence beyond every bound remains open.

The Lean lemmas verify the reduction to a zero in the residue field and the cancellation and infinitude implications for the cleared trinomial congruence. The trinomial congruence itself is the cited mathematical input.

[Sun, *Supercongruences involving Lucas sequences*, Theorem 1.3 and Remark 1.3](https://arxiv.org/pdf/1610.03384) · [Sun's infinitude conjecture](https://oeis.org/A245089)

**Logged details.**

- 2026-12-09T12:51:25Z · released · 5m

**Lean files.** [`lookup.lean`](lean/lookup.lean), [`Salvage.lean`](lean/Salvage.lean)

## Lemma index

### [`lookup.lean`](lean/lookup.lean)

**verified.**

- `A245089.denominator_coprime_of_dvd_num` · line 5 · verified · axioms `Quot.sound`, `propext`

```lean
A245089.denominator_coprime_of_dvd_num {p : ℕ} {b : ℚ} (h : ↑p ∣ b.num) : p.Coprime b.den
```

- `A245089.dvd_num_iff_zero_residue` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A245089.dvd_num_iff_zero_residue {p : ℕ} [hp : Fact (Nat.Prime p)] (b : ℚ) :
  ↑p ∣ b.num ↔ ↑b.den ≠ 0 ∧ ↑b.num / ↑b.den = 0
```

- `A245089.cube_dvd_sub_one_of_congruence` · line 20 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A245089.cube_dvd_sub_one_of_congruence {p : ℕ} (hp : Nat.Prime p) (h3 : 3 < p) (b : ℚ) (t ε : ℤ) (hb : ↑p ∣ b.num)
  (h : 6 * ↑b.den * (t - 1) ≡ ↑p ^ 2 * ε * b.num [ZMOD ↑p ^ 3]) : ↑p ^ 3 ∣ t - 1
```

- `A245089.unbounded_zero_residues` · line 40 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A245089.unbounded_zero_residues (h : {p | Nat.Prime p ∧ 3 < p ∧ ↑p ∣ (A245089.bernAtThird p).num}.Infinite) (N : ℕ) :
  ∃ p > N,
    ∃ (_hp : Fact (Nat.Prime p)),
      3 < p ∧ ↑(A245089.bernAtThird p).den ≠ 0 ∧ ↑(A245089.bernAtThird p).num / ↑(A245089.bernAtThird p).den = 0
```

- `A245089.infinitely_many_cubic_of_congruence` · line 52 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A245089.infinitely_many_cubic_of_congruence
  (hSun :
    ∀ (p : ℕ),
      Nat.Prime p →
        3 < p →
          6 * ↑(A245089.bernAtThird p).den * (A245089.centralTrinomial p - 1) ≡
            (↑p ^ 2 * if p % 3 = 1 then 1 else -1) * (A245089.bernAtThird p).num [ZMOD ↑p ^ 3])
  (h : {p | Nat.Prime p ∧ 3 < p ∧ ↑p ∣ (A245089.bernAtThird p).num}.Infinite) :
  {p | Nat.Prime p ∧ 3 < p ∧ ↑p ^ 3 ∣ A245089.centralTrinomial p - 1}.Infinite
```

### [`Salvage.lean`](lean/Salvage.lean)

**verified.**

- `A245089.denominator_coprime_of_dvd_num` · line 5 · verified · axioms `Quot.sound`, `propext`

```lean
A245089.denominator_coprime_of_dvd_num {p : ℕ} {b : ℚ} (h : ↑p ∣ b.num) : p.Coprime b.den
```

- `A245089.dvd_num_iff_zero_residue` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A245089.dvd_num_iff_zero_residue {p : ℕ} [hp : Fact (Nat.Prime p)] (b : ℚ) :
  ↑p ∣ b.num ↔ ↑b.den ≠ 0 ∧ ↑b.num / ↑b.den = 0
```

- `A245089.cube_dvd_sub_one_of_congruence` · line 20 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A245089.cube_dvd_sub_one_of_congruence {p : ℕ} (hp : Nat.Prime p) (h3 : 3 < p) (b : ℚ) (t ε : ℤ) (hb : ↑p ∣ b.num)
  (h : 6 * ↑b.den * (t - 1) ≡ ↑p ^ 2 * ε * b.num [ZMOD ↑p ^ 3]) : ↑p ^ 3 ∣ t - 1
```

- `A245089.unbounded_zero_residues` · line 40 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A245089.unbounded_zero_residues (h : {p | Nat.Prime p ∧ 3 < p ∧ ↑p ∣ (A245089.bernAtThird p).num}.Infinite) (N : ℕ) :
  ∃ p > N,
    ∃ (_hp : Fact (Nat.Prime p)),
      3 < p ∧ ↑(A245089.bernAtThird p).den ≠ 0 ∧ ↑(A245089.bernAtThird p).num / ↑(A245089.bernAtThird p).den = 0
```

- `A245089.infinitely_many_cubic_of_congruence` · line 52 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A245089.infinitely_many_cubic_of_congruence
  (hSun :
    ∀ (p : ℕ),
      Nat.Prime p →
        3 < p →
          6 * ↑(A245089.bernAtThird p).den * (A245089.centralTrinomial p - 1) ≡
            (↑p ^ 2 * if p % 3 = 1 then 1 else -1) * (A245089.bernAtThird p).num [ZMOD ↑p ^ 3])
  (h : {p | Nat.Prime p ∧ 3 < p ∧ ↑p ∣ (A245089.bernAtThird p).num}.Infinite) :
  {p | Nat.Prime p ∧ 3 < p ∧ ↑p ^ 3 ∣ A245089.centralTrinomial p - 1}.Infinite
```

## Beaten and unfiled work

- [`oeis-a245089.lean`](unfiled/oeis-a245089.lean) · unfiled · Proof attempt for A245089: The unique integer r with |r| < prime(n)/2 such that B{prime(n)-2}(1/3) == r (mod prime(n)), where Bm(x) denotes the Bernoulli pol · `type_of% @OMA.S_oeis_a245089.main` · **rejected · contains sorry/admit, axioms outside the allowed set** · axioms Classical.choice, Quot.sound, propext, sorryAx · Unknown (no submission recorded)
