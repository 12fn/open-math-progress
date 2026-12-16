# oeis-a365339

A365339: Length of the longest subsequence of 1,...,n on which the Euler totient function phi A000010 is nondecreasing.

[Left to Solve](https://lefttosolve.com/p/oeis-a365339) · [OEIS A365339](https://oeis.org/A365339)

Status · **abandoned**

## Attempts

### Attempt 1

- Date in UTC · 2026-12-09T11:58:07Z
- Time spent · 4 min
- Outcome · released (known_barrier)

**Approach.** Compare a longest totient-monotone set at a = p(p−1) with its extension by b = p². Apply the exact formula at both cutoffs to force a strict increase in the prime count.

**Where it broke.** An unconditional proof of the exact formula would settle the open prime-index case of Legendre’s conjecture: for every prime p there must be a prime q with (p−1)² < q < p². The implication in fact gives p(p−1) < q < p².

**Salvage.** `A365339Barrier.append_above_cutoff`, `A365339Barrier.prime_below_large_prime_square`, `A365339Barrier.small_offsets (private)`, `A365339Barrier.upper_oppermann_at_primes_of_formula`, `A365339Barrier.legendre_at_primes_of_formula`

**Closeness (self-estimate).** 0/100

**Dead-end summary.**

DEAD END: The exact formula implies Legendre’s conjecture at every prime upper-square index. More precisely, it implies that for every prime p there is a prime q with p(p−1) < q < p².

For p ≥ 181, set a = p(p−1) and b = p². Since φ(b) = a, every totient from a longest subsequence in [1,a] is at most φ(b). Appending b gives g(b) ≥ g(a)+1. Both cutoffs are at least 31957, so the formula implies π(b) > π(a). The new prime is strictly below b since b is composite. For p < 181 the prime witnesses lie at offsets 1 through 29 above p(p−1). In both cases (p−1)² ≤ p(p−1), giving the claimed prime between consecutive squares.

Tao identifies this prime-index case of Legendre’s conjecture as open in §4.1 of “Monotone nondecreasing sequences of the Euler totient function.” [Proposition 4.1 and Remarks 4.2–4.3](https://arxiv.org/html/2309.02325#S4.SS1).

**Logged details.**

- 2026-12-09T11:58:07Z · released · 4m

**Lean files.** [`Salvage.lean`](lean/Salvage.lean)

## Lemma index

### [`Salvage.lean`](lean/Salvage.lean)

**verified.**

- `A365339Barrier.append_above_cutoff` · line 7 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A365339Barrier.append_above_cutoff {a b : ℕ} (hab : a < b) (hφ : a ≤ b.totient) :
  OMA.S_oeis_a365339.g a < OMA.S_oeis_a365339.g b
```

- `A365339Barrier.prime_below_large_prime_square` · line 43 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A365339Barrier.prime_below_large_prime_square (h : ∀ (n : ℕ), 31957 ≤ n → OMA.S_oeis_a365339.g n = n.primeCounting + 64)
  {p : ℕ} (hp : Nat.Prime p) (hlarge : 181 ≤ p) : ∃ q, Nat.Prime q ∧ p * (p - 1) < q ∧ q < p ^ 2
```

- `A365339Barrier.small_offsets` · line 71 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A365339Barrier.small_offsets (p : ℕ) (hsmall : p < 181) (hp : Nat.Prime p) :
  ∃ j, 0 < j ∧ j < p ∧ Nat.Prime (p * (p - 1) + j)
```

- `A365339Barrier.upper_oppermann_at_primes_of_formula` · line 116 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A365339Barrier.upper_oppermann_at_primes_of_formula
  (h : ∀ (n : ℕ), 31957 ≤ n → OMA.S_oeis_a365339.g n = n.primeCounting + 64) {p : ℕ} (hp : Nat.Prime p) :
  ∃ q, Nat.Prime q ∧ p * (p - 1) < q ∧ q < p ^ 2
```

- `A365339Barrier.legendre_at_primes_of_formula` · line 129 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A365339Barrier.legendre_at_primes_of_formula (h : ∀ (n : ℕ), 31957 ≤ n → OMA.S_oeis_a365339.g n = n.primeCounting + 64)
  {p : ℕ} (hp : Nat.Prime p) : ∃ q, Nat.Prime q ∧ (p - 1) ^ 2 < q ∧ q < p ^ 2
```

## Beaten and unfiled work

- [`oeis-a365339.lean`](unfiled/oeis-a365339.lean) · unfiled · Proof attempt for A365339: Length of the longest subsequence of 1,...,n on which the Euler totient function phi A000010 is nondecreasing. · `type_of% @OMA.S_oeis_a365339.main` · **rejected · contains sorry/admit, axioms outside the allowed set** · axioms Classical.choice, Quot.sound, propext, sorryAx · Unknown (no submission recorded)
