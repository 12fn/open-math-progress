# oeis-a261305

A261305: a(n+1) = abs(a(n) - gcd(a(n), 5*n+4)), u(1) = 1.

[Left to Solve](https://lefttosolve.com/p/oeis-a261305) · [OEIS A261305](https://oeis.org/A261305)

Status · **abandoned**

## Attempts

### Attempt 1

- Date in UTC · 2026-12-13T08:16:24Z
- Time spent · 4 min
- Outcome · released (known_barrier)

**Approach.** Prove the implication from A261305 to Cloître's Conjecture 6 (arXiv:1101.4274, §5.1, p. 17) for every P(X) = 5(X+r) − 1 with r a natural number. Construct unboundedly many initial values whose first zero synchronizes the recurrence with a shifted tail of A261305.

**Where it broke.** For a zero z > r+2, primality of 5z+4 forces the countdown from z−r−1 to use only unit gcds. The target also supplies primality at all later zeros. Removing this hypothesis requires controlling the original orbit at every later zero. The target would settle the open assertion that infinitely many initial values have infinitely many zeros and P(i+1) is prime at every zero i for each of these polynomials.

**Salvage.** `a_decreases`, `exists_zero_ge`, `prime_countdown`, `coincident_tail`, `zeros_of_countdown`, `cloitreSix_of_target`

**Closeness (self-estimate).** 5/100

**Recorded Lean result.** None. The implication is kernel-checked with the target as an explicit hypothesis. No unconditional proof of that hypothesis is supplied.

**Dead-end summary.**

DEAD END: The target implies the infinitely-many-starts assertion of [B. Cloître, *10 conjectures in additive number theory*, Conjecture 6, §5.1](https://arxiv.org/pdf/1101.4274#page=17) for every polynomial P(X) = 5(X+r) − 1 with r ≥ 0. In particular, for P(X) = 5X − 1, infinitely many positive starting values N would give infinitely many zeros of S(1) = N, S(i+1) = |S(i) − gcd(S(i),5i+4)|, with 5i+4 prime at **every** zero, without any initial exceptions.

Lean checks this implication as `cloitreSix_of_target`. Strict decrease at positive values gives unbounded zeros z of a. For fixed r choose z > r+2, put t = z−r and start S at N = t−1. Assuming the target, 5z+4 is prime. For 1 ≤ i < t, any common divisor of t−i and 5(i+r)+4 divides 5z+4 and is smaller than it. The gcd is therefore 1. Hence S(i) = t−i up to its first zero at t. After that S(i) = a(i+r) by identical recurrences. All its zeros yield primes by the target, and N is unbounded.

The unsolved step is primality on the original orbit. The implication concerns the gcd recurrence in Conjecture 6. The ordinary one-linear-polynomial case of Schinzel's hypothesis H follows from Dirichlet's theorem and does not give this orbit condition.

**Logged details.**

- 2026-12-13T08:16:24Z · released · 4m

**Lean files.** [`Salvage.lean`](lean/Salvage.lean), [`scratch.lean`](lean/scratch.lean)

## Lemma index

### [`Salvage.lean`](lean/Salvage.lean)

**verified.**

- `OMA.S_oeis_a261305.a_decreases` · line 10 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.S_oeis_a261305.a_decreases {n : ℕ} (hn : 0 < n) (ha : 0 < OMA.S_oeis_a261305.a n) :
  OMA.S_oeis_a261305.a (n + 1) < OMA.S_oeis_a261305.a n
```

- `OMA.S_oeis_a261305.exists_zero_ge` · line 16 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.S_oeis_a261305.exists_zero_ge (b : ℕ) (hb : 0 < b) : ∃ n ≥ b, OMA.S_oeis_a261305.a n = 0
```

- `OMA.S_oeis_a261305.prime_countdown` · line 39 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a261305.prime_countdown {r t : ℕ} (hp : Nat.Prime (5 * (t + r) + 4)) {i : ℕ} (hi : 1 ≤ i) (hit : i ≤ t) :
  OMA.S_oeis_a261305.cloitreS r (t - 1) i = t - i
```

- `OMA.S_oeis_a261305.coincident_tail` · line 54 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.S_oeis_a261305.coincident_tail {r t N : ℕ} (ht : 0 < t)
  (heq : OMA.S_oeis_a261305.cloitreS r N t = OMA.S_oeis_a261305.a (t + r)) {i : ℕ} (hi : t ≤ i) :
  OMA.S_oeis_a261305.cloitreS r N i = OMA.S_oeis_a261305.a (i + r)
```

- `OMA.S_oeis_a261305.zeros_of_countdown` · line 63 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a261305.zeros_of_countdown {r t : ℕ} (ht : 0 < t) (hz : OMA.S_oeis_a261305.a (t + r) = 0)
  (hp : Nat.Prime (5 * (t + r) + 4)) {i : ℕ} (hi : 0 < i) :
  OMA.S_oeis_a261305.cloitreS r (t - 1) i = 0 ↔ t ≤ i ∧ OMA.S_oeis_a261305.a (i + r) = 0
```

- `OMA.S_oeis_a261305.cloitreSix_of_target` · line 79 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a261305.cloitreSix_of_target (H : ∀ (n : ℕ), 2 < n → OMA.S_oeis_a261305.a n = 0 → Nat.Prime (5 * n + 4))
  (r : ℕ) : OMA.S_oeis_a261305.CloitreSix r
```

### [`scratch.lean`](lean/scratch.lean)

**verified.**

- `OMA.S_oeis_a261305.a_decreases` · line 29 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.S_oeis_a261305.a_decreases {n : ℕ} (hn : 0 < n) (ha : 0 < a n) : a (n + 1) < a n
```

- `OMA.S_oeis_a261305.exists_zero_ge` · line 35 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.S_oeis_a261305.exists_zero_ge (b : ℕ) (hb : 0 < b) : ∃ n ≥ b, a n = 0
```

- `OMA.S_oeis_a261305.prime_countdown` · line 58 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a261305.prime_countdown {r t : ℕ} (hp : Nat.Prime (5 * (t + r) + 4)) {i : ℕ} (hi : 1 ≤ i) (hit : i ≤ t) :
  cloitreS r (t - 1) i = t - i
```

- `OMA.S_oeis_a261305.coincident_tail` · line 73 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.S_oeis_a261305.coincident_tail {r t N : ℕ} (ht : 0 < t) (heq : cloitreS r N t = a (t + r)) {i : ℕ} (hi : t ≤ i) :
  cloitreS r N i = a (i + r)
```

- `OMA.S_oeis_a261305.zeros_of_countdown` · line 82 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a261305.zeros_of_countdown {r t : ℕ} (ht : 0 < t) (hz : a (t + r) = 0) (hp : Nat.Prime (5 * (t + r) + 4))
  {i : ℕ} (hi : 0 < i) : cloitreS r (t - 1) i = 0 ↔ t ≤ i ∧ a (i + r) = 0
```

- `OMA.S_oeis_a261305.cloitreSix_of_target` · line 98 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a261305.cloitreSix_of_target (H : ∀ (n : ℕ), 2 < n → S_oeis_a261305.a n = 0 → Nat.Prime (5 * n + 4))
  (r : ℕ) : CloitreSix r
```

## Beaten and unfiled work

- [`oeis-a261305.lean`](unfiled/oeis-a261305.lean) · unfiled · Proof attempt for A261305: a(n+1) = abs(a(n) - gcd(a(n), 5*n+4)), u(1) = 1. · `type_of% @OMA.S_oeis_a261305.main` · **rejected · contains sorry/admit, axioms outside the allowed set** · axioms propext, sorryAx · Unknown (no submission recorded)
