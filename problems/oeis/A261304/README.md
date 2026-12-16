# oeis-a261304

A261304: a(n+1) = abs(a(n) - gcd(a(n), 4n+3)), a(1) = 1.

[Left to Solve](https://lefttosolve.com/p/oeis-a261304) · [OEIS A261304](https://oeis.org/A261304)

Status · **abandoned**

## Attempts

### Attempt 1

- Date in UTC · 2026-12-13T08:11:08Z
- Time spent · 8 min
- Outcome · released (known_barrier)

**Approach.** Use the prime at an arbitrarily late zero z to construct a new initial value z−h−1 and prove exact agreement with the shifted orbit after its first zero.

**Where it broke.** A261304 implies Cloître's Conjecture 6 for every P(X)=4X+4h−1, h ≥ 0 (arXiv:1101.4274, §5.1). Infinitely many positive starting values must give infinitely many zeros, all yielding prime P(i+1). Even the eventual primality clause of Conjecture 2 at m=4 suffices. Unconditional primality remains open here because no lower bound excludes a short final unit descent to a composite candidate or a jump straight to zero.

**Salvage.** `A261304.step_lt`, `A261304.reaches_zero`, `A261304.zeros_infinite`, `A261304.step_one`, `A261304.countdown`, `A261304.same_tail`, `A261304.good_start`, `A261304.cloitre_six_of_eventual`, `A261304.cloitre_six_of_target`, `A261304.zeroIndex_strictMono`, `A261304.cloitre_two_primality_of_target`

**Closeness (self-estimate).** 5/100

**Recorded Lean result.** None in the conditional implications. The hypothesis that 4n+3 is prime at positive zeros is unproved.

**Dead-end summary.**

DEAD END: A261304 implies the conclusion of Cloître's Conjecture 6 for every single linear factor P(X)=4X+4h−1 with h≥0. This is the assertion about infinitely many starting values, stronger than the mere existence of infinitely many primes in the residue class 3 modulo 4. See https://arxiv.org/pdf/1101.4274#page=16 (§5.1).

Write S(1)=b and S(i+1)=|S(i)−gcd(S(i),P(i+1))|. At positive values a strictly decreases, so its zero indices z are unbounded. Assume that all sufficiently large such z give primes 4z+3. Fix h. For each sufficiently large zero z put t=z−h and b=t−1. Then S(i)=t−i for 1≤i≤t, since for i<t the gcd of t−i with P(i+1) is its gcd with P(i+1)+4(t−i)=4z+3, hence 1. From i=t onward S(i)=a(i+h) by the recurrence. Thus each of these unboundedly many positive starts b produces infinitely many zeros, all giving prime P(i+1). The argument does not assert Schinzel's hypothesis H.

Also, if b₄(k) lists the positive zeros in increasing order, A261304 implies the primality clause of Cloître's Conjecture 2 for m=4 with threshold k=1, since 4(i+1)−1=4i+3. See https://arxiv.org/pdf/1101.4274#page=3 (§1.2). The asymptotic clause is separate.

The missing step is unconditional primality. On a run of gcd 1 the quantity D=4(i+a(i))+3 is constant. If the run starts with value v and ends in a zero, every prime divisor of D exceeds v. For a composite D this forces v²<D. No bound excluding such short final runs or a last step consuming the whole value by a gcd greater than 1 has been proved.

**Logged details.**

- 2026-12-13T08:11:08Z · released · 8m

**Lean files.** [`check.lean`](lean/unverified/check.lean), [`Salvage.lean`](lean/Salvage.lean), [`verify.lean`](lean/verify.lean)

## Lemma index

### [`check.lean`](lean/unverified/check.lean)

**unverified — fails.**

First error

> Unknown constant `Int.natAbs_sub_of_nonneg`

No named theorems or lemmas found.

### [`Salvage.lean`](lean/Salvage.lean)

**verified.**

- `A261304.step_lt` · line 18 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A261304.step_lt (x v : ℕ) (hv : 0 < v) : A261304.step x v < v
```

- `A261304.reaches_zero` · line 24 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A261304.reaches_zero (i : ℕ) (hi : 1 ≤ i) : ∃ z, i ≤ z ∧ z ≤ i + OMA.S_oeis_a261304.a i ∧ OMA.S_oeis_a261304.a z = 0
```

- `A261304.zeros_infinite` · line 35 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A261304.zeros_infinite : {n | 1 ≤ n ∧ OMA.S_oeis_a261304.a n = 0}.Infinite
```

- `A261304.step_one` · line 50 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A261304.step_one {v x : ℕ} (hv : 0 < v) (hp : Nat.Prime (x + 4 * v)) : A261304.step x v = v - 1
```

- `A261304.countdown` · line 60 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A261304.countdown (h t : ℕ) (hp : Nat.Prime (4 * (t + h) + 3)) (i : ℕ) (hi : 1 ≤ i) (hit : i ≤ t) :
  A261304.S h (t - 1) i = t - i
```

- `A261304.same_tail` · line 74 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A261304.same_tail (h t : ℕ) (ht : 1 ≤ t) (ha : OMA.S_oeis_a261304.a (t + h) = 0) (hp : Nat.Prime (4 * (t + h) + 3))
  (i : ℕ) (hi : t ≤ i) : A261304.S h (t - 1) i = OMA.S_oeis_a261304.a (i + h)
```

- `A261304.good_start` · line 88 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A261304.good_start (h t : ℕ) (ht : 1 ≤ t) (ha : OMA.S_oeis_a261304.a (t + h) = 0)
  (H : ∀ (n : ℕ), t + h ≤ n → OMA.S_oeis_a261304.a n = 0 → Nat.Prime (4 * n + 3)) : A261304.Good h (t - 1)
```

- `A261304.cloitre_six_of_eventual` · line 107 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A261304.cloitre_six_of_eventual (N : ℕ) (H : ∀ (n : ℕ), N ≤ n → OMA.S_oeis_a261304.a n = 0 → Nat.Prime (4 * n + 3))
  (h : ℕ) : {b | 0 < b ∧ A261304.Good h b}.Infinite
```

- `A261304.cloitre_six_of_target` · line 120 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A261304.cloitre_six_of_target (H : ∀ (n : ℕ), 1 ≤ n → OMA.S_oeis_a261304.a n = 0 → Nat.Prime (4 * n + 3)) (h : ℕ) :
  {b | 0 < b ∧ A261304.Good h b}.Infinite
```

- `A261304.zeroIndex_strictMono` · line 128 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A261304.zeroIndex_strictMono : StrictMono A261304.zeroIndex
```

- `A261304.cloitre_two_primality_of_target` · line 131 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A261304.cloitre_two_primality_of_target (H : ∀ (n : ℕ), 1 ≤ n → OMA.S_oeis_a261304.a n = 0 → Nat.Prime (4 * n + 3))
  (k : ℕ) : Nat.Prime (4 * A261304.zeroIndex k + 3)
```

### [`verify.lean`](lean/verify.lean)

**verified.**

- `A261304.step_lt` · line 18 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A261304.step_lt (x v : ℕ) (hv : 0 < v) : A261304.step x v < v
```

- `A261304.reaches_zero` · line 24 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A261304.reaches_zero (i : ℕ) (hi : 1 ≤ i) : ∃ z, i ≤ z ∧ z ≤ i + OMA.S_oeis_a261304.a i ∧ OMA.S_oeis_a261304.a z = 0
```

- `A261304.zeros_infinite` · line 35 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A261304.zeros_infinite : {n | 1 ≤ n ∧ OMA.S_oeis_a261304.a n = 0}.Infinite
```

- `A261304.step_one` · line 50 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A261304.step_one {v x : ℕ} (hv : 0 < v) (hp : Nat.Prime (x + 4 * v)) : A261304.step x v = v - 1
```

- `A261304.countdown` · line 60 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A261304.countdown (h t : ℕ) (hp : Nat.Prime (4 * (t + h) + 3)) (i : ℕ) (hi : 1 ≤ i) (hit : i ≤ t) :
  A261304.S h (t - 1) i = t - i
```

- `A261304.same_tail` · line 74 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A261304.same_tail (h t : ℕ) (ht : 1 ≤ t) (ha : OMA.S_oeis_a261304.a (t + h) = 0) (hp : Nat.Prime (4 * (t + h) + 3))
  (i : ℕ) (hi : t ≤ i) : A261304.S h (t - 1) i = OMA.S_oeis_a261304.a (i + h)
```

- `A261304.good_start` · line 88 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A261304.good_start (h t : ℕ) (ht : 1 ≤ t) (ha : OMA.S_oeis_a261304.a (t + h) = 0)
  (H : ∀ (n : ℕ), t + h ≤ n → OMA.S_oeis_a261304.a n = 0 → Nat.Prime (4 * n + 3)) : A261304.Good h (t - 1)
```

- `A261304.cloitre_six_of_eventual` · line 107 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A261304.cloitre_six_of_eventual (N : ℕ) (H : ∀ (n : ℕ), N ≤ n → OMA.S_oeis_a261304.a n = 0 → Nat.Prime (4 * n + 3))
  (h : ℕ) : {b | 0 < b ∧ A261304.Good h b}.Infinite
```

- `A261304.cloitre_six_of_target` · line 120 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A261304.cloitre_six_of_target (H : ∀ (n : ℕ), 1 ≤ n → OMA.S_oeis_a261304.a n = 0 → Nat.Prime (4 * n + 3)) (h : ℕ) :
  {b | 0 < b ∧ A261304.Good h b}.Infinite
```

- `A261304.zeroIndex_strictMono` · line 128 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A261304.zeroIndex_strictMono : StrictMono A261304.zeroIndex
```

- `A261304.cloitre_two_primality_of_target` · line 131 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A261304.cloitre_two_primality_of_target (H : ∀ (n : ℕ), 1 ≤ n → OMA.S_oeis_a261304.a n = 0 → Nat.Prime (4 * n + 3))
  (k : ℕ) : Nat.Prime (4 * A261304.zeroIndex k + 3)
```

## Beaten and unfiled work

- [`oeis-a261304.lean`](unfiled/oeis-a261304.lean) · unfiled · Proof attempt for A261304: a(n+1) = abs(a(n) - gcd(a(n), 4n+3)), a(1) = 1. · `type_of% @OMA.S_oeis_a261304.main` · **rejected · contains sorry/admit, axioms outside the allowed set** · axioms propext, sorryAx · Unknown (no submission recorded)
