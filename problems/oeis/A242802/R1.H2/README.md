# oeis-a242802.R1.H2

[Left to Solve](https://lefttosolve.com/p/oeis-a242802.R1.H2) · [OEIS A242802](https://oeis.org/A242802)

Status · **abandoned**

## Attempts

### Attempt 1

- Date in UTC · 2026-12-15T11:01:12Z
- Time spent · 3 min
- Outcome · released (known_barrier)

**Approach.** Derive Zhi-Wei Sun's prime inverse infinitude problem (OEIS A242754, equivalently A242755) from H2 by placing N at the end of a block of composite integers.

**Where it broke.** For each bound B, take t = B + 2 and N = 3001 * t! + t. Every N - k with 0 ≤ k ≤ B has the proper divisor t - k. Thus H2 would give k > B with prime inverse modulo the k-th prime. Even the unboundedness of this set of indices is the separate open infinitude assertion of A242754. Its unboundedness alone would still leave the requirement that n - k be prime for each given n.

**Salvage.** `OMA.SunInverse.gap`, `OMA.SunInverse.shift_iff`, `OMA.SunInverse.infinite_indices`, `OMA.SunInverse.count_nth`, `OMA.SunInverse.infinite_moduli`

**Closeness (self-estimate).** 0/100

**Recorded Lean result.** None in the implications. The unconditional existence of a witness for arbitrary n > 3000 remains unproved.

**Dead-end summary.**

DEAD END: H2 implies Zhi-Wei Sun's open infinitude assertion for [A242754](https://oeis.org/A242754), also recorded for primes in [A242755](https://oeis.org/A242755).

For any B ≥ 0 put t = B + 2 and N = 3001 · t! + t. For 0 ≤ k ≤ B, the number d = t − k lies between 2 and t. It divides t!, so it is a proper divisor of N − k = 3001 · t! + d. Hence every prime p < N satisfies N − p > B.

Applying H2 at N gives an index k = N − p > B such that kq ≡ 1 modulo the k-th prime r for some prime q < r. This proves the infinitude of A242754 under H2. Since π(r) = k and r > k, the primes r with π(r)q ≡ 1 modulo r for some prime q < r are unbounded as well. This is the infinitude problem for A242755.

The implications are formalized in `OMA.SunInverse.infinite_indices` and `OMA.SunInverse.infinite_moduli`. They concern only infinitude. The stronger conjecture that every n > 3 is a sum of two A242754 indices is [Sun's Conjecture 3.24(i)](https://arxiv.org/pdf/1402.6641#page=14).

A numerical sieve found a witness for every n from 3001 through 2000000. At n = 1331162 the smallest possible k is 1005. The divisibility argument rules out every fixed finite list of shifts for the full tail.

**Logged details.**

- 2026-12-15T11:01:12Z · released · 3m

**Lean files.** [`defs.lean`](lean/defs.lean), [`lemmas.lean`](lean/unverified/lemmas.lean), [`Salvage.lean`](lean/Salvage.lean), [`verify.lean`](lean/verify.lean)

## Lemma index

### [`defs.lean`](lean/defs.lean)

**verified.**

No named theorems or lemmas found.

### [`lemmas.lean`](lean/unverified/lemmas.lean)

**unverified — fails.**

First error

> unknown namespace `S_oeis_a242802`

- `gap` · line 7 · unverified · axioms unavailable

```lean
theorem gap (B : ℕ) :
    ∃ N : ℕ, 3000 < N ∧ ∀ p : ℕ, p.Prime → p < N → B < N - p
```

- `shift_iff` · line 24 · unverified · axioms unavailable

```lean
theorem shift_iff (k : ℕ) : InA242754 k ↔ S_oeis_a242754.T k
```

- `infinite_indices` · line 32 · unverified · axioms unavailable

```lean
theorem infinite_indices (h : H2) :
    Set.Infinite {k : ℕ | S_oeis_a242754.T k}
```

- `count_nth` · line 40 · unverified · axioms unavailable

```lean
theorem count_nth {k : ℕ} (hk : 0 < k) :
    Nat.primeCounting (nthPrime k) = k
```

- `infinite_moduli` · line 49 · unverified · axioms unavailable

```lean
theorem infinite_moduli (h : H2) :
    Set.Infinite {r : ℕ | S_oeis_a242755.T r}
```

### [`Salvage.lean`](lean/Salvage.lean)

**verified.**

- `OMA.SunInverse.gap` · line 35 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.SunInverse.gap (B : ℕ) : ∃ N, 3000 < N ∧ ∀ (p : ℕ), Nat.Prime p → p < N → B < N - p
```

- `OMA.SunInverse.shift_iff` · line 51 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.SunInverse.shift_iff (k : ℕ) : OMA.S_oeis_a242802.InA242754 k ↔ OMA.S_oeis_a242754.T k
```

- `OMA.SunInverse.infinite_indices` · line 60 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.SunInverse.infinite_indices (h : OMA.R_oeis_a242802_R1.H2) : {k | OMA.S_oeis_a242754.T k}.Infinite
```

- `OMA.SunInverse.count_nth` · line 69 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.SunInverse.count_nth {k : ℕ} (hk : 0 < k) : (OMA.S_oeis_a242802.nthPrime k).primeCounting = k
```

- `OMA.SunInverse.infinite_moduli` · line 77 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.SunInverse.infinite_moduli (h : OMA.R_oeis_a242802_R1.H2) : {r | OMA.S_oeis_a242755.T r}.Infinite
```

### [`verify.lean`](lean/verify.lean)

**verified.**

- `OMA.SunInverse.gap` · line 35 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.SunInverse.gap (B : ℕ) : ∃ N, 3000 < N ∧ ∀ (p : ℕ), Nat.Prime p → p < N → B < N - p
```

- `OMA.SunInverse.shift_iff` · line 51 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.SunInverse.shift_iff (k : ℕ) : OMA.S_oeis_a242802.InA242754 k ↔ OMA.S_oeis_a242754.T k
```

- `OMA.SunInverse.infinite_indices` · line 60 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.SunInverse.infinite_indices (h : OMA.R_oeis_a242802_R1.H2) : {k | OMA.S_oeis_a242754.T k}.Infinite
```

- `OMA.SunInverse.count_nth` · line 69 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.SunInverse.count_nth {k : ℕ} (hk : 0 < k) : (OMA.S_oeis_a242802.nthPrime k).primeCounting = k
```

- `OMA.SunInverse.infinite_moduli` · line 77 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.SunInverse.infinite_moduli (h : OMA.R_oeis_a242802_R1.H2) : {r | OMA.S_oeis_a242755.T r}.Infinite
```

## Beaten and unfiled work

- [`oeis-a242802.R1.H2.lean`](unfiled/oeis-a242802.R1.H2.lean) · unfiled · Proof attempt for oeis-a242802.R1.H2 · `OMA.R_oeis_a242802_R1.H2` · **rejected · contains sorry/admit, axioms outside the allowed set** · axioms Classical.choice, Quot.sound, propext, sorryAx · Unknown (no submission recorded)
