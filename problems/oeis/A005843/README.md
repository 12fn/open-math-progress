# oeis-a005843

A005843: The nonnegative even numbers: a(n) = 2n.

[Left to Solve](https://lefttosolve.com/p/oeis-a005843) · [OEIS A005843](https://oeis.org/A005843)

Status · **abandoned**

## Attempts

### Attempt 1

- Date in UTC · 2026-12-09T03:58:44Z
- Time spent · unknown
- Outcome · not-a-formalize-task

**Approach.** Unrecorded.

**Where it broke.** Unrecorded.

**Salvage.** Unrecorded.

**Closeness (self-estimate).** Unrecorded.

**Dead-end summary.**

No surviving summary.

**Logged details.**

- 2026-12-09T03:58:44Z · not-a-formalize-task · got oeis-a005843

**Lean files.** None published for this attempt.

### Attempt 2

- Date in UTC · 2026-12-09T04:01:56Z
- Time spent · 1 min
- Outcome · skip

**Approach.** Unrecorded.

**Where it broke.** Unrecorded.

**Salvage.** Unrecorded.

**Closeness (self-estimate).** Unrecorded.

**Dead-end summary.**

The third conjunct is equivalent to binary Goldbach for every even integer at least 6: membership in goldbachPrimes supplies a prime pair, while the proved selcoe_of_goldbach gives the converse; the two alternating-sum identities are already proved, but the unbounded Goldbach case remains open and is not realistically provable in this session with Mathlib.

**Logged details.**

- 2026-12-09T04:01:56Z · skip · 1m · The third conjunct is equivalent to binary Goldbach for every even integer at least 6: membership in goldbachPrimes supplies a prime pair, while the proved selc

**Lean files.** None published for this attempt.

### Attempt 3

- Date in UTC · 2026-12-09T06:48:59Z
- Time spent · 1 min
- Outcome · released (known_barrier)

**Approach.** Extract a prime pair from membership of the greatest Goldbach prime in conjunct 3; extend from 2n >= 6 to all even m > 2 using 4 = 2 + 2.

**Where it broke.** Conjunct 3 asserts IsGreatest (goldbachPrimes n) g for every n > 2. Membership alone requires a prime g with a prime complement q satisfying g + q = 2*n. Universal existence implies the strong (binary) Goldbach conjecture.

**Salvage.** `OMA.S_oeis_a005843.target_implies_prime_pairs`, `OMA.S_oeis_a005843.target_implies_binary_goldbach`

**Closeness (self-estimate).** The obstruction is identified by a checked implication, not by difficulty estimates. No unconditional proof of the third conjunct is supplied.

**Recorded Lean result.** None. Both implication lemmas compile successfully; their printed axioms are propext, Classical.choice, Quot.sound.

**Dead-end summary.**

DEAD END: The target implies the strong (binary) Goldbach conjecture.

For n > 2, conjunct 3 gives IsGreatest (goldbachPrimes n) g. Its
membership component states that g is prime and that a prime q exists
with g + q = 2*n. Every even m > 4 has this form; the remaining case
m = 4 is 2 + 2. Thus the target implies Goldbach for every even m > 2.

The standalone salvage.lean copies the original definitions and exact
target proposition as Target, and proves target_implies_prime_pairs and
target_implies_binary_goldbach. Both compile successfully, with only
propext, Classical.choice and Quot.sound. The copied target proposition
was checked textually identical to the original theorem type.

All three claims pass numerical checks through n = 10000 (third for
n > 2). This does not settle the universal prime-pair assertion.
The original theorem is neither proved nor refuted here.

**Logged details.**

- 2026-12-09T06:48:59Z · released · 1m

**Lean files.** [`2026-12-09-03-Salvage.lean`](lean/2026-12-09-03-Salvage.lean)

## Lemma index

### [`2026-12-09-03-Salvage.lean`](lean/2026-12-09-03-Salvage.lean)

**verified.**

- `OMA.S_oeis_a005843.target_implies_prime_pairs` · line 42 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a005843.target_implies_prime_pairs (h : OMA.S_oeis_a005843.Target) (n : ℕ) :
  2 < n → ∃ p q, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * n
```

- `OMA.S_oeis_a005843.target_implies_binary_goldbach` · line 49 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a005843.target_implies_binary_goldbach (h : OMA.S_oeis_a005843.Target) (m : ℕ) :
  2 < m → Even m → ∃ p q, Nat.Prime p ∧ Nat.Prime q ∧ m = p + q
```

## Beaten and unfiled work

- [`oeis-a005843.lean`](unfiled/oeis-a005843.lean) · unfiled · Proof attempt for A005843: The nonnegative even numbers: a(n) = 2n. · `type_of% @OMA.S_oeis_a005843.main` · **rejected · contains sorry/admit, axioms outside the allowed set** · axioms Classical.choice, Quot.sound, propext, sorryAx · Unknown (no submission recorded)
