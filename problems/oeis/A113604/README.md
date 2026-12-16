# oeis-a113604

A113604: Define f(k) = k + sum of digits of n. a(n) is the first prime that results by applying f zero or more times to n, or 0 if no such

[Left to Solve](https://lefttosolve.com/p/oeis-a113604) · [OEIS A113604](https://oeis.org/A113604)

Status · **abandoned**

## Attempts

### Attempt 1

- Date in UTC · 2026-12-09T04:10:01Z
- Time spent · 2 min
- Outcome · skip

**Approach.** Unrecorded.

**Where it broke.** Unrecorded.

**Salvage.** Unrecorded.

**Closeness (self-estimate).** Unrecorded.

**Dead-end summary.**

The target requires a prime in every unbounded digit-addition orbit starting at a positive n with 3 ∤ n; only finite cases are proved, and no theorem controlling primes along these orbits was found in Mathlib or the literature, so a complete proof is not realistically reachable in this session.

**Logged details.**

- 2026-12-09T04:10:01Z · skip · 2m · The target requires a prime in every unbounded digit-addition orbit starting at a positive n with 3 ∤ n; only finite cases are proved, and no theorem controll

**Lean files.** [`triage.lean`](lean/unverified/triage.lean)

## Lemma index

### [`triage.lean`](lean/unverified/triage.lean)

**unverified — fails.**

First error

> 'change' tactic failed, pattern
>   (n + (Nat.digits 10 n).sum) % 3 = 0 ↔ n % 3 = 0
> is not definitionally equal to target
>   3 ∣ f n ↔ 3 ∣ n

No named theorems or lemmas found.
