# oeis-a243890

A243890: Primes of the form 2*n^2+38*n+17.

[Left to Solve](https://lefttosolve.com/p/oeis-a243890) · [OEIS A243890](https://oeis.org/A243890)

Status · **in progress**

## Attempts

### Attempt 1

- Date in UTC · 2026-12-09T04:16:49Z
- Time spent · unknown
- Outcome · no outcome logged

**Approach.** Unrecorded.

**Where it broke.** Unrecorded.

**Salvage.** Unrecorded.

**Closeness (self-estimate).** Unrecorded.

**Dead-end summary.**

No surviving summary.

**Lean files.** [`scratch.lean`](lean/unverified/scratch.lean)

## Lemma index

### [`scratch.lean`](lean/unverified/scratch.lean)

**unverified — fails.**

First error

> omega could not prove the goal:
> a possible counterexample may satisfy the constraints
>   a ≥ 0
> where
>  a := ↑(f n) / 4

- `square_identity` · line 7 · unverified · axioms unavailable

```lean
lemma square_identity (n : ℕ) : 2 * f n + 327 = (2 * n + 19) ^ 2
```

- `f_strictMono` · line 10 · unverified · axioms unavailable

```lean
lemma f_strictMono : StrictMono f
```

- `f_eq_521_iff` · line 14 · unverified · axioms unavailable

```lean
lemma f_eq_521_iff (n : ℕ) : f n = 521 ↔ n = 9
```

- `f_lower` · line 17 · unverified · axioms unavailable

```lean
lemma f_lower (n : ℕ) : 17 ≤ f n
```

- `f_mod_four` · line 20 · unverified · axioms unavailable

```lean
lemma f_mod_four (n : ℕ) : f n % 4 = 1
```
