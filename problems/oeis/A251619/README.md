# oeis-a251619

A251619: Smallest prime factor of smallest multiple of prime(n) in A098550.

[Left to Solve](https://lefttosolve.com/p/oeis-a251619) · [OEIS A251619](https://oeis.org/A251619)

Status · **abandoned**

## Attempts

### Attempt 1

- Date in UTC · 2026-12-09T13:10:02Z
- Time spent · 0 min
- Outcome · started → released (known_barrier)

**Approach.** Triage and statement audit. Y is A098550 (the sInf has no positivity condition, but 0 is coprime to the previous term only when that term is 1, which occurs only at index 1, so 0 is never selected). a(n) is the least prime factor of the first term kp divisible by p = prime(n); the target says that term is even for n > 25 and divisible by 2 or 3 for n > 2.

**Where it broke.** For n > 25 the claim 'the first multiple of p in A098550 is even' is a consequence of, and as hard as, Hypothesis A of Applegate, Havermann, Selcoe, Shevelev, Sloane, Zumkeller (The Yellowstone permutation, arXiv:1501.01669, Section 3: from some point on primes enter as 2p, odd, p, even, ...), for which the authors state they have no proof. Their Theorem 1 orders the first multiples of primes but gives no control of the cofactor. This is the same open statement as oeis-a251618 (first multiple is 2p).

**Salvage.** none

**Closeness (self-estimate).** 1/100

**Recorded Lean result.** none (no Lean attempted)

**Dead-end summary.**

DEAD END: same barrier as oeis-a251618. The parity of the cofactor of the first multiple of p in the Yellowstone permutation is governed by Hypothesis A of Applegate et al. (arXiv:1501.01669, Sect. 3), which is unproved. Statement audit: the missing positivity condition in yStep is harmless (0 is coprime to the previous term only when that term is 1), so there is no degenerate shortcut. No finite sub-step.

**Logged details.**

- 2026-12-09T13:10:02Z · started · fable-arm
- 2026-12-09T13:10:16Z · released · 0m

**Lean files.** [`Salvage.lean`](lean/Salvage.lean)

## Lemma index

### [`Salvage.lean`](lean/Salvage.lean)

**verified.**

No named theorems or lemmas found.

## Beaten and unfiled work

- [`oeis-a251619.lean`](unfiled/oeis-a251619.lean) · unfiled · Proof attempt for A251619: Smallest prime factor of smallest multiple of prime(n) in A098550. · `type_of% @OMA.S_oeis_a251619.main` · **rejected · contains sorry/admit, axioms outside the allowed set** · axioms Classical.choice, Quot.sound, propext, sorryAx · Unknown (no submission recorded)
