# oeis-a251417

A251417: Lengths of runs of identical terms in A251416.

[Left to Solve](https://lefttosolve.com/p/oeis-a251417) · [OEIS A251417](https://oeis.org/A251417)

Status · **abandoned**

## Attempts

### Attempt 1

- Date in UTC · 2026-12-09T13:09:06Z
- Time spent · 0 min
- Outcome · started → released (known_barrier)

**Approach.** Triage. Conjunct 2 (run lengths of A251416 equal gaps between prime positions of A098550, shifted by 5, for n > 12) says the run boundaries of the least-missing-number sequence coincide with the entry times of primes. Given the alignment at the prime 43 this is Hasler's remark: after A251416(30) = 18 the least missing number is always a prime and changes exactly when that prime enters, so primes enter the Yellowstone permutation in increasing order, each being the least missing number at its entry.

**Where it broke.** The target implies the conjecture of Applegate, Havermann, Selcoe, Shevelev, Sloane and Zumkeller (The Yellowstone permutation, J. Integer Seq. 18 (2015), art. 15.6.7) that the primes occur in A098550 in their natural order. That paper proves only that A098550 is a permutation and that every prime occurs; the order of primes (and any growth bound such as a(n) < c n) is stated there as open. Conjunct 1 (no singleton run after the 18th) additionally says two consecutive Yellowstone terms are never both the current least missing prime after that point, for which no argument is known either.

**Salvage.** none

**Closeness (self-estimate).** 1/100

**Recorded Lean result.** none (no Lean attempted)

**Dead-end summary.**

DEAD END: conjunct 2 is equivalent (given the base alignment at the prime 43) to: after A251416(30) = 18, the least missing number of the Yellowstone permutation is always prime and each prime enters exactly when it is the least missing number. In particular primes enter A098550 in increasing order, which is the open conjecture of Applegate et al. (J. Integer Seq. 2015); they prove only that A098550 is a permutation. Conjunct 1 is a further unproved claim about consecutive prime entries. No finite or elementary sub-step exists and nothing is reduced on main.

**Logged details.**

- 2026-12-09T13:09:06Z · started · fable-arm
- 2026-12-09T13:09:20Z · released · 0m

**Lean files.** [`Salvage.lean`](lean/Salvage.lean)

## Lemma index

### [`Salvage.lean`](lean/Salvage.lean)

**verified.**

No named theorems or lemmas found.

## Beaten and unfiled work

- [`oeis-a251417.lean`](unfiled/oeis-a251417.lean) · unfiled · Proof attempt for A251417: Lengths of runs of identical terms in A251416. · `type_of% @OMA.S_oeis_a251417.main` · **rejected · contains sorry/admit, axioms outside the allowed set** · axioms Classical.choice, Quot.sound, propext, sorryAx · Unknown (no submission recorded)
