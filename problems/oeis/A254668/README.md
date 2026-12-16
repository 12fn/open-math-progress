# oeis-a254668

A254668: Number of ways to write n as the sum of a square, a second pentagonal number, and a hexagonal number.

[Left to Solve](https://lefttosolve.com/p/oeis-a254668) · [OEIS A254668](https://oeis.org/A254668)

Status · **abandoned**

## Attempts

### Attempt 1

- Date in UTC · 2026-12-09T13:11:52Z
- Time spent · 0 min
- Outcome · started → released (known_barrier)

**Approach.** Triage. n = x^2 + y(3y+1)/2 + z(2z-1) iff 24n + 4 = 24x^2 + (6y+1)^2 + 3(4z-1)^2. Natural y, z force |6y+1| = 1 mod 6 and |4z-1| = 3 mod 4 (or z = 0), i.e. one-sided class conditions on two of the three squares.

**Where it broke.** Conjunct 1 is Conjecture 1.2(ii) of Z.-W. Sun's J. Number Theory paper on universal sums of polygonal numbers and is open: the one-sided conditions on the signs of 6y+1 and 4z-1 are not congruence conditions on the ternary form, so representation by the genus does not give them. Conjunct 2 needs a(n) >= 2 for all n > 125, which requires an effective lower bound for restricted ternary representation numbers; the class-number (Siegel) bound is ineffective. Step R1.H1 is both claims together, for all n.

**Salvage.** none

**Closeness (self-estimate).** 2/100

**Recorded Lean result.** none (no Lean attempted)

**Dead-end summary.**

DEAD END: Sun's Conjecture 1.2(ii) (JNT) plus an exact a(n) = 1 list. 24n + 4 = 24x^2 + (6y+1)^2 + 3(4z-1)^2 with natural y, z imposes sign (one-sided class) conditions on two squares that the genus of the form cannot detect, and the a(n) = 1 classification needs an effective lower bound a(n) >= 2 for n > 125. R1.H1 is the whole open core; R1.H2 is proved. No finite step.

**Logged details.**

- 2026-12-09T13:11:52Z · started · fable-arm
- 2026-12-09T13:12:11Z · released · 0m

**Lean files.** [`Salvage.lean`](lean/Salvage.lean)

## Lemma index

### [`Salvage.lean`](lean/Salvage.lean)

**verified.**

No named theorems or lemmas found.

## Beaten and unfiled work

- [`oeis-a254668.lean`](unfiled/oeis-a254668.lean) · unfiled · Proof attempt for A254668: Number of ways to write n as the sum of a square, a second pentagonal number, and a hexagonal number. · `type_of% @OMA.S_oeis_a254668.main` · **rejected · contains sorry/admit, axioms outside the allowed set** · axioms Classical.choice, Quot.sound, propext, sorryAx · Unknown (no submission recorded)
