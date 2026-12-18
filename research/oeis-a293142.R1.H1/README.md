# oeis-a293142.R1.H1: OEIS A293142: hypothesis H1 of reduction R1 (largest non-repunit base-3 circular prime is 7)

**Status: dead end.** Easy parts: 7 is in S 3; members have digits in {1,2} and odd digit sum. No covering congruence exists (rotations multiply residues by 3 mod divisors of 3^L-1), so the statement is conjectural (searched only to 12-13 digits in OEIS).

## Source

- Left to Solve step: [`oeis-a293142.R1.H1`](https://lefttosolve.com/p/oeis-a293142.R1.H1), hypothesis H1 of reduction `oeis-a293142.R1` of [`oeis-a293142`](https://lefttosolve.com/p/oeis-a293142).
- Underlying problem: <https://oeis.org/A293142>
- Reduction (not ours): https://github.com/lefttosolve2/open-math-agents/pull/98088 (by Ciphore), Lean module `OMAReductions.R_oeis_a293142_R1`.
- Statement to prove (as listed on the site, 2026-12-01):

```lean
IsGreatest (S 3) 7
```

## What was found

'largest nonrepunit base-3 circular prime is 7' is conjectural in OEIS (search to 12-13 digits only). Easy parts: 7 is in S 3; any member has digits in {1,2} (a zero digit rotates to the units place) and odd digit sum. No covering congruence: for q | 3^L-1 rotations multiply the residue by 3, so nothing is forced to vanish.

## Verification

Paper argument only (hand calculations; no Lean, no code). Nothing here was filed or kernel-checked. The analysis is one agent's reasoning from a single automated pass over Left to Solve steps (December 2026) and has not been reviewed; treat it as a map of the obstruction, not as a theorem.

## What would unblock it

A proof of the obstruction named above, or a different reduction of `oeis-a293142` that avoids it.

## Files

- `README.md` (this file)
