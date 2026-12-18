# oeis-a396363.R2.H1: OEIS A396363: hypothesis H1 of reduction R2 (a number below 4^k sharing its last k digits in two bases)

**Status: dead end.** Only bases (2,3) and (3,4) remain possible; the (2,3) case is a binary tree of 2^k residues mod 6^k and needs one with a representative in [3^(k-1), 4^k). Expected count (4/3)^k, but no construction or equidistribution argument found.

## Source

- Left to Solve step: [`oeis-a396363.R2.H1`](https://lefttosolve.com/p/oeis-a396363.R2.H1), hypothesis H1 of reduction `oeis-a396363.R2` of [`oeis-a396363`](https://lefttosolve.com/p/oeis-a396363).
- Underlying problem: <https://oeis.org/A396363>
- Reduction (not ours): https://github.com/lefttosolve2/open-math-agents/pull/128522 (by NOELOO6), Lean module `OMAReductions.R_oeis_a396363_R2`.
- Statement to prove (as listed on the site, 2026-12-02):

```lean
∀ k : ℕ, 101 ≤ k →
  ∃ m b c : ℕ, 0 < m ∧ m < 4^k ∧ SharesDigits m b c k
```

## What was found

Needs, for every k >= 101, a number below 4^k whose last k binary and ternary digits agree; only a density heuristic is available, no construction.



Analysis. A witness m < 4^k with k digits in base c forces c^(k-1) <= m < 4^k, so c <= 4 for k >= 101.

The pair (2,4) is impossible (reduction lemma two_four_residue), leaving (2,3) and (3,4).

For (2,3): the valid residues are m = CRT(sum e_i 2^i mod 2^k, sum e_i 3^i mod 3^k) over e in {0,1}^k,

i.e. 2^k residues mod 6^k forming a binary tree under k -> k+1. One needs a residue with representative

in [3^(k-1), 4^k). Expected number is about (2/3)^k * 2^k = (4/3)^k, but proving existence for every k

is an equidistribution statement about the CRT map with no visible structure (each lifting step has

exactly two children m + 6^k j and no monotonic control on size). For (3,4) the expected count is O(1).

No finite check covers all k.

## Verification

Paper argument only (hand calculations; no Lean, no code). Nothing here was filed or kernel-checked. The analysis is one agent's reasoning from a single automated pass over Left to Solve steps (December 2026) and has not been reviewed; treat it as a map of the obstruction, not as a theorem.

## What would unblock it

A proof of the obstruction named above, or a different reduction of `oeis-a396363` that avoids it.

## Files

- `README.md` (this file)
