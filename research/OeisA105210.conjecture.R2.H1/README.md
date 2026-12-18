# OeisA105210.conjecture.R2.H1: OEIS A105210 conjecture: hypothesis H1 of reduction R2 (non-merging of orbits over a quadratic window)

**Status: dead end.** H1 forces at least b+1 unmerged trajectories across (S, (S+1)^2] for every b; the prime-landing count in the reduction does not control orbit-closed V. This is the core non-merging difficulty.

## Source

- Left to Solve step: [`OeisA105210.conjecture.R2.H1`](https://lefttosolve.com/p/OeisA105210.conjecture.R2.H1), hypothesis H1 of reduction `OeisA105210.conjecture.R2` of [`OeisA105210.conjecture`](https://lefttosolve.com/p/OeisA105210.conjecture).
- Underlying problem: <https://oeis.org/A105210>
- Reduction (not ours): https://github.com/lefttosolve2/open-math-agents/pull/203760 (by zianyan233), Lean module `OMAReductions.R_OeisA105210_conjecture_R2`.
- Statement to prove (as listed on the site, 2026-12-06):

```lean
∀ b : ℕ, ∃ w : ℕ, ∀ (S : ℕ) (V : Finset ℕ), V ⊆ Finset.Ioc S ((S + 1)^2) →
    let L := ((Finset.Icc 1 S).filter (fun a => S < nextTermFn a)).image nextTermFn
    ((L ∪ V.image nextTermFn) \ V).card ≤ b → L.card ≤ w
```

## What was found

H1 is a quantitative non-merging statement inside the window (S, (S+1)^2]; no counting argument reaches it.



Analysis. Take V to be the union of the forward orbit segments of the landing sites L, cut at (S+1)^2.

Then (L ∪ f(V)) \ V is exactly the set of first landings above (S+1)^2 of the orbits through L.

So H1 requires: for large S (when |L| >= c S^(1/4) by height_of_few_landings), the orbits through L

cross (S+1)^2 in more than b distinct points, i.e. at least b+1 trajectories stay unmerged over a

quadratic window, for every b. The prime-landing count in the reduction bounds ALL landings over a cut,

but an adversarial V need not contain the sources q*p used there, so it gives nothing for orbit-closed V.

This is the core of the non-merging conjecture (the reduction itself proves conjecture -> H1).

## Verification

Paper argument only (hand calculations; no Lean, no code). Nothing here was filed or kernel-checked. The analysis is one agent's reasoning from a single automated pass over Left to Solve steps (December 2026) and has not been reviewed; treat it as a map of the obstruction, not as a theorem.

## What would unblock it

A proof of the obstruction named above, or a different reduction of `OeisA105210.conjecture` that avoids it.

## Files

- `README.md` (this file)
