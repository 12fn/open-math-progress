# mo-454454.R1.H2: MathOverflow 454454: hypothesis H2 of reduction R1 (linear diameter bound for m-tuple-transitive generating sets)

**Status: dead end.** H2 is the MO question itself outside n <= m+2. A counting argument shows it would be tight up to the constant (|S| ~ n^4 needs ~ n/4 factors for m = 4).

## Source

- Left to Solve step: [`mo-454454.R1.H2`](https://lefttosolve.com/p/mo-454454.R1.H2), hypothesis H2 of reduction `mo-454454.R1` of [`mo-454454`](https://lefttosolve.com/p/mo-454454).
- Underlying problem: <https://mathoverflow.net/questions/454454>
- Reduction (not ours): https://github.com/lefttosolve2/open-math-agents/pull/256918 (by bigdegenenergy), Lean module `OMAReductions.R_mo_454454_R1`.
- Statement to prove (as listed on the site, 2026-12-11):

```lean
∃ C : ℕ, 0 < C ∧
    ∀ (n m : ℕ) (S : Set (Perm n)), 3 < m → m + 2 < n →
      TupleTransitive m S →
      ∀ σ ∈ Subgroup.closure S,
        ∃ w : List (Perm n),
          (∀ π ∈ w, π ∈ S) ∧ w.prod = σ ∧ w.length * m ≤ C * n
```

## What was found

H2 is the MathOverflow question itself outside the trivial range n <= m+2: a linear O(n/m) word-length bound for every m-tuple-transitive set. For m = 4 a set S of about n^4 permutations needs at least log(n!)/log|S| ~ n/4 factors, so the bound is tight up to the constant and would be an optimal diameter bound for arbitrary 4-transitive generating sets; no short route.

## Verification

Paper argument only (hand calculations; no Lean, no code). Nothing here was filed or kernel-checked. The analysis is one agent's reasoning from a single automated pass over Left to Solve steps (December 2026) and has not been reviewed; treat it as a map of the obstruction, not as a theorem.

## What would unblock it

A proof of the obstruction named above, or a different reduction of `mo-454454` that avoids it.

## Files

- `README.md` (this file)
