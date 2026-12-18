# oeis-a216468.R2.H1: OEIS A216468: hypothesis H1 of reduction R2 (an exact census of exceptional primes below 198702900)

**Status: dead end.** A finite but infeasible kernel computation: about 1.1e7 primality proofs plus on the order of 1e10 compositeness facts; not provable without native_decide.

## Source

- Left to Solve step: [`oeis-a216468.R2.H1`](https://lefttosolve.com/p/oeis-a216468.R2.H1), hypothesis H1 of reduction `oeis-a216468.R2` of [`oeis-a216468`](https://lefttosolve.com/p/oeis-a216468).
- Underlying problem: <https://oeis.org/A216468>
- Reduction (not ours): https://github.com/lefttosolve2/open-math-agents/pull/234293 (by MBimrose), Lean module `OMAReductions.R_oeis_a216468_R2`.
- Statement to prove (as listed on the site, 2026-12-09):

```lean
letI : DecidablePred (fun p : ℕ => p.Prime ∧ ¬ ((∃ s ∈ Finset.Icc 1 (p/1260), ∀ i ∈ Finset.Icc 1 6, (p - i*(210*s)).Prime) ∨ (p % 180 = 7 ∧ p / 180 ≠ 0 ∧ ∀ i ∈ Finset.Icc 1 6, (p - i*(30*(p/180))).Prime))) := Classical.decPred _
  let exceptional : Finset ℕ := (Finset.range (198702899+1)).filter fun p =>
    p.Prime ∧ ¬ ((∃ s ∈ Finset.Icc 1 (p/1260), ∀ i ∈ Finset.Icc 1 6, (p - i*(210*s)).Prime) ∨ (p % 180 = 7 ∧ p / 180 ≠ 0 ∧ ∀ i ∈ Finset.Icc 1 6, (p - i*(30*(p/180))).Prime))
  exceptional.card = 312722 ∧ 198702899 ∈ exceptional
```

## What was found

H1 is a finite census over all primes below 198702900 that is far too large for a kernel-checked proof without native_decide.



Size of the computation. About 1.1 * 10^7 primes p <= 198702899 need a primality proof plus a witness

(six further primality proofs each). Each of the 312722 exceptional primes needs a refutation of every

step s in [1, p/1260] (up to ~157000 values of s, each needing a composite among six numbers), on the

order of 10^10 compositeness facts in total even after sieving by small primes, and the exact count

312722 needs every non-exceptional prime handled too. The statement is decidable in principle but not

by `decide` or any kernel-reducible certificate of feasible size.

## Verification

Paper argument only (hand calculations; no Lean, no code). Nothing here was filed or kernel-checked. The analysis is one agent's reasoning from a single automated pass over Left to Solve steps (December 2026) and has not been reviewed; treat it as a map of the obstruction, not as a theorem.

## What would unblock it

A proof of the obstruction named above, or a different reduction of `oeis-a216468` that avoids it.

## Files

- `README.md` (this file)
