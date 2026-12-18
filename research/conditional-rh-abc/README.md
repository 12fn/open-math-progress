# Conditional results: A060199 and Mills' constant under RH; Pillai (A076427, A053289) and A274721 under abc

**Status: conditional.** **None of these results is unconditional.** Each Lean theorem below takes an unproved hypothesis (the Riemann Hypothesis, or a form of the abc conjecture) as an explicit argument. The Lean proofs are kernel-checked; the hypotheses are not proved, and the mathematics behind the RH and abc implications is mostly classical. What is new is mainly the Lean formalisation, plus (apparently) the reduction of A274721 to an explicit abc bound.

## Results

| Folder | Statement | Hypotheses of the Lean theorem | Lean theorem | Finite part |
|---|---|---|---|---|
| `oeis-a060199` | every n ≥ 1 has ≥ 4 primes in (n^3, (n+1)^3) (verbatim `OMA.S_oeis_a060199.main`, [OEIS A060199](https://oeis.org/A060199)) | `hRH : RiemannHypothesis` and `hSch : SchoenfeldThetaBound` (RH → \|θ(x) − x\| < √x (log x)^2 / (8π) for x ≥ 599; Schoenfeld 1976, Thm 10, a published theorem conditional on RH, not in Mathlib) | `Conditional.A060199.main_of_RH` | n = 1..8 in the kernel; `check.py` confirms n ≤ 300 and the Schoenfeld transcription on [599, 2.7e7] |
| `mills` | the least Mills constant lies in (1.3063778838, 1.3063778839) (Formal Conjectures `Mills.lower_bound_of_RH`) | `hRH`, `hSch` as above | `Conditional.Mills.lower_bound_of_RH`, `mem_Ioo_of_cubes`, `exists_isMills` | primality of 2521008887 and three gap checks in the kernel |
| `oeis-a274721` | for n > 1, a(n) = A034939(n) or 5^n − A034939(n) (verbatim `OMA.S_oeis_a274721.main`, [OEIS A274721](https://oeis.org/A274721)) | an abc bound **with an explicit constant**: c < κ·rad(abc)^(8/5) with κ ≤ 10^1000000 (integer form `ABC85 K`: c^5 < K·rad(abc)^8, K ≤ 10^5000000) | `OMA.A274721.Conditional.main_of_abc`, `main_of_abc85` | n ≤ 105000000 kernel-checked (an earlier agent's file, included) |
| `oeis-a076427` | Pillai: finitely many pairs of perfect powers differing by n (verbatim `OMA.S_oeis_a076427.main`), and the quadruple form (verbatim `OMA.S_oeis_a053289.main`) | `habc : type_of% @ABC.abc` (Formal Conjectures' abc statement, no constant) | `Conditional.Pillai.a076427_of_ABC_abc`, `a053289_of_ABC_abc` (and Mathlib-only `a076427_of_abc`, `a053289_of_abc`) | none needed |

Not standard hypotheses, stated plainly:

- **A274721 needs an abc bound with an explicit constant.** The non-effective `ABC.abc` only yields "finitely many exceptions", which is already unconditional (Ridout). Baker's explicit abc conjecture implies the hypothesis with κ = e^359 (Laishram–Shorey, Acta Arith. 155 (2012), Theorem 1); see `oeis-a274721/proof.md`. Known abc triples force only κ ≥ 1.69.
- `SchoenfeldThetaBound` is an input, not proved here.

## Prior work (credit)

- Prime between consecutive cubes under RH: Caldwell and Cheng, J. Integer Seq. 8 (2005), Lemma 5, from Schoenfeld, Math. Comp. 30 (1976), Theorem 10. "At least four primes" (A060199) under RH was not found stated; it is the same argument with the count kept, a routine strengthening.
- Mills' constant under RH: Caldwell and Cheng 2005. Known; the Lean proof is new.
- abc ⇒ Pillai: classical. Known; the Lean proof from Formal Conjectures' `ABC.abc` is new.
- A274721: the OEIS entry gives only a heuristic; no conditional result found.

## Verification

Every Lean file was re-checked for this release with Lean v4.33.1 and the pinned Formal Conjectures Mathlib (see the top-level README). No `sorry`, `native_decide`, new `axiom`, `implemented_by` or `extern`. Every listed theorem reports

    depends on axioms: [propext, Classical.choice, Quot.sound]

(full output in each `lean-check.txt`; A274721 takes about 65 s).

    cd $FC   # Formal Conjectures checkout with its Mathlib cache
    PATH=$HOME/.elan/bin:$PATH lake env lean <repo>/research/conditional-rh-abc/oeis-a060199/A060199.lean

`oeis-a076427/A076427_ABC_verbatim.lean` imports `FormalConjectures.Wikipedia.ABC`, which a Formal Conjectures checkout does not build by default. Compile its olean into a scratch directory and add it to `LEAN_PATH`:

    lake env lean FormalConjectures/Wikipedia/ABC.lean -o <dir>/FormalConjectures/Wikipedia/ABC.olean
    lake env bash -c "LEAN_PATH=<dir>:\$LEAN_PATH lean <repo>/research/conditional-rh-abc/oeis-a076427/A076427_ABC_verbatim.lean"

`A076427_ABC_verbatim.lean` proves by `Iff.rfl` that its local copy of the abc statement is exactly `ABC.abc`.

## Triage

`triage.md` records which other open statements were tried against RH, GRH or abc and why most were rejected (for example: RH gives prime gaps O(√p log p), Legendre-type intervals need 2√p; GRH cannot beat the parity barrier; abc gives finiteness only). It also lists statements that follow but were not formalised (A101349 from the cubes result; MO 504376 from abc).

## Files

- `oeis-a060199/`: `A060199.lean`, `proof.md`, `check.py`, `check-output.txt`, `lean-check.txt`.
- `mills/`: `Mills.lean`, `proof.md`, `lean-check.txt`.
- `oeis-a274721/`: `A274721_abc.lean` (about 10,700 lines), `proof.md`, `check.py`, `check-output.txt`, `lean-check.txt`.
- `oeis-a076427/`: `A076427_abc.lean`, `A076427_ABC_verbatim.lean`, `proof.md`, `lean-check.txt`.
- `triage.md`.
