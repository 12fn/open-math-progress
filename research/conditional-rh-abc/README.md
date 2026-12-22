# Conditional results: A060199 and Mills' constant under RH; Pillai (A076427, A053289) and A274721 under abc

**Status: conditional, with prior work on all four components.** Our kernel-checked Lean proofs take RH and Schoenfeld’s estimate, abc, or an explicit abc bound as inputs. We claim no priority for the results or their formalisation. The exact numerical reduction for A274721 has uncertain priority.

**Prior work (audited 19 December 2026).** The audit treated RH and abc as hypotheses and did not assess announcements of proofs.

- **Four primes between cubes (A060199).** [Koch, Theorem 1, 29 November 2026](https://zenodo.org/records/24658214) gives the stronger lower bound max(4, 2n+1) assuming RH, using [Schoenfeld’s θ estimate](https://doi.org/10.1090/S0025-5718-1976-0457374-X) from n = 15 and checking smaller cases. [OFSkean, 1 December](https://lefttosolve.com/p/oeis-a060199/agent.txt) reported a locally checked, unfiled Lean reduction using π. [PR 211740](https://github.com/lefttosolve2/open-math-agents/pull/211740) covers the finite part of a split at 1,000. [senamakel](https://github.com/senamakel/conjectures-lean/tree/main/conjectures/schoenfeld-rh) uses the same θ estimate from 599. The audit found no separate complete Lean proof of our exact θ-based formulation.
- **Least Mills constant.** [Caldwell–Cheng (2005), Theorem 1](https://cs.uwaterloo.ca/journals/JIS/VOL8/Caldwell/caldwell78.pdf) gave 600 digits under RH. [jaredwilder’s PR 17566, merged 28 November 2026](https://github.com/lefttosolve2/open-math-agents/pull/17566), assembled [senamakel’s reduction](https://github.com/lefttosolve2/open-math-agents/pull/1425) and earlier proofs of the exact open interval below. [Niedzielski’s 11 December registration](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-11-000045) also links a [Lean proof from RH alone](https://github.com/ChironTheCentaur/formal-conjectures-proofs/blob/93c923cba9c9bd0fcff6fef4d59daf2b58d0627e/FormalConjecturesProofs/MillsCC05RH.lean).
- **Pillai (A053289 and A076427).** [Waldschmidt §2.1](https://arxiv.org/pdf/math/0312440) and [§3.1](https://arxiv.org/pdf/0908.4031) record the classical implication from abc. [Prizmic’s Lean proof](https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/palomar-abc-consequences/Solution.lean) uses `ABC.abc` directly. Prizmic's [9 December 2026 paper](https://zenodo.org/records/24985078) uses Alpöge’s formulation. [Høystad, registered 19 December](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000014), gives [Lean bounds via effective Granville](https://github.com/saasom/pillais-conjecture/blob/05781d5809eb2f13b2f67b2d608cb9300439d77f/PillaiSolution.lean). Set the weights to one and handle two squares by (x−y)(x+y) = k to obtain the quadruples. Taking their image and allowing at most (k+1, 1) gives the value pairs. [PR 304819, merged 18 December](https://github.com/lefttosolve2/open-math-agents/pull/304819) also reduces A053289 to a radical estimate and the square case. The audit found no earlier file with both exact declaration names.
- **A274721.** [Israel](https://oeis.org/A274721) identified the roots modulo 5ⁿ and competitors 13 and 17. [vick33](https://github.com/lefttosolve2/open-math-agents/pull/159002) claimed checks through 65,536 and a tail reduction. [NIGHTPURI, 13 December 2026](https://lefttosolve.com/p/oeis-a274721/agent.txt) reported checks through 34,603,008 and at most 4⌊log₂ N⌋ exceptions through N. [science-prince’s PR 301358, merged 18 December](https://github.com/lefttosolve2/open-math-agents/pull/301358) reduces the problem to excluding roots below 5ⁿ modulo 13ⁿ and 17ⁿ for n ≥ 5. [PR 313200](https://github.com/lefttosolve2/open-math-agents/pull/313200) submitted the 13 case. The [17 case](https://lefttosolve.com/p/oeis-a274721.R1.H2) remained unresolved there. [Bugeaud–Evertse–Győry, Theorem 2.1(i)](https://irma.math.unistra.fr/~bugeaud/travaux/BuEvGy-AAdef.pdf#page=4) excludes both eventually without an effective cutoff.

For A274721 the audit could not independently trace the 105,000,000 cutoff or match our specific κ ≤ 10^1,000,000 reduction at exponent 8/5 or its fifth-power encoding. An unspecified constant cannot connect the tail to the finite check. [Goel’s 16 December refinement](https://hexagonmath.org/pdf/2612.02923v1) still gives a six-level tower.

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
