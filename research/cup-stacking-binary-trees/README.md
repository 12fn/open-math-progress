# Cup stacking / frog jumping on complete binary trees

Final state, 2026-12-18 13:30 UTC.

## Status

**ROOT FOR ALL h: proved (computer-assisted, unrefereed).** All vertices: only h = 4, 5, 6. Conjecture 5.1 in full
(every vertex, every h >= 4) is NOT settled.

* **Theorem A.** The root of the complete binary tree T_h is a solvable target for every h >= 3 (also h = 0, 1; not h = 2).
* **Theorem B.** Every vertex of T_h is solvable for h = 4, 5, 6. (T_7: depths 0, 1, 3 only.)

Full statement and proof: `proof.md`. Rules used: one cup per vertex; a stack of size k may move onto a non-empty
vertex at distance exactly k; r is solvable if all cups can be brought to r.

## How the proof is organised

1. Shaving (Lemma 3.2, Theorem 3.3, Lemma 4.2): if the bottom 4 layers of T_h can be turned into stacks whose
   size + height = h ("a state of weight h"), they all jump to the root and T_h reduces to T_(h-4).
2. Mix Lemma (Lemma M): states for weights near h/2, placed in chosen proportions and paired across subtrees, give a
   state of weight h at level about h/4, provided an integer transportation problem on <= 24 nodes is solvable.
3. Explicit range: certificates give root-solvability for every 3 <= h <= 2020.
4. Step Theorem (Theorem 7.2): if near-uniform ("good") states exist for all weights in [1000, h), one exists for h.
   Pencil-and-paper proof (linear pairing rule + two-parameter correction of proportions + a rounding lemma) with
   finitely many exact rational inequalities (N1)-(N7). Base range [1000, 2007] is explicit.

## What is computer-checked (all by `checker.py`, plain Python 3, stdlib only, exact arithmetic)

    python3 checker.py all 14 quiet    # C2-C7: direct solutions h<=7, 123 shave certs, 86 base states, 2009 mix certs,
                                       # chain 3<=h<=2020, good states for 1000..2007, (N1)-(N7); < 1 s
    python3 checker.py all 14          # same, printing the certificate used for each h
    python3 checker.py asym            # C7 only
    python3 checker.py small           # C1: exhaustive T_0..T_3 (about 1 min)
    python3 checker.py allv            # C9: all target depths for T_4, T_5, T_6 (and T_3, parts of T_7)
    python3 checker.py expandmix mixc/mix_h41_0.json mixc/mix_h49_0.json mixc/mix_h61_1.json mixc/mix_h69_0.json
                                       # cross-check: mix certs expanded to explicit moves on T_12..T_19 and replayed
    (not included) stepgen.py 2021 12000   # sanity run of the Step Theorem recipe (needs OR-tools; log: stepgen_12000.log)

Data: `certs/` (direct + shave certificates), `certs_state/` (base states), `mixc/` (mix certificates),
`certs_allv/` (non-root targets), `asym.json` (constants and matrices of the Step Theorem).
Everything else (`cs.py`, `blocks.py`, `game2.py`, `driver.py`, `basegen.py`, `base2.py`, `mixgen.py`, `regen.py`,
`mkcert.py`, `mkstate.py`, `asym_*.py`, `lpx*.py`, `dyn.py`, `dbg*.py`, `qual.py`, logs, `base/`, `sched/`) is search
and exploration code that produced the certificates; it is not trusted and not needed to check the proof.

## Gaps and caveats (be suspicious here)

* Non-root vertices for h >= 7: open. Only an outline of how the same machinery would apply (proof.md, Section 10).
* The Step Theorem proof was written and checked by its author only, in one day. The correspondence between the
  quantities in the proof of Theorem 7.2 and what `check_asym` computes was re-read line by line once; an independent
  reading is needed before calling this a theorem in public. Tightest margins: (N5) minimum 0.000547 (must be >= 0),
  (N6) 1.61e-4 <= 2e-4, worst base-state deviation 1.89e-4 <= 2e-4.
* Lemma M is cross-checked by explicit replay only for four small certificates; for large h it rests on the written proof.
* The checker was mutation-tested (17 corruptions, all rejected) but not independently re-implemented.
* Novelty: no proof of the root case found in the thesis, Fay-Hurlbert-Tennant, Gregor et al., the MathOverflow
  thread, or two web searches; no systematic literature search was done.
* Nothing here is formalised in Lean.

## Update 2026-12-18 evening: Theorem A kernel-checked in Lean (`lean/`)
`Cup.theoremA : TheoremA` (∀ h ≥ 3, root of T_h solvable), standard axioms only, no sorry/native_decide; all 2009 mix,
123 shave certs, 86 base states, the chain 3..2020 and (N1)-(N7) evaluated by `decide +kernel`; Step Theorem proved.
Orchestrator: clean rebuild of all 46 files in scratch (9 min 36 s, ALL FILES CHECKED, 41 axiom lines all standard) and
read Cup/Defs.lean against the rules. Audit fixes (Osijek, checker asserts) in lean/fixes.patch.

## Update 2026-12-18 late: non-root targets (`allv2/`)
Theorem D: every vertex of T_h solvable for 4 <= h <= 14 (explicit move lists replayed). Theorem C: every vertex of
depth <= 14 solvable for every h >= 4 (paper lemmas + certificates; uses Theorem A/Corollary 7.3 for large h).
Theorem R: full conjecture reduces to export statements X(m, c). Open: depth > 14 for h > 14 (first: T_15 depth 15).
Orchestrator re-ran check.py, check.py explicit 16, mutate.py (1431/1431 rejected): all pass. Not in Lean.
