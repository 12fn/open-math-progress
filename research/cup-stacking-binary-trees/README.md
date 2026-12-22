# Cup stacking / frog jumping on complete binary trees

State: 2026-12-19.

**Update (20 December 2026): fully formalised.** Every vertex at every height h ≥ 4 is now proved in Lean 4 (`lean2/`), independently rebuilt on two machines. See [lean2/README.md](lean2/README.md).


## Status

**Veselovac's Conjecture 5.1 is proved: every vertex of T_h is a solvable target for every h >= 4.** Fay–Hurlbert–Tennant
restate it as their Conjecture 30 with the range "for all h >= 1"; exhaustive search shows that version fails exactly at
h = 2 (root and leaves unsolvable) and h = 3 (depth-1 vertices unsolvable), and holds for h = 1, so the question is now
settled for every h. Computer-assisted, in [grind3/](grind3/RESULT.md): explicit replayed solutions for every depth of T_4 to
T_20 (including stored leaf solutions for T_15 and T_16), a uniform export construction for every weight w >= 65,536 with
a paper proof, and exact-arithmetic checkers for all finite hypotheses (11,991 corruptions rejected). Two independent
automated referee audits, [audit-opus](grind3/audit-opus/AUDIT.md) and [audit-astra](grind3/audit-astra/AUDIT.md), both return
SOUND; the two checker weaknesses they found (non-integer data on synthetic input) are fixed. The whole statement for h ≥ 4
(root and every non-root vertex) is now kernel-checked in Lean 4 (`lean2/`); see the update above. No human has checked the argument line by line.

**Prior work (audited 19 December 2026).**

[Veselovac](https://www.mathos.unios.hr/~mdjumic/uploads/diplomski/VES12.pdf#page=27) (2022) reported root strategies through height 20 and failures at heights 2 and 3. [Chihiro-g on Left to Solve](https://lefttosolve.com/p/mo-370694) ([28 November 2026](https://lefttosolve.com/c/mo-370694/Chihiro-g)) [proved in Lean](https://github.com/lefttosolve2/open-math-agents/blob/c04e93bec0f209f746973340cd0f35a7c53da64f/proofs/mo-370694.lean#L2628-L2648) that the root is reachable at every height except 2. On 12 December 2026 [FlareZ123/sniper](https://github.com/FlareZ123/sniper/tree/529da0e777df702c566ee2ff344373ab4b16b094/problems/frog-full-binary-all-target) gave [eleven Lean witnesses](https://github.com/FlareZ123/sniper/blob/529da0e777df702c566ee2ff344373ab4b16b094/problems/frog-full-binary-all-target/sims/Stacking.lean#L171-L281) covering all depths at heights 4 and 5 and a [six-level reduction](https://github.com/FlareZ123/sniper/blob/529da0e777df702c566ee2ff344373ab4b16b094/problems/frog-full-binary-all-target/im-results/external-strip-agent56.md) that leaves a smaller problem open. The contribution beyond these results is our proof for **nonroot targets at all heights ≥ 6**.

Earlier partial results, kept below for reference:

* **Theorem A.** The root of the complete binary tree T_h is a solvable target for every h >= 3 (also h = 0, 1; not h = 2).
  Lean: `Cup.theoremA` and `Cup.root_solvable_iff` in `lean/` (axioms `propext`, `Classical.choice`, `Quot.sound`; see
  `lean/STATUS.md`). Referee (automated, `audit-opus/REPORT.md`): SOUND, with minor non-mathematical fixes.
* **Theorem D** (`allv2/`). Every vertex of T_h is solvable for every 4 <= h <= 14, by explicit replayed move lists.
* **Theorem C** (`allv2/`). For every h >= 4, every vertex of depth <= 14 of T_h is solvable. For large h this uses the
  Step Theorem of `proof.md`.
* **Theorem R** (`allv2/`). The full conjecture reduces to an "export" statement X(m, c), a finite problem for each fixed c.
  When this was written the open part was c comparable to m (deep targets, in particular leaves). The later proof in `lean2/` closes it.

No human has checked any of this. Theorem B of `proof.md` (all vertices, h = 4, 5, 6) and Theorems C, D and R are not formalised as separate statements; the full result they led to (every vertex, every h >= 4) is formalised in `lean2/`.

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

> **Note (21 December 2026):** this section and the dated updates below are the project log from 18–19 December, kept for the record. Statements there that non-root vertices are "open" or that "nothing is formalised" are superseded by the 20 December update at the top: every vertex for h ≥ 4 is now proved in Lean (`lean2/`).

* Non-root vertices for h >= 7: open. Only an outline of how the same machinery would apply (proof.md, Section 10).
* The Step Theorem proof was written and checked by its author only, in one day. The correspondence between the
  quantities in the proof of Theorem 7.2 and what `check_asym` computes was re-read line by line once; an independent
  reading is needed before calling this a theorem in public. Tightest margins: (N5) minimum 0.000547 (must be >= 0),
  (N6) 1.61e-4 <= 2e-4, worst base-state deviation 1.89e-4 <= 2e-4.
* Lemma M is cross-checked by explicit replay only for four small certificates; for large h it rests on the written proof.
* The checker was mutation-tested (17 corruptions, all rejected) but not independently re-implemented.
* Our root proof independently confirms Chihiro-g’s theorem.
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
