# Mehiri's optimality conjectures for the parity-constrained four-peg Tower of Hanoi

**Standalone repo with paper draft:** https://github.com/12fn/mehiri-parity-hanoi

Source: E.-M. Mehiri, arXiv:2510.22361v2; Theor. Comput. Sci. 1088 (2026) 116283.

## Status (2026-12-19)

**All four conjectures are settled for every n. Conjectures 1, 2 and 3 are true and kernel-checked in Lean 4 for all n.
Conjecture 4 is false as literally stated at n = 2, 4; its corrected form has a computer-assisted proof for all n, refereed
by an automated agent and not formalised. No human has checked any of this.**

| Conjecture | Status |
|---|---|
| 1 (largest disc moves exactly once in every optimal solution) | **proved for all n, all four objectives; Lean-checked** (`lean/`, `Mehiri.conjecture1`). Paper proof: proof.md Theorems G, H, I; Section 10. Independently refereed (own BFS to n = 16): no error. |
| 2 (optima = a_n, b_n, c_n, d_n) | **proved for all n; Lean-checked** (`lean2/`, `Mehiri.conjecture2`). The lower-bound step and the symbolic certificate of proof.md Section 11 are re-implemented as Lean functions and proved sound; integer levels by `decide +kernel`, all further levels symbolically. Before formalisation: computer-assisted proof (`gate3/`), audited by two automated referees (`review/`, `review3/`, `audit-opus/`: SOUND WITH FIXABLE GAPS). |
| 3 (min{b_n,c_n,d_n} ≥ h⁴_n, n ≥ 7) | **proved for all n; Lean-checked** (`lean/`, `Mehiri.conjecture3`). Elementary. |
| 4 (number of optimal solutions) | **false as stated at n = 2, 4** (the formula for ν_d gives 3; the true value is 1, as the paper's own Table 2 has). **Corrected form: computer-assisted proof for all n** (`conj4/proof.md` reduces it to the uniqueness statement (U); `U/proof.md` proves (U) for n ≥ 7 with a finite certificate; exact computation covers n ≤ 30). Referee: `Uaudit/AUDIT.md`, SOUND with minor gaps. Not formalised; the (U) checker reuses the extraction's step engine rather than an independent one (`U/proof.md` Section 6). |

**Prior work (audited 19 December 2026).**

[Mehiri’s v1](https://arxiv.org/abs/2510.22361) (October 2025) asserted the [single largest-disc move](https://arxiv.org/pdf/2510.22361v1#page=6) within a false uniqueness claim and [optimality of the four recurrences](https://arxiv.org/pdf/2510.22361v1#page=4) without proving the intermediate positions necessary. [Version 2](https://arxiv.org/pdf/2510.22361v2#page=9) reopened both as Conjectures 1 and 2. [Remark 1 in v1](https://arxiv.org/pdf/2510.22361v1#page=10) left the Frame–Stewart comparison (3) open. [Table 2 and (63) in v2](https://arxiv.org/pdf/2510.22361v2#page=19) already give both exceptions to 4, with ν_d = 1 instead of the predicted 3 at n = 2 and 4. Our contribution is to prove 1–3, identify the contradiction in 4 and prove the corrected recurrence for all n.

All Lean theorems depend only on `propext`, `Classical.choice` and `Quot.sound`; rebuild and axiom output are in
`lean/STATUS.md` and `lean2/STATUS.md`.

## Provisos on the pre-Lean proof of Conjecture 2

These applied to the computer-assisted proof in `gate3/`. The Lean development in `lean2/` replaces items 1–3 and 5 (the
step and the certificate are proved sound in Lean, and the upper bounds are `A_le` etc. in `lean/`). What remains is
faithfulness of the Lean definitions to the paper (`lean/faithfulness.md`) and item 4.

1. The lower-bound step is defined by code (`gate3/gen.py: step`, about 150 lines, plus `gate3/h3walk.py`). The written proof
   (Proposition G3.2) covers the step as described in words; agreement of code and description was checked by reading and
   by brute force on every gate state for m ≤ 19 / m ≤ 16 (two independent implementations), not proved.
2. The all-n certificate runs that same function on symbolic values; that one run covers a whole residue class of n mod 6
   rests on the function depending on n only through parity and relative indices (code reading; identical traces at
   n = 30 + r, 36 + r, 48 + r, 1002 + r).
3. Two details of the symbolic backend (the value of 2^μ, anchor tower heights) are not pinned by the certificate's main
   comparison; they were verified by hand and against the integer backend.
4. No human has checked any of this. The two audits were done by automated agents (reports summarised in proof.md
   Section 11 and `gate3/derivation.md` Section 6; referee scripts in `review/` and `review3/`).
5. The upper bounds A_n ≤ a_n etc. for all n are Proposition 1 of the paper (simulated here for n ≤ 22).

## What is in proof.md

- Theorem A (all n): deletion lemma; largest disc moves 0, 1 or 2 times on a geodesic; exact gate recursion; boundary family.
- Theorems B, C, D (n ≤ 29 / 29 / 25, computer-assisted, exact), with cross-checks.
- Proposition F, Theorem G (all n): class-projection results. Theorem E (all n): Conjecture 3.
- Section 9: the Gate Lemma, the relaxations, ten false candidate lemmas, and (9.3) the structure found in the look-ahead
  relaxation that led to Section 11.
- Section 10 (all n): the anchor system. Proposition 10.1 (B_m ≥ β_m > 0.97 b_m), Theorem H (A_n = 2B_{n−1} + 1),
  Theorem I (Conjecture 1).
- Section 11: Theorem J (Conjecture 2), summary and provisos; details in `gate3/derivation.md`.

## Open gaps

1. Conjecture 2: no mathematical gap is known, but the proof is computer-assisted with the provisos above. To make it
   human-checkable: extract from `gen.py` the ~20 anchors per parity and the finitely many itineraries bounding each, as
   Section 10 does for five sequences; or formalise.
2. Conjecture 4 for n ≥ 26: not attempted beyond exact counts. Section 9.3 item 3 describes the block structure of the
   alternative optimal crossings, which is the likely source of the factors 2 and 3.

## Files

- `proof.md`: statements and proofs; every computer-assisted step with the script that reproduces it.
- `scripts/boundary.c`: exact distances and geodesic counts by the gate recursion (Theorems B, C, D).
- `scripts/check_boundary.py`, `scripts/candidates.py`: comparison with the conjectured values.
- `scripts/xcheck_boundary.py`: independent naive implementation against brute-force BFS.
- `scripts/upper_bound_sim.py`: simulates the paper's Algorithms 1–4 (upper bounds).
- `scripts/conj3_check.py`: finite checks for Theorem E.
- `scripts/theoremG_check.py`: finite checks for Theorem G.
- `scripts/anchor_a.py`: exact certificate for Theorems H and I (and comparison with the exact detours for n ≤ 29).
- `scripts/anchor_d3_check.py`: BFS sanity check of the three-peg facts used in Section 10.
- `scripts/bfs/`: plain BFS programs (pc4.c, conj1.c from the scouting run, count_bfs.py) and stored outputs.
- `scripts/out/`: outputs of `boundary`.
- `gate3/`: Theorem J: `derivation.md`, `gen.py`, `h3walk.py`, `closed_forms.py`, `cert.py`, tests and outputs.
- `review/`, `review3/`: scripts and outputs of the two independent referee runs (Section 10; gate3).
- `explore/`: exploration scripts, including the relaxations and the failed lemmas of Section 9, the anchor experiments (`anchsys.py`, `handsys.py`, `anchsys_validate.py`) and the Section 9.3 experiments (`need.py`, `vreg.py`, `vregc.py`, `vlook2.py`) (not needed for any theorem).

## Prior-work note (18 Dec)
the-omega-institute/trureturing screened arXiv:2510.22361 on 2026-09-20 (PR #9025) and did NOT take it ("not hour-tier formalizable without rebuilding Theorem 1"). No proof there as of 18 Dec.

## Update 2026-12-18 (evening): extraction of the Conjecture 2 step (`extract/`)

`extract/extraction.md` writes the lower-bound step as displayed mathematics (branches B1-B9 mapped to gen.py lines),
proves the symbolic-run lemma from the displayed recursion (Lemmas E4-E6), and gives a one-directional certificate:
20607 displayed inequalities A*2^k + C >= 0 (k >= 15) in `extract/anchors.json`, 123 attaining itineraries, 126
beta/obj inequalities. `python3 extract/check_extraction.py --gen` (stdlib, exact, does not import gen.py):
EXTRACTION CHECK: ALL OK (re-run by the orchestrator, 78 s). Provisos 2 and 3 above are removed. Proviso 1 is narrowed:
every case is hand-checkable, but completeness of the case list is still a machine enumeration (three independent
enumerations agree). gen.py's bound (betaB) is never needed. Proviso 4 (no human check) and 5 (upper bounds cited) stand.

## Update 2026-12-18 (evening): Conjecture 4 (`conj4/`)

Proved for all n: nu_a(n) = nu_b(n-1)^2; nu_c(n) = nu_b(n-1) (n even); nu_d(n) = nu_b(n-1) (n odd); the interleaving
lemma (factors 2 and 3). Conditional on Conj 2: every nu_x(n) >= conjectured value, and the corrected Conj 4
(nu_d(2) = nu_d(4) = 1) is equivalent to (U), uniqueness of the optimal crossing configuration for n >= 6.
(U) checked exactly for 6 <= n <= 30 (so corrected Conj 4 holds for n <= 30). (U) for n >= 31 is open.
Orchestrator re-ran cross 21 (identical output), check_cross on the n <= 30 run, interleave.py 11, firstleg.py 16: all OK.

## Update 2026-12-18 (evening): Lean formalisation (`lean/`)

Kernel-checked, standard axioms only, no sorry/native_decide (orchestrator: clean rebuild of all 13 files from an empty
olean dir in scratch, 66 s; definitions in Defs.lean/Puzzle.lean read against the paper: per-disc peg restriction,
classical top-disc rule, dist = least number of legal moves, topMoves = moves of disc n):
- `Mehiri.conjecture1 : Conjecture1` (all n >= 1, all four objectives, no hypotheses)
- `Mehiri.conjecture3' : Conjecture3`; `Mehiri.thmH` (A(m+1) = 2 B(m) + 1); upper bounds A_le..D_le (all n);
  deletion lemma; largest disc moves <= 2 times on a geodesic; B_n = b_n (n <= 9), A_n = a_n (n <= 10).
Conjecture 2 not formalised (plan in lean/conj2-plan.md, est. 4-8k lines). 2,945 lines in total.

## Update 2026-12-18 (late): Conjecture 2 kernel-checked in Lean, all n
`lean2/Mehiri2/Main2.lean`: `Mehiri.conjecture2 : Conjecture2`, using the unmodified `Conjecture2` from `lean/Mehiri/Defs.lean`.
Orchestrator check: clean rebuild from source in scratch, against my own clean rebuild of `lean/` (not the agent's oleans). EXIT 0, 0 errors, all 19 kernel runs built.
All 7 `#print axioms` lines are [propext, Classical.choice, Quot.sound]. Grep for forbidden constructs in `Mehiri2/`: none. The only `sorry` hits are in the unused `scratch/TMain.lean`, which is not imported.
Python generators only emit data tables; the kernel checks every entry (`checkStep`, `decide +kernel`). Levels ≥ 14 are covered by 6 residue checks plus `checkStep_shift`.
Status: Conjectures 1, 2 and 3 are Lean-verified for every n. Conjecture 4 is partial (see the conj4 update). The proof code is machine-checked but has not been read as human mathematics.

## Update 2026-12-18 (night): (U) for all n ≥ 7, which completes Conjecture 4 (computer-assisted, not Lean)
- `U/`, by the Fable prover:
  - a finite certificate (exact integers for n = 7..60, closed forms for all larger n) shows every optimal path passes through X;
  - rigidity Propositions 2.3 and 2.4 (on paper) then force the canonical crossing.
- Orchestrator re-runs: `check_U.py` CHECK U: ALL OK (107 s); `check_rigidity.py 22 11` ALL OK. `mutate.py`: MUTATION TEST: ALL MUTATIONS REJECTED (15 mutations, 2 controls), 1114 s.
- The blind Opus referee (`Uaudit/AUDIT.md`) found it SOUND as a computer-assisted proof, with nothing WRONG:
  - the rigidity inductions and deadlock arguments are SOUND;
  - Propositions 3.1 and 3.2 are SOUND;
  - the branch split is exhaustive, and the checker checks what the proof says;
  - independent BFS for n = 7..13 confirms every bound; symbolic and integer results agree for n = 36..60.
- Gaps:
  - G1: Corollary 5.2 under-cites its dependencies (Theorem I via (1.1), G, H, Proposition 10.1, Lemma 7.1, Lemma 3.1). This is bookkeeping.
  - G2 and G3: presentation.
  - G4: the step engine is copied from the extraction checker; an independent re-implementation or Lean version is still open.
