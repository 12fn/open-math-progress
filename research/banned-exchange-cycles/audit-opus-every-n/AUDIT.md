SOUND WITH FIXES

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*

> `proof.md` is now [`every-n.md`](../every-n.md), and `base/` is the rest of this page: `base/proof.md` is [`proof.md`](../proof.md). The programs named here are in this folder, and those of the author in `checks-every-n/`.

Referee: an AI agent, independent of the author. No human took part. "RESULT.md", "proof.md" and "base/" are the files of the draft.

All theorems, lemmas and rules that are stated as proved hold. No counterexample and no gap was found. One sentence, in two files, claims more than is proved (fix 1). The other fixes are about wording.

## Required fixes

**1. "Equivalent" is not proved.** Conjecture 1 (`base/CONJECTURES.md`) assumes *strong RI*, which is RI-best and RI-worst. The boxed statement assumes only that RI-worst never fails. It implies Conjecture 1. The converse is not proved: a family that keeps RI-worst, violates RI-best, and has no agent with all its swaps legal would refute the boxed statement and not Conjecture 1. (For n = 4 to 7 both hold, since the computations use only RI-worst.)

RESULT.md, replace "So Conjecture 1 is equivalent to:" and the box below it by

> So Conjecture 1 is equivalent to:
>
> > If every arc is usable and strong RI holds, then some agent has all its swaps legal.
>
> It would be enough to prove this with "RI-worst never fails" in place of "strong RI holds". That version is formally stronger than Conjecture 1.

proof.md, end of 5.5, replace the paragraph "**Consequence.** ..." by

> **Consequence.** Conjecture 1 is equivalent to: *if every arc is usable and strong RI holds, then some agent has all its swaps legal.* It is enough to prove this under the weaker hypothesis that RI-worst never fails. We do not know whether that stronger statement also follows from Conjecture 1.

(The similar remark in section 3, "So Conjecture 1 is equivalent to ... strong RI holds and something is banned ...", is correct.)

**2. Not everything in sections 3 to 6 is a pure hand proof.** Theorem 8 uses the computations for n = 4, 5, 6 in `base/`. RESULT.md, replace "Theorem 9, Theorem 20 and the other results of sections 3 to 6 are hand proofs. They were re-read by their author, not by anyone else." by

> Theorem 9, Theorem 20 and the other results of sections 3 to 6 are hand proofs, except that Theorem 8 also uses the computations for n = 4, 5, 6 in `base/`. An independent AI referee has read them line by line and tested them with its own programs. No human has checked them, and there is no formal (Lean) proof of them.

**3. Status lines.** RESULT.md line 3, replace "No human and no second AI has checked it yet." by "A second AI has checked it (see the referee report). No human has." The last sentence of the note at the top of proof.md: "A second AI has read this file. No human has."

**4. State the reading.** Add to RESULT.md before the list of theorems:

> A banned cycle is not available to blocking groups either. If blocking groups may use banned cycles, RI always holds (`base/other-readings.md`). Strong RI, RI-best and RI-worst compare the cores before and after an improvement only when both are nonempty, and are defined in `base/proof.md`. Conjecture 1 is ours. It is not in the paper of Biró, Klijn, Klimentova and Viana.

## Optional

Rule P\*, first market: mention that cycles p→y…x→p may be acceptable and legal. They do no harm: y is on B, so no allocation that contains B contains one, and p would be worse off with y than with x.

## What was checked

**Source.** The published open copy (real.mtak.hu/202656) was read. The definitions of strong core (weak blocking), improvement, RI-best, RI-worst (p. 1945) and "conditionally" (both sets nonempty, p. 1945) agree with `base/proof.md`, restricted to strict preferences. Remark 6 (p. 1956) names restrictions that exclude specific cycles, and conjectures "additional negative results". It has no version of Conjecture 1. The meaning of the terms in the new files is that of the base page.

**By hand.** Every line of sections 1 to 6 of proof.md: rules X, T′, R, N⁺, SC, P\*; Theorems 5 to 9; the cut and resolution lemmas; steps (i) to (xi); Lemmas Λ and E; Proposition 10 (all cases, coinciding agents, uniqueness of each first core, membership in each second core); Lemmas 11, 12, 15, 19; Propositions 14, 16, 18 (14 and 18 are conditional, and say so); Theorem 20; Corollary 21. No cycle is assumed legal without a reason.

**"At least n/2 legal swaps".** Correct, also for odd n and in the tight case. Two agents that are not adjacent have at least n neighbours among n − 2 agents, so at least two in common. This gives connectedness and a 4-cycle. If all are adjacent, n ≥ 4 gives a 4-cycle.

**By computer, with programs written for this report** (`engine.cpp`, `eng.py`). Every failing pair is checked again in plain Python from the definitions. No code of the author is used.

| Program | Test | Result |
|---|---|---|
| `tree.py` | Theorem 5: reads the table in proof.md; completeness of the witnesses, order, and every implication for all statuses of the other cycles | 11 nodes, 102 different implications, 212 cases, no error |
| `n4.py` | n = 4: all 2^20 families | 245 classes of survivors; with every arc usable only the full family and the hub |
| `rules.py two` | X, T′, R, N⁺, SC: all pairs of cycles for n = 4, 5; random samples for n = 6, 7 | about 2.5 million cases, no violation |
| `rules.py p` | P\*, Λ, E, Proposition 10: all configurations with 3, 4, 5 agents besides p; random with 6 | about 220,000 cases, no violation |
| `sat.py` | Counterexamples to Theorems 5, 7, 9, 20 and Proposition 16, n = 4, 5, 6, over *all* families | none exists |
| `sat.py` | Conjecture 1 | none for n = 4, 5; n = 6 not finished (it is in `base/`) |
| `lemmas.py` | Lemmas 11, 12, 15, 19 with only the usable arcs that they ask for, n = 4, 5, 6 | none fails |

`sat.py` asks a SAT solver for a family, finds a failing pair in it, and excludes what the pair needs. It does not use the rules of proof.md. "None exists" trusts the solver (Glucose, no certificate kept). For n = 6 this covers all sets of the 409 cycles, not a sample.

**Proposition 22 (n = 7).** The encoding was read: usable arcs, the eight exceptions, the split by L, and the derivations in `make7.py` are right. `check7.py` was rerun in a copy under a 3 GB cap: all four cases (L = 4 to 7) VERIFIED, 146 seconds, 1.5 GB. The other checkers of the author (`check_tree4`, `mutate`, `check_sc` 4 to 6, `check_full3`, `check_squares`, `test_prop10`) also give the reported results.

**Lean.** Only `base/lean` exists. It covers nothing in these new results.

## What was not checked

* Proposition 22 with an independent program. A run of `sat.py` for n = 7 did not finish.
* The theorems for n ≥ 7 other than by the hand proofs, and by Proposition 22 for n = 7.
* The base page again (it has its own report), and whether the new results are already in the literature.

## Running the programs

Build `g++ -O3 -march=native -shared -fPIC -o DIR/engine.so engine.cpp` and set the environment variable `ENGINE_DIR` to DIR. `sat.py` and `lemmas.py` need python-sat: `sat.py N SECONDS`, `lemmas.py N SECONDS`, `rules.py two|p SEED SECONDS SIZES`.
