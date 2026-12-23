SOUND WITH FIXES

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*

> `proof.md` is now [`every-n.md`](../every-n.md), and `base/` is the rest of this page: `base/proof.md` is [`proof.md`](../proof.md). "Session 2" is sections 8 to 10 of `every-n.md` and the newest part of [`CONJECTURES.md`](../CONJECTURES.md). The referee's programs are in this folder, and those of the author in `checks-every-n/`. There `c6.jsonl.xz` is split into two parts, and `check_tree6.py` was changed after this report (see "Who checked what" in [`README.md`](../README.md)). The files `c5s.json` and `c6s.json`, the search program `chase.cpp` and the folder `work2/` are not published. The path "AUTHDIR" below is the folder with `check_tree6.py`.

Referee: an AI (Claude Opus), 23 December 2026. No human has read this or the proof. Scope: sections 8 to 10 of proof.md and everything that RESULT.md marks as session 2. Sections 1 to 7 were refereed earlier ([report](../audit-opus-every-n/AUDIT.md)) and are used here, not reviewed again.

**In short.** Theorem 33 is proved (computer-assisted). I found no gap in the one-page argument that makes the finite tree valid for every n. My own checker, written before I read the author's, accepts all five certificates. Everything in sections 8 and 10 is correct, apart from two wrong or incomplete sentences. CONJECTURES.md contains one false statement: the insertion family is described with the wrong arc, and as written it violates RI-worst at n = 8. No fix touches a theorem.

## 1. Definitions as I used them

* Each agent has a strict list of acceptable objects; its own object comes last. A *legal cycle* is a trading cycle that is not banned. An allocation is a permutation whose nontrivial cycles are all legal and in which everybody gets an acceptable object.
* A cycle *weakly blocks* an allocation if everybody on it gets something at least as good and somebody something better. Only legal cycles can block. *Core* here means strong core: no legal cycle weakly blocks. (A coalition that trades in several cycles blocks only if one of its cycles does.)
* An *improvement* of the object i: i moves up, or becomes acceptable, in lists of other agents. Nothing else changes.
* *RI-best / RI-worst*: the best / worst object that i gets in the core does not get worse for i. Both are required only when the cores before and after are nonempty. *Strong RI* is both.
* An arc is *usable* if some legal cycle contains it. A *hub family*: the legal cycles are exactly the cycles through one fixed agent.

These agree with `base/proof.md`. All my programs start from them.

## 2. Status of each claim

| Claim | Status |
|---|---|
| Rule K, 8.2, Corollaries 23, 24, 25 | proved |
| Lemmas 26 to 30 with their remarks | proved |
| Lemma 31 (splitting) | proved for x ≠ k; the text contradicts itself about x = k. I closed that case (fix 1) |
| Lemma 32 and the counterexample to contraction (8.5) | proved; the reason given for "F is harmless" is incomplete. I closed it (fix 2) |
| **Theorem 33** | **proved, computer-assisted**. Rests on Theorems 2 and 4 of `base/` and on the computation for n = 6 in `base/` (one leaf) |
| Corollaries 34 and 35 | proved. Corollary 34 also uses Proposition 22 (n = 7, a computer proof) |
| Lemmas 36, 37, 38 | proved (38 uses the computations for n = 4 to 7) |
| C2, C11, C12 are false at n = 7 | proved: two explicit families, confirmed by my programs |
| Insertion family (CONJECTURES.md) | **false as written, right as programmed** (fix 3) |
| Conjecture 1 | not proved, and the files say so |
| Other rows of CONJECTURES.md (D1 to D7, K⁺) | marked unproven there; not checked |

## 3. Theorem 33

**The step from a treated type to a banned pattern.** This is the only place where the finite tree could fail to cover every n. It holds. The argument at a node is about an arbitrary choice of different agents outside K. So once a type is refuted, or its subtree is contradictory, that type is banned for *every* choice of new agents outside K. Points I attacked:

* *A wildcard that equals an agent of K.* The author's pattern also covers this and needs the order condition for it. The condition is right: a type with a new place filled by an agent of K has fewer new places and was treated before. My checker does not need it. It stores each ban with the set K of its node and applies it only to agents outside that K. It accepts the certificates with this weaker knowledge, so the wider reading is not needed at all.
* *Circularity.* The types of a node are treated one after the other, and a child uses only the bans made before it. This is an ordinary case distinction "the first type in the list that is legal".
* *Forgotten agents.* The text allows a child to forget an agent. No certificate does so; my checker rejects any that would.
* *Agents outside the finite set, and cycles that leave it.* A rule instance is tested on markets where everybody accepts only arcs of the union digraph. The other agents accept nobody and nobody accepts them. So no cycle that leaves the finite set is acceptable, its legal status does not matter, and the failure found on the finite set is a failure for n agents.
* *Small n.* If the new agents do not exist, the case is empty.
* *Root.* L is the largest value of d, so every arc has a witness with at most L agents, and (∗) says that d(0→1) = L.

**The leaf for n = 6.** K = {0,…,5}, and all 30 arcs are on known legal cycles inside K. Restricting to the cycles inside K keeps "RI-worst never fails" (same padding). The computation in `base/` refutes, with failures of RI-worst only (function `witness_clause`), every family on six agents with all arcs usable that is neither full nor hub. So the hypotheses are met in exactly the reading that is used. In a full or hub family on K the arc 0→1 is on a legal cycle with 2 or 3 agents, against (∗).

**Theorem 4 of `base/`** is used only when every arc is on a legal cycle of length 2 or 3, which is its hypothesis.

**Two checkers.** Both accept everything.

| File | nodes | refuted types | my checker: clauses up to names, families | author's checker |
|---|---|---|---|---|
| c4.json | 11 | 102 | 25, 52 | accepts |
| c5.json | 41 | 2,652 | 256, 962 | accepts |
| c5s.json | 5 | 248 | 149, 606 | accepts |
| c6s.json | 30 | 13,484 | 1,849, 17,510 | accepts |
| c6.jsonl.xz | 349 | 227,184 | 3,599, 27,798 | accepts, 24,180 and 162,570 as in proof.md |

My clause counts are smaller because I identify more clauses that differ only by names. For each clause my program goes through every family on the union digraph that contradicts it and finds two markets, from the definition of the core.

**Damaged certificates.** `damage.py` gives the same damaged file to both checkers: a type removed (also at the root), a child removed, a false "already banned", all rule instances of a type removed, a conclusion removed, premise and conclusion exchanged, the patterns of two types exchanged, a child moved to the front, a child replaced by a copy of the root. The certificates contain no preference profiles, so "wrong profile" became "wrong clause".
| File | damaged copies | both reject | both accept | verdicts differ |
|---|---|---|---|---|
| c4.json (every place) | 828 | 816 | 12 | 0 |
| c5s.json (30 places) | 198 | 194 | 4 | 0 |
| c5.json (9 places) | 49 | 48 | 1 | 0 |
| c6.jsonl.xz (root only) | 5 | 5 | 0 | 0 |

The accepted cases are harmless and not errors: a child may be moved to the front if its subtree uses none of the bans made before it; the tree of the root is also a valid proof for a child with the same named agents, because the child knows more; and one removed conclusion left a clause that is still true. The author's own test (`mutate6.py` on c4) gives exactly the numbers in proof.md.

**Two weaknesses of the author's checker.** Neither affects the certificates; both are worth closing (fixes 4 and 5).

* All checks are `assert`. With `python3 -O` it accepts c4.json with a root type removed. I tried it: it prints OK.
* The leaf test does not check that the agents 0 and 1 are still among the named agents. After forgetting one of them the leaf would not be a contradiction. The certificates never forget an agent.

**Direct test.** `direct.py` draws families with every arc on a legal cycle of length at most 6 (minimal ones, long cycles only, with and without swaps, hub plus or minus one cycle, full minus one cycle). It finds a failure of RI-worst and verifies the two markets by plain enumeration of the core.
* n = 7: 3,000 families. n = 8: 3,000 families. Every one has a verified failure.
* n = 6: 40 families, among them 5 of each dense kind. Every one has a verified failure. I stopped two longer runs because the dense families are slow; the first of them printed no count. For n = 6 the certified computation in `base/` covers everything anyway.

`cegar.py` is harder on the theorem: a solver looks for a family, symmetric under a given group, that avoids every failure found so far.
* n = 6, rotation of 5 agents: no family is left after 571 candidates. n = 7, rotation of all 7 agents: none left after 939 candidates.
* n = 8, rotation of all 8 agents: more than 2,900 candidates, all fail. I stopped this run in very dense families, so it is not a complete search.
* n = 8, group of order 16 generated by (0123) and (4567): none left after 1,744 candidates.
* n = 8, rotation of 7 agents, one fixed: 2,393 candidates in the time limit, all fail. Not a complete search.

The full family (n = 4, 5) and the hub family (n = 4, 5, 6) never fail in an exact test (`hubfull.py`).

**The base computation.** I ran `check_usable.py 6` in a copy, with CaDiCaL: "168 witnesses verified, 409 cycles, 110617 clauses, refutation VERIFIED".

## 4. Sections 8 and 10

I read every proof line by line. `rules2.py` turns Rule K, Corollary 23, Lemmas 26, 27, 30 and 31 and the remark on reversed cycles into clauses, for all pairs of cycles on at most 6 agents (Lemmas 30 and 31: up to 7 and 8). `clause.cpp` checks them from the definition of the core: 396 clauses, 3,868 families, none fails. The configurations for Rule K were generated in a second way too (818 on at most 6 agents, same set). Corollaries 24 and 25 and Lemmas 28, 29, 32, 36, 37 and 38 were checked by reading only.

Example 8.5, exact test of both families: {(0 1 3 4 5 2), (0 1 4 5)} never fails; {(0 1 3 4 2), (0 1 4)} fails, and only at the object 4.

## 5. CONJECTURES.md

* **Z7** (23 legal cycles): no swap is legal, every agent has a two-way partner, RI-worst never fails. This refutes C2 and C12. I tested it twice: with a solver (`exact.py z7`; all improvements at once), and by going through *all* preference profiles without a solver (`z7full.cpp`).
  The second test covers 268,435,456 profiles and 6,694,109,184 single-agent improvements: no empty core, no failure. As no core is empty, every improvement is a chain of such steps. Control: with one of the 23 cycles left out, the same program finds 5,373,204 failures.
* **The family with 49 legal cycles**: no swap is legal, all 12 arcs at agent 0 are usable, RI-worst never fails. This refutes C11. Solver only (`exact.py star`), one call per object, encoding written by me.
* **The insertion family is described wrongly.** The text says that the path goes into "the last arc 2→0" of 0164532. That family fails at n = 8 for every object. An explicit failure, verified by enumeration (lists, best first): before 0: 7 1 6; 1: 0 2 6 7; 2: 1 3 7; 3: 7 1 2 4; 4: 3 7 2 5; 5: 7 3 6; 6: 5 7 4 0; 7: 0 1 2 3 4 5 6. Then object 0 moves to the front for the agents 2 and 6. The core goes from one allocation to two, and agent 0 falls from object 7 to object 1. The author's program `work2/ins.py` puts the path into the arc 3→2. That family never fails for n = 8 and 9 in my exact test, with the counts that the text states (no swap, 14 pairs not two-way, 21 unusable arcs). I did not repeat n = 10.

## 6. Required fixes

**Fix 1, proof.md, Lemma 31.**
Old: `So D = k i a ⇝ b ⇝ k (b = k is allowed only if stated otherwise; here b ≠ k). Let x′→x be an arc of D on the segment b ⇝ k (x′ = b and x = k are allowed). Suppose that`
New: `So D = k i a ⇝ b ⇝ k, and we assume b ≠ k. Let x′→x be an arc of D on the segment b ⇝ k with x ≠ k (x′ = b is allowed). Suppose that`
Old: `are legal, where ⇝ are segments of D (Q needs x ≠ k). Then the shortened cycle H = (i→b ⇝ k→i) is legal.`
New: `are legal, where ⇝ are segments of D. Then the shortened cycle H = (i→b ⇝ k→i) is legal. (If x = k, the same holds with P alone: in market 1 agent k accepts nothing, only P and possibly D′ remain, P blocks every allocation without P, and the core is {{P}}. Market 2 is unchanged.)`

**Fix 2, proof.md, section 8.5.**
Old: `*Why F is harmless:* only agents 1 and 5 have two successors, so only 3, 4, 0 and 2 can improve, and each of these four has a single possible object; in F/(4→5) the agent 4 can improve for 1 and has itself a choice between 2 and 0.`
New: `*Why F is harmless:* both cycles contain 0, 1, 4 and 5, so an allocation is one cycle or no trade, and any acceptable cycle blocks no trade. The objects 1 and 5 are wanted by one agent each (0 and 4). If 1 or 5 becomes acceptable there, no cycle was acceptable before, so nobody can fall. Agents 0 and 4 have one possible object each, and they get it in every core allotment as soon as a cycle is acceptable; an improvement keeps acceptable cycles acceptable. Agents 3 and 2 trade only in the long cycle. Suppose 3 moves up for 1, or 2 moves up for 5, and before that the core was only the long cycle. Then the short cycle was unacceptable or blocked by the long one, and this stays so, because 1 or 5 now likes the long cycle at least as much as before. In F/(4→5) the agent 4 can improve for 1 and has itself a choice between 2 and 0.`

**Fix 3, CONJECTURES.md, insertion family.**
Old: `put any simple path on the other agents into the last arc 2→0 of 0164532 and into the same arc of its rotations.`
New: `put any simple path on the other agents into the arc 3→2 of 0164532 and into the same arc of its rotations. (With the arc 2→0 instead, RI-worst fails at n = 8.)`

**Fix 4, checks/check_tree6.py, start of `main`** (after the docstring).
New line: `    if not __debug__: sys.exit('run without -O: every check is an assert')`

**Fix 5, checks/check_tree6.py, line 90.**
Old: `assert LL<=len(set(V))<=7 and all(`
New: `assert {0,1}<=set(V) and LL<=len(set(V))<=7 and all(`
(The agents 0 and 1 keep their names from the root, so this is the right test.)

**Fix 6, status lines.** Replace, do not add.
RESULT.md, line 3. Old: `Sections 1 to 7 of proof.md have been checked by a second AI (see the referee report). **Everything marked "session 2" was read by its author only.** No human has read any of it.`
New: `All sections of proof.md have been checked by a second AI (see the referee reports). The certificates of Theorem 33 were also accepted by a checker that the referee wrote independently. CONJECTURES.md is unproven and was checked only in part. No human has read any of it.`
RESULT.md, heading. Old: `## New in session 2, for every n ≥ 4 (read by its author only)` New: `## New in session 2, for every n ≥ 4 (checked by a second AI, not by a human)`
proof.md, note under "Session 2". Old: `and have been **read by their author only**. Sections 1 to 7 are unchanged. The remark about a second AI at the top of this file concerns sections 1 to 7 only.` New: `and have been checked by a second AI, not by a human. Sections 1 to 7 are unchanged.`
A working file. Old: `No second person or AI has read the argument.` New: `A second AI has read the argument and checked all five certificates with its own program. No human has read it.`

## 7. Wording for a public page

One sentence that is safe:

> For every number of agents [from four on; the words were added after the report, since the sentence is false for three agents]: if every ordered pair of agents lies on an allowed trading cycle of length at most 6, then the strong core respects improvements (in the strong sense defined here) only when nothing is banned or the allowed cycles are exactly those through one fixed agent. (Computer-assisted proof by an AI; a second AI checked the argument and re-checked the certificates with its own program; no human has checked it.)

Do not say:

* that the conjecture is proved, or proved "for all n", without the bound 6 in the same sentence;
* that no counterexample exists. Only this follows: one needs at least 8 agents and an arc whose shortest legal cycle has length at least 7;
* that it is a hand proof, or human-checked, or formally verified. **Lean proves none of session 2.** The Lean file in `base/` covers only the four-agent examples and one statement about three agents (so says `base/README.md`);
* that contraction "preserves" the property, or that C2, C11 or C12 are open;
* that the result answers a question of Biró, Klijn, Klimentova and Viana. The conjecture is the author's own;
* "banned" without saying that blocking groups may not use banned cycles either. In the other reading RI always holds.

**Is the step from 4 to 6 worth more than a paragraph?** No. The statement is the same with a larger constant, the method is the same tree with a larger certificate, and nothing suggests that it reaches every length: the author's search already leaves 72 types at the root for length 7. State Theorem 33 *instead of* Theorem 5, and mention the readable 11-node tree for length 4 in one line. What is new in kind is Rule K, and the two families at n = 7 that show why the natural route (C2, C11, C12) fails. Those are worth a short paragraph each to a specialist.

## 8. Not checked

* Conjecture rows D1 to D7 and K⁺, the solver statements in CONJECTURES.md, and the insertion family for n = 10.
* `check7.py` (Proposition 22, n = 7) and all of sections 1 to 7: earlier report.
* The prover `chase.cpp`: not trusted and not needed.
* Novelty and earlier literature: no web access in this audit.
* No permission was refused. The tool blocked three waiting commands (`sleep`); I used a background wait instead.

## 9. How to run

`core.hpp`, `clause.cpp` (g++ -O2 -std=c++17 -fopenmp), `tree.py FILE CLAUSE` (c6 must be unpacked to .jsonl; 6 minutes, 0.3 GB), `damage.py FILE CLAUSE AUTHDIR SAMPLE`, `rules2.py CLAUSE 6`, `exact.py z7 | star LOG | ins N | ins2 N | contr`, `z7full.cpp`, `direct.py n COUNT SEED`, `cegar.py n SECONDS GENERATORS`, `hubfull.py`. exact.py, direct.py, cegar.py and hubfull.py need pysat.
