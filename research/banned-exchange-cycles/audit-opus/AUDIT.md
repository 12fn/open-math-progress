SOUND WITH FIXES

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*

Referee: a Claude agent (Opus), 22 December 2026. No theorem broke. One sentence in a proof is false (the conclusion survives), and three statements in RESULT.md say more than is proved or leave out a reading that matters.

## Required fixes

**Fix 1. proof.md, Section 4, "Proof of 3" (false sentence).** The proof says that 0→1→3→0 and 0→2→1→0 are the only acceptable legal cycles. The cycle 0→2→1→3→0 is also acceptable and legal, before and after the change.

Replace

> The acceptable legal cycles are 0→1→3→0 and, after the change, 0→2→1→0. In each, one of agents 0 and 1 is worse than in the other, so the core goes from one to both, and agent 0's worst allotment falls from 1 to 2.

with

> The acceptable legal cycles are C = 0→1→3→0, E = 0→2→1→3→0 and, after the change, D = 0→2→1→0. Every two of them share agent 0, so an allocation contains at most one of them, and each of them blocks no trade. C blocks E: agent 0 gets 1 instead of 2, and agents 1 and 3 keep their objects. E blocks neither C (agent 0 would be worse off) nor D (agent 1 would be worse off). C does not block D (agent 1 would be worse off), and D does not block C (agent 0 would be worse off). So the core goes from {C} to {C, D}, and agent 0's worst allotment falls from 1 to 2.

**Fix 2. RESULT.md, "The question" (the reading decides the answer).** Remark 6 does not say whether a blocking group may use a banned cycle. If it may, every negative result here disappears (proof in [other-readings.md](../other-readings.md), item 1). The chosen reading is the natural one, because §3.3.1 of the source treats length limits in the same way, but the reader must be told.

After the sentence "Banned cycles may be used neither in an allocation nor by a blocking group." insert

> Remark 6 does not say whether a blocking group may use a banned cycle. We follow the paper's own treatment of length limits (§3.3.1), where blocking coalitions "are subject to the same length of allowed exchange cycles". The choice matters: if bans restricted only the allocations, the strong core would be the unrestricted one when that allocation is legal and empty otherwise, and strong RI, compared when both cores are nonempty, would hold for every F.

At the end of the same section add

> Remark 6 is in the published version. The only arXiv version, [2102.00167v1](https://arxiv.org/abs/2102.00167), does not contain it, and its examples are numbered differently.

**Fix 3. RESULT.md, Result 0 (minimality is too broad).** Three agents suffice for an RI-worst failure once two swaps are banned. Rule T in proof.md is such a case: ban (01) and (12), lists 0: 1 2; 1: 2; 2: 1 0, then 1: 0 2. The core goes from {(1,2,0)} to {(1,2,0), (2,0,1)}, and agent 0's worst allotment falls from 1 to 2.

Replace

> With three agents, strong RI holds whichever of the two 3-cycles are banned. So four agents are the minimum.

with

> With three agents, strong RI holds whichever of the two 3-cycles are banned. So four agents are the minimum when all swaps are legal. (If two swaps are banned, RI-worst can already fail with three agents: see rule T in `proof.md`.)

**Fix 4. RESULT.md, Verdict (too broad).** "Apart from a few structured exceptions" is proved only for the classes of results 1, 3 and 4. For arbitrary F at n = 4, 245 classes keep strong RI. The claim about one banned cycle also needs n ≥ 4: with three agents, banning one 3-cycle is harmless.

Replace

> For these precise readings the authors' expectation is right: apart from a few structured exceptions, banning specific exchanges breaks RI, and one banned cycle of length at least 3 is already enough.

with

> For this reading, and for the classes of bans in results 1, 3 and 4, the authors' expectation is right when n ≥ 4: only the exceptions listed there keep strong RI, and one banned cycle of length at least 3 is already enough for a sharp failure. For arbitrary F there are many more exceptions (245 of 44,832 classes at n = 4).

**Fix 5. RESULT.md, "Honest gaps" (missing scope).** The source studies three cores. Add the bullet

> * Everything here is about the strong core, and so also the Wako-core, which is the same for strict preferences. The ordinary core, where every member of a blocking group must gain, is not treated. The profile pairs behind result 1 are not sharp failures there.

## What I checked

**Source.** I read the published version (open copies at unipub.lib.uni-corvinus.hu/10235 and real.mtak.hu/202656; the publisher's site returned 403) and arXiv v1.
* The quotation of Remark 6 is exact.
* The definition of improvement in proof.md agrees with the paper's.
* The paper also uses the comparison "when both cores are nonempty".
* The credit to Schlotter, Biró and Fleiner is correct.

**Hand proofs.** I read every step.
* Theorem 1: Lemmas 1 to 3, the arc subdivision and both cases are correct for every n ≥ max(4, k), with idle agents added.
* Theorem 2, the hub family and arc bans are correct.
* Theorem 4: rules X, T and M and steps (A) to (G) are correct for every n ≥ 4, including swaps used as cycles in rule X and overlaps of size three.
* Corollary: correct. An arc lies in n−1 cycles of length 2 or 3, and C(n−1,2) > n−2 for n ≥ 4.
* Theorem 3, parts 1, 2 and 4 are correct. Part 3 needs fix 1.
* Blocking by a group and by a single legal cycle agree: split the group's trade into cycles; one of them contains a member who gains, and nobody on it loses.

**My own programs** (this folder; no code shared with [checks/](../checks)). `ref.cpp` uses the group definition of blocking.

| Statement | Range | Outcome |
|---|---|---|
| Theorem 1, profiles built as in the proof | n = 4: all 16,382 families; random families: n = 5 about 398,000, n = 6 about 60,000, n = 7 3,000 | sharp failure every time |
| Theorem 4, combinatorial step | n = 4: all 2^20 families | every family under the hypothesis violates T, M or X, except the 5 expected ones |
| Theorem 4, profile pairs | n = 4: every 16th family and all bans of fewer than 5 cycles; random: n = 5 60,000, n = 6 3,000 | failure confirmed every time |
| One banned swap | n = 4: all 65,536 profiles | core size 1 or 2; RI-best never falls; RI-worst falls; no sharp failure |
| One banned swap | random: n = 5 300,000, n = 6 20,000 | core size 1 or 2; both fall; no sharp failure |
| Hub family | random: n = 5 200,000, n = 6 15,000 | one core allocation, no falls |
| n = 3 | all 32 bans, all profiles | RI-best never falls; RI-worst falls exactly when two or three swaps are banned and both 3-cycles are legal |
| Result 5, second item | n = 4: all 44,832 classes (`exh.cpp`) | 245 and 245, the same classes |
| Result 5, first item | n = 4, 5, 6 (`witness_check.py`) | see below |

For the first item of result 5 I rebuilt the clauses from the author's witness profiles with my own core evaluator. All witnesses are real RI-worst failures (2,616 tests with random choices for the cycles that they leave open). The solver finds no further family at n = 4, 5, 6, and does find one when the exceptions are not excluded. My run trusts the solver's answer; the author's replayed proofs do not.

**Author's checks**, rerun on a copy: `run_all.sh` (now [verify.sh](../verify.sh)) passes in about 3 minutes. I did not run the `full` option; `exh.cpp` replaces it.

**Lean**, rerun on a copy: it compiles, with only propext, Classical.choice and Quot.sound. The definitions of blocking, allocation and improvement are faithful. The files prove
* the four-agent example (result 0);
* the two four-agent pairs P1 and P2, whatever the status of the other long cycles that occur in them;
* strong RI at n = 3 for the four possible sets of banned 3-cycles, with no swap banned.

No statement for general n is formalised. RESULT.md says so, and its Lean claims are accurate.

## What I did not check

* Novelty and the prior-work citations other than the source. My web-search quota was used up, and GitHub, Stack Exchange and the Pápai papers were not read. A separate prior-work audit is running.
* The numbers under Conjectures 1 and 2 beyond the ranges in the table, and the side observations in CONJECTURES.md (n = 5 and 6 counterexamples, the counts of local hubs, bans of swaps only).
* Wording and layout of `faithfulness.md` beyond the definitions.
