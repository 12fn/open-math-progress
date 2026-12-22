SOUND WITH FIXES

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*

The five claims hold as stated. The fixes are to wording. The unbounded question (do such schedules exist for arbitrarily large n?) is still open, and RESULT.md does not claim otherwise.

## Reading under which the claims hold

- Single round robin, win 1, loss 0, ranking by points with ties. Only the next match need be announced before its result.
- A participant has a stake if, for the paper's admissible preferences and for every fixed belief strictly between 0 and 1 for each pair, winning strictly dominates losing in the first-order stochastic sense. "Strongly relevant" asks this of both participants at every reachable history.
- If only one participant needed a stake, the question is the paper's weak notion, which it already settles. If a player had to be able to change the comparison with the opponent in the same match, the certificates for 9 to 11 would not suffice: 11,231, 79,002 and 627,990 of their records have disjoint intervals for the two participants. The separate "mutual" certificates cover that stricter reading only for 4 to 8.
- Claims 3 to 5 use the same test. Claims 3 and 4 distinguish matches (a match counts once even if both participants lack a stake) from appearances (it counts twice).

## What I checked

**Source.** I read §§2, 6.1 to 6.4 and 7 of the journal article. The quoted open question after Theorem 13 is exact and §7 repeats it. §6.4 reports success for 5 to 8 players and no result at 9.

**Definition.** I checked by hand that the interval test equals the paper's definition, including ties, the match between the witness and the participant, and arbitrary beliefs. `definition.py` and `definition_biased.py` compute exact rank distributions with rational arithmetic on random adaptive continuations with 3 to 7 players and compare dominance with the interval test. They agreed on every case, including 342 participants without a stake.

**Claim 1.** I wrote `mychk.cpp` from the format in proof.md before opening check.cpp. It starts from the complete graph with zero scores, carries exact scores and remaining pairs through every relabeling, and requires merged states to be equal. All three certificates pass:

| n | internal records | leaf arcs | disjoint intervals |
|---:|---:|---:|---:|
| 9 | 77,541 | 13,600 | 11,231 |
| 10 | 481,484 | 58,762 | 79,002 |
| 11 | 3,208,256 | 251,626 | 627,990 |

The unfolded trees have 2^36, 2^45 and 2^55 complete histories, as they must. The mutual certificates for 4 to 8 also pass. The author's full check, rerun in a scratch copy, reproduced verified.log.

**Claim 2.** Every step checked by hand. The constants c and N do not depend on n. They come from a compactness argument, so no value is given. The repeated divisions number is bounded, and the adversary uses only the history, so it works against adaptive schedules. This claim rests on the paper proof alone.

**Claim 3.** Bound and constructions checked by hand for n at least 15. Exact enumeration of all positions for n = 3 to 6, and integer programs for n = 7 to 11 and 13, locate where the formulas start:

| n | most matches | most appearances | formula |
|---:|---:|---:|---:|
| 5 | 1 | 2 | 0 |
| 6 | 2 | 2 | 2 |
| 7 | 2 | 3 | 2 |
| 8, 9, 10, 11, 13 | formula | formula | 4, 4, 6, 6, 8 |

See EXTENSION.md.

**Claim 4.** All four bounds checked by hand. The fixed-order adversary was run on five kinds of order for n = 15 to 59, 100, 151. For the reserved player, exact optimization gives floor(n/2)-2 for n = 4 to 10. The author's rule attains it over every score vector and result for n = 4 and 6 to 15, and only the reserved player ever lacked a stake. The 0.52n-4 bound is for appearances. The folder proves no advantage of adaptive over fixed orders for matches, since (n-9)/2 is below floor(n/2)-2. EXTENSION.md proposes a proof of one.

**Claim 5.** Proof checked by hand. No stuck state among all positions for n = 3 to 6 in the hindsight argument. Both five-player histories were solved exactly: no online continuation, and a safe order for each of the 8 completions.

**completion.md.** Proof of the sufficient condition checked by hand, and 883 nontrivial random states meeting it were all winnable. The threshold for equal intervals agreed for up to 5 players and width up to 6. The two-counter game and the cohort bound showed no counterexample.

**Lean.** It proves the unit-segment witness lemma and the local length bound for adaptive trees on fixture lists, the score comparison arithmetic, and the finite dominance step. It does not prove the link to the paper's preference model, the certificates, the quadratic theorem, or claims 3 to 5. RESULT.md says this. No `sorry`; the axioms are the usual three.

## Required fixes

1. RESULT.md, replace

   > **Verdict — partial.** A strongly relevant schedule exists for **11 players**. There is also a general restriction on what a construction for arbitrarily large fields could look like. The existence question for unbounded fields remains unresolved here.

   with

   > **Verdict — partial.** Strongly relevant schedules exist for **9, 10 and 11 players**. Whether they exist for arbitrarily large numbers of players, the question asked in the paper, is **still open**. We do not know the answer for 12: our searches there were incomplete. We also prove a general restriction on what schedules for large fields could look like.

2. RESULT.md, replace "The accompanying `faithfulness.md` maps" with "The accompanying `lean/faithfulness.md` maps". The named file does not exist at the top level.

3. RESULT.md, replace

   > A match with two such participants counts twice for this comparison.

   with

   > A match with two such participants counts twice for this comparison. The bounds above do not show an advantage when each match is counted once.

   (If EXTENSION.md part 1 passes review, state that result instead.)

## Optional

extremal.md, after the theorem: "The formula is not valid for every small n: for five players the maximum is two appearances in one match."

## Which claims can lead a public page

- **Lead:** claim 1, "both players always have something to play for, up to 11 players", next to the sentence that arbitrarily large fields are still open. The paper reached 8.
- **Second:** claim 3. It is exact, short, and answers the paper's §7 suggestion to quantify relevant matches.
- **Third:** claim 5, with the five-player example.
- **Supporting only:** claim 2 (no explicit constant, long proof, no computer check of the main step) and claim 4.

## Not checked

- Prior work. My web search budget was used up, so I rely on prior-work.md, which itself reports gaps in Zenodo and OpenAlex.
- The search programs in discovery/, and any statement about 12 players beyond "inconclusive".
- The mixed-game tables in auxiliary/, except by rerunning the author's checker.
- The integer program results use floating-point HiGHS and have no independent certificate.
- No explicit values of c and N in claim 2.
