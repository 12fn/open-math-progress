SOUND WITH FIXES

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*

> *The five-person example discussed below has been replaced by the referee's one-entry example. Its files are not published here. Notes in square brackets were added later.*

Both theorems are correct. I found no mathematical error in RESULT.md, proof.md, the checkers or the Lean files. Three things must change.

1. **The probability law is known, and closer to this problem than the notes say.** The exact distribution of the number J of indices k at which the first k of n bins hold k points is in Csáki and Tusnády (1972). Csáki's 1974 survey restates it as Theorem 5.3. The survey also derives 1 − 1/n as (5.17) and points to problem 12 of the 1970 Miklós Schweitzer competition. The notes credit only OEIS and random mappings. What remains new, as far as I can tell, is the identity |F^c| = 2J − 1.
2. **The monotonicity witness should be replaced.** One entry is enough, from three people to four, with a **unique** competitive profile before and after. No selection argument and no 42 cases are needed. The same example also rules out lotteries, which the draft lists as an open follow-up.
3. **The source's introduction already asserts the monotonicity failure without proof.** The notes do not mention this.

## Checks against the source (journal PDF, read directly)

| Point | Finding |
|---|---|
| Direction | "if one new agent shows up to share the bundle of bads, every old agent is weakly better off". For bads this means incumbents' disutility weakly falls. Matches. |
| Supply | The same bundle is shared, one unit of each bad. Matches. |
| What a selection picks | Definition 2: a rule is single-valued if F(Q) is a singleton of disutility **profiles**. Matches. The paper also requires rules to respect rescaling of rows. The proof does not use this, so it covers more selections. |
| Incomes | Definition 4: every agent earns at least 1 and prices sum to n. Matches. |
| Zero prices | Allowed only for a bad that someone has zero cost for (condition (3)). All costs here are positive, and the exclusion of zero prices in proof.md §1 is correct. |
| Efficiency | Automatic at these prices, so it is not an extra hypothesis. |
| Quotations | Both are verbatim (§5 after Theorem 1, end of §6). |
| arXiv:1608.01540 | The current version contains **neither** question. Only the journal text does. RESULT.md should say so. |
| Already proved in the source? | No. But §1 says that resource and population monotonicity "cannot be satisfied for any selection of the C rule, except in a local sense". That is offered as a consequence of discontinuity, with no proof. §6 then calls it a conjecture. This must be disclosed. |
| Second question | It is open-ended ("a simple random process", any n and m). Theorem 2 answers it for one model with two bads. "Settled" is too strong. |

## Recomputation (own code, exact rationals)

`solver.py` enumerates consumption supports and tests Definition 4 directly. It uses no bins, ranks or Lemma 6.

* `check_entry_own.py` finds 1, 1, 7 and 6 profiles for ABCD, CDE, ACDE and ABCDE, at exactly the listed prices. The values 5/7, 20/7, 7/24, 7/27, 7/120 and 7/30 are all confirmed. All 42 combinations fail, and they still fail using only the D, C and A inequalities.
* `check_edges.py` runs 2,000 random integer markets with n = 1 to 5, including ties and thresholds that land exactly on an integer. Condition (1) of proof.md always holds, and distinct prices always give distinct profiles. In generic cases the count is 2J − 1. In degenerate cases even counts do occur, for example rows (1,1),(1,2) give 2, so "up to null events" is needed.
* `sim.cpp` draws iid exponential costs for n = 2 to 8, with 200,000 to 400,000 samples each and full support enumeration. The frequencies match the formula (chi-square 1.19, 0.43, 0.70, 4.34, 6.27, 3.98, 3.42 on n − 1 degrees of freedom). No even count occurred.
* `recursion_and_smaller.py` checks the §5 recursion against equilibrium enumeration for n = 1 to 5, exactly, for uniform and random non-uniform bin weights. For n up to 59 the law sums to 1 exactly, P(J ≥ j) = n!/((n−j)! n^j), and E|F^c| = 2Q(n) − 1, where Q is Ramanujan's function.
* 1 − 1/n is specific to the uniform law. With n = 2 and P(U < 1/2) = 1/4, the probability of more than one profile is 3/8. The notes say this correctly.

Proof steps checked by hand and correct: the demand condition (1), zero prices, one profile per price, the split indicator (2), the telescoping sum, M = 2J − 1, the first-return decomposition, the Lagrange inversion including the l = −1 term, F = T, the final algebra, the change of variables for exponentials, and the recursion. For n = 1 the formula gives 1, as it should.

## A one-entry counterexample

`one_entry.py` certifies this and `OneEntry.lean` proves it. Costs are B = (7,13) and C = D = (12,13). A second agent A = (7,13) joins.

* Before entry the only competitive prices are (36/25, 39/25), and B's disutility is **175/36**.
* After entry the only competitive prices are (7/5, 13/5), and B's disutility is **5**, which is larger.

Equal ratios are not essential. Rows (35,65), (48,52), (60,40) joined by (30,70) also have unique profiles, and the (35,65) agent goes from 875/36 to 25. All conditions there are strict, so an open set of cost matrices works.

I found no obstruction with three people in total (17,122 matrices on exact grids, ties allowed). That is evidence only, not a proof.

## Lean and checkers

Everything compiles on a scratch copy with Lean 4.33.1, using only propext, Classical.choice and Quot.sound. There is no sorry and no native_decide.

**What Lean proves.** (a) For the four fixed five-person sub-markets, defined by real prices, bundles, clearing and individual optimization, no four competitive profiles satisfy the three inequalities. (b) For any nondecreasing integer path from 0 with a(n) = n, the number of rank crossings plus returns minus 1 is 2 × returns − 1. (c) The weighted bin recurrence has the stated closed form for all 1 ≤ j ≤ n.

**What Lean does not prove.** It says nothing about a general rule or selection (that step is prose). It does not show that the four markets have equilibria, so the theorem alone could be vacuous; the Python and the table supply existence. It does not link demand to the walk for general n, does not show that profiles are distinct, and contains no probability or exponential variables. lean/faithfulness.md is accurate except that it omits the existence point.

`OneEntry.lean` proves that B is strictly worse off in every competitive outcome after entry (`harmed`), and that both markets do have outcomes (`exists3`, `exists4`). It reuses the first part of the author's Entry.lean. To run it, copy it next to lean/check.sh in an empty directory and run that script.

[`OneEntry.lean` is now [lean/OneEntry.lean](../lean/OneEntry.lean), and `verify.sh` runs it.]

**Mutation tests.** All five are real rejections, but they only damage certificates, which the checkers recompute anyway. I also mutated the code. Five of six changes to the checkers were caught. The sixth reversed the final inequality and still passed with "0 of 42", because the reversed system also has no solution. So the 42 count alone does not test direction; the separate forced-price check does. Five of five changes to the Lean statements failed to compile.

## Required fixes

**R1. RESULT.md, opening paragraph.** The opening words are internal language, "settled" overclaims the second question, "two chores" is missing and n is undefined. [Replacement text applied in README.md.]

**R2. RESULT.md, "Proved." paragraph and the one after it.** [Replacement text with the one-entry example applied in README.md.]

If the five-person example is dropped instead, delete the last sentence, the 42-choice row of the table and the matching checker text. If it is kept as the main witness, the result is still correct, but the one-entry example must at least be stated.

[It was dropped.]

**R3. proof.md, start of §2.** Put the proof from the one-entry example first, and correct the statement of Theorem 1 and the paragraph above it. [Applied in [proof.md](../proof.md).]

**R4. Credit for the law. RESULT.md, "Evidence and limits", second paragraph.** The law must be credited to Csáki and Tusnády (1972), with Csáki's 1974 survey, Chang, Nef, Takács, Harris (1960) and the birthday interpretation. The new step is the identity |F^c| = 2J − 1. [Text applied in README.md and [PRIOR_WORK.md](../PRIOR_WORK.md).]

Citation note: (5.15) in the survey prints "=" where "≥" is meant. The printed values do not sum to 1, and (5.16) and (5.17) have "≥". I read the survey but not the 1972 paper, whose page was blocked.

**R5. proof.md, end of §4.** Say that the law of J is not new, that the derivation is included for completeness, and that the contribution is (3). [Applied.]

**R6. PRIOR_WORK.md.** Add Csáki and Tusnády, the survey and the 1970 Schweitzer problem, and reword the first paragraph. [Applied.]

**R7. RESULT.md, undefined terms.** Explain "splits" and "cuts" as profiles in which exactly one agent does some of both chores, and profiles in which nobody does. [Applied.]

**R8. RESULT.md, source paragraph.** Say that the arXiv paper does not contain either question. [Applied in PRIOR_WORK.md.]

**R9. RESULT.md, other wording.** Four corrections of wording, including a plain statement of whether Lean proves that the markets have equilibria. [Applied.]

**R10. Follow-up questions.** The draft asks whether a lottery over competitive profiles can protect everyone in expectation. The one-entry example answers this: no, because both profiles are unique. What stays open is whether population monotonicity can fail when a third person joins two. None was found in 17,122 markets of three people in total. [Applied in README.md.]

**R11. lean/faithfulness.md.** Add under Entry: "The theorem does not assert that the four predicates are satisfiable. That is checked in Python." [No longer needed, because `OneEntry.lean` proves that both of its markets have outcomes. lean/faithfulness.md says so.]

**R12. Packaging.** [A note on the draft's archive file, which is not published here.]

## Optional

* State E|F^c| = 2Q(n) − 1 ~ √(2πn). It follows at once and answers "how many on average".
* A common rate is only needed within each agent's own row. Different agents may have different rates.
* Add a mutation test that changes a checker inequality rather than a certificate.

## Not checked

* The 1972 Csáki–Tusnády paper itself, the papers by Chang, Nef and Takács, and the Schweitzer problem text. These are cited through the 1974 survey.
* Harris (1960) was confirmed only as a bibliographic record.
* The full list of works citing the 2019 paper. My own web searches found no proof of the conjecture and no equilibrium count law. I searched the full text of arXiv:1608.01540 (v1 and current), 1610.03745, 1702.00616, 1907.01766 and 2008.02753, and a talk by Bogomolnaia, for population monotonicity. Only reference titles came up.
* Kroer–Mehta–Nan, Mariotti–Wen, Garg et al. and the ORdos pages as described in PRIOR_WORK.md. [These entries are no longer listed there.] I did confirm the Ge table entries (0, 42, 46 and 56 percent).
* literature.py was read only in part and not run.
* Whether three people in total can ever give an obstruction.
