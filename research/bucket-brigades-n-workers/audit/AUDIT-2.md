# Third referee report (report 2)

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*
>
> *It is an edited copy: only paths, mentions of working files and notes on how the jobs were run were changed or removed. The folder `code/` is now `checks/`. `EXTENSION.md` of this referee is now Theorem 14 in [proof.md](../proof.md), and `EXTENSION.md` of the second referee is Theorem 13. The programs of the referee are not published. The checks of the page were changed after this report, among them every one in which a planted error was missed here.*

*Written by an AI referee (Claude) in a session of its own. It covers what was added after reports A and B.*

**SOUND WITH FIXES**

No theorem is false. The new proofs hold. Fixes 1 to 4 are needed, 5 to 10 are small.

| Changed part | Verdict |
|---|---|
| Thm 13(a) | Right. Start is in order, ties included; v_j < v_n is not needed; "no such line balances" also holds when all conditions are equalities |
| Thm 13(b) | Right; the proof covers only starts near one of the n-j points (fix 2) |
| Thm 13(c), n = 4 remark, limit ratio | Right; credit line wrong (fix 1) |
| Items finished in time 0 | Right for every cycle the file prints |
| (8,1,38,38,40) and the paragraph after it | Right |
| Bracket after Thm 11; last paragraph of section 6 | Right |
| Lemma 2 (d_n = 0), Cor 3(c), (d) | Right, z = 0 and strictness included |
| Constant in Thm 7 | Claim right; the reason given first is too short for "from every start" (fix 3) |
| End of 5b; credit in 5c | Right; volume, pages and DOI agree with Crossref |
| Opening, section 7 | One entry says too much (fix 4), two small points (fixes 5, 6) |
| RESULT.md, CONJECTURES.md | Right; wording (fixes 3, 7 to 10) |
| Fixes of referees A and B | All applied correctly, except the credit (fix 1) |

## Required fixes (old -> new)

**1. proof.md, after Theorem 13. The credit is not accurate.** The second referee's EXTENSION.md already has the family for all j, a short proof of (a), the attraction argument of (b) and the example (1,7,20,25,12).
OLD: `The family was suggested by the second referee; the proof is ours.`
NEW: `The family, a short proof of (a), the argument for (b) and the example (1,7,20,25,12) come from the second referee's report. Part (c) for every n >= 5 and the write-up are ours.`
RESULT.md, Credit. OLD: `The second family of traps was suggested by a referee of this work.`
NEW: `The second family of traps, with a short proof and the example (1, 7, 20, 25, 12), comes from a referee of this work.`

**2. proof.md, Theorem 13(b).** "All starts near it" includes starts near the other n-j-1 points of the cycle.
OLD: `(b) Take a start near A(T*).`
NEW: `(b) F is continuous, so a start near any other point of the cycle is near A(T*) after fewer than n-j items. So take a start near A(T*).`

**3. The constant 1.** Lemma 1 of [BBE99] is about eigenvalues. For v_1 > v_n it gives a root outside the circle. By the bracket after Lemma 2 (and the last row of the RESULT table) that means "not stable", which this file does not equate with "some start does not converge". The direct argument at the end of the proof does show the latter.
proof.md. OLD: `This follows at once from Lemma 1 of [BBE99] (v_1 < v_n is necessary): take v = (1+e,e,...,e,1) with small e > 0. It is not claimed as a result of ours.`
NEW: `For a stable balance this follows at once from Lemma 1 of [BBE99] (v_1 < v_n is necessary): take v = (1+e,e,...,e,1) with small e > 0. For "from every start", as the words are used here, see the lines at the end of the proof. It is not claimed as a result of ours.`
RESULT.md, item 3. OLD: `The 1999 paper shows that v_1 < v_n is necessary, so the condition cannot be weakened to v_1+...+v_{n-1} < c v_n with a constant c > 1.`
NEW: `The condition cannot be weakened to v_1+...+v_{n-1} < c v_n with a constant c > 1. For a stable balance this follows from the 1999 paper, which shows that v_1 < v_n is necessary; proof.md also gives lines in which some starts never settle.`
RESULT.md, table. OLD: `That c v_n with c > 1 is not enough follows from Lemma 1 of the 1999 paper`
NEW: `That c v_n with c > 1 is not enough follows, for a stable balance, from Lemma 1 of the 1999 paper; for "every start" see the end of the proof`

**4. proof.md, section 7, row check_model.py.** The program never tests (b), nor the single bounds in (c).
OLD: `path formula; Corollary 3; Theorem 7 on 400 random lines`
NEW: `path formula; Corollary 3 (a), (d), the bound on V in (c) and the converse ((b) and the single bounds in (c) by hand only); Theorem 7 on 400 random lines`

**5. proof.md, section 7, row check_second.py.** OLD: `1000 random lines, n = 2..10, all j,`
NEW: `1000 random lines, n = 2..10, all j (40 of them have n = 2, the trivial case outside the theorem),`

**6. proof.md, last line.** The sentence in section 6 on where four-worker cycles were found does rest on searches.
OLD: `Nothing above rests on them.`
NEW: `No proof above rests on them. The sentence at the end of section 6 on where extra four-worker cycles were found does.`

**7. RESULT.md, row "n = 4, other lines".** OLD: `Open, except where the root test, section 5 or Theorem 13 decides.`
NEW: `Open, except where the root test, section 5, Theorem 12 or Theorem 13 decides.`

**8. RESULT.md, Credit, date.** `24 December 2026` here, 23 December in CONJECTURES.md. Use the same clock in both.

**9. CONJECTURES.md, items 1 and 2.** The counts are right only without multiples (my count: 6,613 of 7,125; 13,480 of 14,630).
OLD: `all 6,613 such lines with integer speeds up to 20` NEW: `all 6,613 such lines with integer speeds up to 20 and no common factor`
OLD: `13,480 lines with integer speeds up to 20` NEW: `13,480 lines with integer speeds up to 20 and no common factor`

**10. Status lines** of proof.md and RESULT.md: replace the "not yet refereed" parts by what this reading covered. The same words stand in two rows of the RESULT table.

## What was checked

**Item 1, by hand and by my own exact event simulator, before opening the earlier reports.** Every step of (a), (b), (c). For j = n/2 the range in (ii) is empty and (iii) with m = 1 takes over, so y_{j+1} = 1 still holds. 4,000 random lines, n = 3..11 (1,700 with every condition an equality, 691 with ties among the first j, 2,785 with v_j >= v_n): period, output, time 1/W and n-j-1 items in time 0 exact; output = V exactly when all are equalities. 1,344 perturbed starts around every point of 300 cycles: exactly A(T) after two periods, then the factor v_j/v_n. (c): (v_3-W)/d tends to 2(n-4), which is 2 for n = 5; all conditions hold for n = 5..11 at d = 1/10, 1/50, 1/500 and fail for n = 4; the ratio tends to (n-2)/2^(n-3).

**Item 2, own program first.** (8,1,38,38,40): period 3, 2343/2375, worker 1 blocked on items 1 and 3, all item times > 0, exact Schur-Cohn passed, largest root 0.9963. The return matrix has spectral radius 0.902 and its 13th power has norm < 1. The start has x_2 = x_3, but no blocking decision is a tie. The other three cycles and (1,2,1,2) reproduced. Largest roots: 0.99958, 0.99966 (n = 4), 0.9876 for (4,1,9,8,10), 0.790 for (1,7,20,25,12). For v_1 = v_3, v_2 = v_4 the cubic K has a zero at x = 0 with non-zero slope, so the multiplier does fail near that corner.

**Item 4.** For v = (1+e,e,...,e,1) all roots lie outside the circle to first order in e, so this example is fine as well; the text just does not say so.

**Item 5.** All seven programs rerun clean with the printed numbers. 12 errors planted in scratch copies:
- check_second.py, 5 of 6 caught: wrong pairing in (iii), time-0 count, contraction factor, start, range of (ii). Not caught: conditions() made to accept every line, because the generator only makes valid lines. Harmless.
- check_four.py, 6 of 6 caught: start and blocking pattern of (8,1,38,38,40), sign in m_1, (9), min/max, a value of K.

**Item 6, searches in double precision.** 10 starts each (corners, block starts, random).
Stopping rule: settled = within 0.001 of the smallest gap at balance; at most 400,000 items; if not settled, look for blocking in the last tenth and for a distance that no longer shrinks.

| Conjecture | Lines | Lasting blocking |
|---|---|---|
| 1 (log-close to the corner, one-sided ties, integers) | 60,000 | 45 lines left over; run on to 3x10^8 items: all stop being blocked by item 2.2x10^7, then linear and slow |
| 2 (near a+c = 1+b, ties, integers) | 60,000 | none |
| 4 (n = 4, 5, 6 with 60,000 each; n = 7, 8 with 40,000 each; n = 10 with 20,000) | 280,000 | none; no line fails the root test |

No counterexample. Runs with no blocking in the last tenth were counted as linear and stable, not followed to balance.
**Item 4 of CONJECTURES.md can be proved:** EXTENSION.md, read by nobody else at the time of this report.

**Wording.** Nothing says or suggests that the 1996 or 1999 authors were wrong, and nothing reads as advice for real warehouses. Quotations checked against the page images of the 1999 paper (pp. 488-490) and the text of arXiv:2604.17127.

## Not checked
- The 1996 paper and the 1995 working paper. Novelty.
- The 9,000-line scan with 170 lines, and the counts of the exploration runs, except the two integer counts above. Item 3 of CONJECTURES.md and the "infinitely many cycles" question were read only.
- Parts of sections 2, 5 and 6 that did not change were read but not refereed again.
