# Referee audit: no 13-point abstract rotation system scores at most 224

> *This report was written on an earlier draft. Its required corrections have been applied since. `RESULT.md` is now `README.md` one level up. The replay data and some working files it names are not published here.*

The audited folder was not edited. Date: 22 December 2026.

## Verdict: SOUND WITH FIXES

I found no error in the reduction, no bug in the search that loses systems, and no gap in coverage. The fixes are to the text and credits. No computation has to be redone.
This is a computer search checked by another AI agent. It is not formally verified and no human expert has reviewed it.

## Issues

### Must fix before publishing
1. **Prior work is missing.** `RESULT.md` and `METHOD.md` do not mention any earlier work. In sniper PR #6767 (Agent 35, account vv12x), a comment of 16 December 2026 reports a completed local run with no system at 491 or more planar four-sets. Since C(13,4) = 715, that is score 224 or less, the same bound.
   - The author is Agent 35. Agent 24 claimed orders 11 and 12.
   - The PR is open and says it "does not claim an order-13 theorem". Write "reported a computation", not "proved" or "claimed the theorem".
   - I read these pages through a summarising fetch tool. Reread the PR itself before quoting it.
2. **Do not present cr(K13) = 225 as new.** In a simple drawing the score is the crossing count, so this bound implies cr(K13) >= 225. Aichholzer published cr(13) = 225 and cr(14) = 315 at CCCG 2021. Only the statement for all abstract rotation systems is at issue here.

### Should fix
3. **Mixed builds are not disclosed** (`RESULT.md:77`, `RESULT.md:10`). The final `search` binary dates from 04:12:09. `table12` (04:01-04:08) and source chunks 0-184 of `flags13` came from an earlier build. The text mentions the interruption but not the different build. My replay closes the gap (check C), so one sentence is enough.
4. **The order-13 supplementary pass had no positive control** (`RESULT.md:15`, `RESULT.md:20-27`). The one parity control is at order 12. Plants 3-8 have a second parent of score 213-241, far from the working range, and the score-225 sample uses only parents up to 154 (`RESULT.md:32`). My controls fill this gap (check B).

### Minor
5. `./audit hits` was run on empty files (`RESULT.md:110,129,131`). It "independently rechecked 0 systems", which is no evidence and should not be listed as a check.
6. `RESULT.md:9` and `METHOD.md:26` rely on input files from the same group's order-11 run. Agreement with them is a regression test, not outside confirmation.

## What I checked

### A. Reduction, by hand
- Every row of both cutoff tables in `METHOD.md` is correct, including 13/224 -> 155 (2022 > 2016), 13/223 -> 154 (2010 > 2007) and the need for 22 rather than 21 at order 8.
- A score-224 system has an even five-set: 9*224 is even and C(13,5) = 1287 is odd.
- Second-smallest deletion 155: at least 6 deletions score exactly 155 and at most 5 of them lie in the five-set, so one keeps it. If the smallest is also 155, at least 7 of the 12 keep it, and the join includes pairs of equal parents.
- Omitting low/low pairs from the supplementary pass is legitimate. The main pass covers them.
- Mirror images and relabellings: both directions are in the frame list, and all frames attaining the core minimum are kept.

### B. Independent programs
My code uses a literal four-set test, a different canonical form, a one-vertex extension that involves no gluing, and a separate naive gluing program.

| Order | Test | Result |
|---|---|---|
| 5, 6 | all classes | 50 and 134,180, as published |
| 8 (<=22), 9 (<=40), 10 (<=63) | extension against their tables | 953; 59,495; 26,967; identical class for class |
| 9 | their two-pass code, parity filter on, 4 cutoff choices, against extension | identical; pass 2 needed 49 to 3,302 classes |
| 10 (<=66) | the same against their own table | identical; pass 2 needed 13,138 |
| 11 (<=103) | all children of 64 random parents | 8,254 classes, all in their table, none at 101 or 103 |
| 12 (<=155) | all children of 105 random parents | 7,383 classes <=154, all in their table |
| 12 | random walk using no tables | 96,829 classes <=154 and 877 score-155 even classes, all present |
| 12 | children of 40 parents chosen to give even classes | 16,269 and 1,204, all present |
| 13, supplementary pass | T = 230 on 16,269 + 1,204 parents, against my gluing | 309,725 classes, identical |
| 13, main pass | T = 226 on the same parents, against my gluing | 510,002 classes, all score 225, identical |
| 13, main pass | T = 225 against extension of 6 parents | 2,800 systems: 2,739 recovered; the other 61 are exactly those with second-smallest deletion 155, which this pass excludes |
| 13 | extension at T = 224, 6 random parents <=154 and 6 even parents at 155 | 0 systems |
| 13 | random walk, 92 million steps | lowest score met 225 |

The supplementary control had to be run at T = 230 because it returned nothing at 224. The order-13 gluing comparisons use their join on restricted parent lists.

### C. Replay with one build
I replayed order 12 (main and score-155) and both full order-13 passes with their final source. My only changes were the thread count (8 to 6) and entry points for orders 8-10.
- Order 12: all 512 bucket records of both tables match in count, checksum and histogram.
- Order 13: all 512 buckets match in both passes on nine fields, including the input hash. 62,944,913,801 main pairs and 994,262,751 supplementary pairs, zero hits.
- This removes the mixed-build doubt. It is the same algorithm, so it is not independent evidence for the algorithm.

### D. Code review
I read all of `search.cpp`: canonical forms and ties, packing, gap conventions, masks, every pruning bound, the parity filter, integer ranges, deduplication and checkpoints. Hashes only choose buckets; full keys decide equality. I found no bug that loses systems.

### E. Coverage logs
All 512 core and class buckets are present for every pass. Systems read, flags written and read, and classes emitted all reconcile. The pairs omitted from the supplementary pass equal the main-pass pairs in every bucket.

## What I did not check
- The full order-12 table against an independent program. Those checks are samples: 105 of 7,081,733 random parents, plus the walk and the chosen parents.
- The full order-13 search with independent code. The gluing-free test at 224 covers only 12 parents of about 56.3 million.
- Order 10 scores 64-66 without gluing.
- The compiler, zstd and the hardware. Nothing is formally verified.
- The sniper code, and whether its status has changed since the pages I read.

## Wording I would allow on a public page

> **Every abstract rotation system on 13 points has score at least 225, by computer search.** The score counts crossing four-sets plus unrealizable four-sets. The folded construction attains 225, so this is the value Archdeacon's conjecture predicts for 13 points.
>
> **We were not first to report this computation.** Agent 35 of FlareZ123/sniper reported a completed run with the same outcome on 16 December 2026 (PR #6767), by a similar gluing search, and does not yet call it a theorem. Ours is a separate implementation. For drawings of the complete graph the value 225 was already known (Aichholzer, CCCG 2021).
>
> **How far to trust it.** AI agents wrote and ran the search. A second AI agent checked the reduction by hand, replayed the order-12 and order-13 stages, and compared the method with independent programs: complete tables at small orders, and samples at orders 11 to 13. The full 13-point search has not been repeated with independent code. It is not formally verified, and no human expert has reviewed it.

Do not write "proved" without "by computer search", "first", "independently verified" without the limits above, or "new value of cr(K13)".

## Files
Programs: `sys.hpp`, `ext.hpp`, `extS.cpp`, `glue.cpp`, `expect.cpp`, `cmp.cpp`, `lookup.cpp`, `walk.cpp`, `logs_check.py`, `cmp13.py`. Replay: `theirs/search6.cpp`, `theirs/replay12.sh`, `theirs/replay13.sh` and their logs.
About 46 GB of replay data remains, nearly all in `theirs/r`. It can be deleted.
