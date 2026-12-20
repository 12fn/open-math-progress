# Work log (UTC, 2026-12-20)

## 22:20

Read the cited Alm report (U.U.D.M. 2004:52) in the browser and by streaming it to pdftotext, especially §§1.1, 3.3, 4, 5.3.5, 6 and Table 1. No arXiv ID for this source in the shortlist or initial search. Verified the target strengthens the printed 2.817739, with 2.761 only an estimate. The 2.801160 threshold is the scout's. Only the two markdown files are present in scout. Read NOVELTY item 3 and checked Hernandez's December paper (Zenodo 24986341), particularly the forgetful automata precedent. No new bound verified yet. Plan to use the scout's oriented hub projection and test local geometric memory shapes as an alternative to a timed suffix. Aim for a small certificate and a Lean argument if feasible.

## 22:25

The radius-2,3 disk experiments missed the target numerically. Radius 4 worked but was large. Pruning low-impact states using only asymptotic incoming mass lost the transient startup path (numerical upper estimate went to 3). Injecting mass at the start during the transpose iteration fixed this. The search alternates rounding down remembered sets by deletion with Perron iterations. Only the output inequalities matter. First exact independent check.py passes on small.cert (target 2.799798) and medium.cert (2.795950), with one unit subtracted from the squared millionths numerator. Working on Lean for the smaller witness. All search diagnostics, including estimated eigenvalues, are exploratory only.

## 22:36

Lean 4.33.1 checked the 3,447-row proof at 2.799798 including existence of the hub-even limit. Only propext, Classical.choice and Quot.sound. The chart proof uses the actual triangular incidence choices, with forbidden sets for both vertex types. For stronger results switched to radius 6, expanding a pool of masks, considering subsets using a trie and pruning by estimated cost of switching to a second choice. This heuristic does not always improve the numerical estimate, and performed poorly with a small pool. Independent check.py accepted large.cert, produced with ./run ./refine 48000 20 trial.cert, at 2.794375. Planning to retain the quick and the strongest witnesses, drop intermediate files. Widened Lean lookup to 126 positions, split the larger kernel check by row blocks. Two exploratory olean builds exceeded 5 MB (removed). Replaced those layouts with groups packed into natural numbers, using small separate modules. Running the full check now.

## 22:44

Both final certificates replayed byte for byte under ./run ./reproduce. The independent Python checks passed. Six mutation tests per witness succeeded, including a wrong turn and an invented obstacle. Lean also rejected the changed root weight on the big table. Full large build is checking its last two groups. Rechecking the small proof with the wider table now. Wrote proof.md and lean/faithfulness.md. Rechecked Hernandez's archive notes in memory, citations, current arXiv records, OEIS data, MathOverflow and AI trackers. Relevant precedents and incomplete index access recorded in PRIOR_WORK.md. No dice improvement found in that search.

## 22:46

DONE. The large kernel run completed, including all 32 groups and Dice.Big.dice_upper at 2.794375. The compact proof also passed again with the final common checker. Both bounds and the connective limit reported only propext, Classical.choice and Quot.sound. The Lean mutation lemmas returned only propext. Reran both plain integer checks and mutations. A last DataCite/Zenodo query found the Hernandez paper and no matching dice result. Checked links to local sources and file sizes, removed compiled and replay artifacts, and left both reproducible witnesses and all Lean sources. See RESULT.md for the verdict, directions and scope.
