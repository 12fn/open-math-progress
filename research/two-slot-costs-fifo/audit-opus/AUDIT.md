SOUND WITH FIXES

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*

The mathematics holds as stated. The fixes are wording and credit only. 22 December 2026.

## Reading under which the claim holds
Source: Epstein and van Stee, author PDF, 13 pages, read in full for sections 1.1, 2 and 4. The quotation "We conjecture that the lowest such value for w is 3." is exact and on p. 12.

| Point | Source | This work |
|---|---|---|
| slots | kappa = 1, replacement ratio w >= 1, no free rearranging (p. 2) | same |
| service | server problem: every request is served by moving a server (p. 2) | same, no bypassing |
| ratio | asymptotic worst case, additive constant allowed (pp. 1, 7) | same |
| start | online holds pages 0 and 1; offline setup cost absorbed in the constant (pp. 5, 7) | any distinct pair, same effect |
| FIFO | one queue over both slots, ignoring costs (p. 3) | alternates slots on misses, same rule |
| ratio of FIFO | max(2, 3(1+w)/4) (p. 3) | reproved |
| pages | lower bound uses 3 (p. 5) | lower bound 3, upper bound any number |
| "best" | among online algorithms; the adversary argument is for deterministic ones | deterministic, any memory |

Other readings. Paid voluntary moves change nothing: I checked the follower inequality a + d(p',q') <= b + d(p,q) by hand in all cases. Starting empty changes only the constant. With two page names nothing ever misses, so three are needed. Bypassing, free rearranging and randomised algorithms are different problems and are not covered.

## Checked by hand
* Lower bound. Requests always hit the missing page, so each step costs at least 1. Rows are followed forwards using the algorithm's actual choices. The offline path is then read backwards from any last entry. This needs only a predecessor for each entry of the successor row, so pruning is harmless. The algorithm's memory never enters, because both actions are checked in every row. Memory may be infinite, and the path may change with the horizon.
* Interpolation. In table B the only nonlinear term is (3/4)w^2 with a plus sign in D, so D lies below its chord. Tables L and A are affine. In D and E the term is -r'(w-l)^2, so D lies below its tangent. In C and T the comparison never uses the dear slot. The same predecessor is used in both columns, as required.
* Five names. One step involves at most two online pages, two offline pages and one request. The potential depends only on phase and equality labels, so a new injection at each step is legitimate. Two distinct outside pages, both labelled 2, are handled.
* The contradiction step works without assuming that OPT is unbounded.

## Checked by program (all new code in this folder)
* `myverify.py` rechecks all seven tables with exact quadratics in w over each whole range, without the endpoint or tangent shortcut. Counts agree: 32, 106, 6, 5, 320, 320, 800.
* `game.py` solves the full three-page game on offline cost vectors, with hits allowed. At w = 1, 4/3, 5/3, 2, 5/2, 3 the FIFO ratio is admissible and FIFO minus 1/200 is not. At w = 7/2, 4, 5, 6, 8 smaller ratios are admissible.
* `cycle.py` gives exact three-page values against the missing-page adversary. They equal max(2, 3(1+w)/4) at w = 1, 3/2, 5/3, 2, 12/5, 14/5, 29/10, 3, and are smaller than FIFO at every tested w > 3 (first tested 3.003).
* `words.py` computes exact ratios of cyclic rules for any number of pages. FIFO matches its formula at 14 weights from 1 to 100. The five-miss rule equals 1+2w/3 at every tested w from 2 to 100.
* A scratch copy of `replay.sh` (now [verify.sh](../verify.sh)) passes, and regeneration reproduces [certificate.json](../checks/certificate.json) and [Data.lean](../lean/Data.lean) byte for byte.

## Lean
There is no sorry, no added axiom and no native_decide. `boundary` proves, for every real w >= 1, both FIFO starting phases and any distinct starting pair, that some deterministic rule with arbitrary memory has an admissible factor below every admissible FIFO factor exactly when w > 3. `policy_upper` and `policy_lower` give 1+2w/3 for w >= 3. The model is lazy replacement on natural-number pages. Paid moves, empty starts and other page sets are paper arguments, and [faithfulness.md](../lean/faithfulness.md) says so. The prose does not overclaim.

## Required fixes
1. RESULT.md, "This confirms the proposed boundary. Read literally as a claim of a minimum, the conjecture is false. The result also excludes any return to optimality." The authors ask "where Fifo stops being the best", which is naturally the threshold. Calling them wrong is pedantic and unfair. Replace with:

   > This confirms the conjecture: FIFO stops being optimal at w = 3. FIFO is still optimal at w = 3 itself and is beaten for every w > 3, so 3 is the infimum of the losing weights and is not itself one of them. FIFO never becomes optimal again.

2. RESULT.md, verdict paragraph, "Its infimum is 3. There is no least losing weight. At 3 FIFO attains the optimal ratio 3." Replace with:

   > The threshold is 3, and at w = 3 FIFO still attains the optimal ratio 3.

3. RESULT.md, credit, "which already implies eventual loss". The source credits this fact to the 2003 paper. Replace with:

   > which also implies eventual loss. Epstein and van Stee credit the fact that FIFO is not optimal for sufficiently large w to the 2003 paper.

4. Only if the extension is adopted: the sentences in RESULT.md, proof.md, CONJECTURES.md and a working file saying that the optimal factor above 3 is undetermined must be limited to w > 18/5.

## Not checked
The 2003 paper itself (the CiteSeerX link returned a web page), Chrobak and Sgall's paper, and the prior-work searches, which I did not repeat.

`game.py`, `cycle.py`, `four.py` and `ext_lower.py` outputs above were produced with a virtual environment (numpy); the other scripts need only Python 3.
