# Adversarial audit: minimum diagonal L tiled by the free Y hexomino is 280

**Verdict: SOUND WITH GAPS** (no error found; part of the lower bound not independently re-derived)

Auditor: Opus (independent referee). Date: 2026-12-20. All my code is in this folder: `yaudit.py`
(tile, board, CNF), `step1.py` (candidate list + panel check), `one.py` / `runall.sh` (one CaDiCaL 1.5.3 run
per instance via python-sat, with a hard `timeout`) and `runsat.py` (used for the tip lemmas). Raw outputs:
`candidates.txt`, `tips.out`, `rest.out`, `close.out`. I did not run any of the sweep's code (search.cpp,
rows.cpp and the rest). Everything below comes from my own encoding.

## 1. Board family and candidate list

- A grid L with diagonal reflection symmetry must have a square bounding box and a square notch at a
  corner on the axis, so it is L(W,w) = {(x,y) ∈ [0,W)² : x<w or y<w}, 1 ≤ w < W. The proof's argument for
  this is correct.
- Tile: a bar of 5 cells plus a bump on the 2nd cell. I generated the orientations myself: 8 distinct ones (free tile).
- My enumeration has area W²−(W−w)² ≡ 0 (mod 6) and area < 1680, which gives **611** boards (all with w
  even). After Reid's colouring test (each Y weighs ±2, so the board weight must be ≡ 2n mod 4) **418** remain.
  Both numbers match the sweep. I re-derived the colouring facts by hand: a horizontal Y weighs 2(−1)^y,
  and for odd W the board weight is w, so 4 | w is needed.

## 2. Upper bound (280 tiles at W=47, w=24)

`panel.txt` checked with my own code: 280 tiles, each one of the 8 orientations, pairwise disjoint,
contained in L(47,24), and their union is all 1680 cells. **Verified.**

## 3. Lower bound: my own SAT exclusion

The encoding: one variable per contained placement, exactly-one per cell (pairwise when there are ≤ 8
placements, sequential counter otherwise). SAT models are decoded and re-checked (none occurred, except
the tip controls).

**(a) The 9 arm-tip lemmas (cover 318 boards).** The lemma: if h ≥ r+4, every tile meeting the first r rows
of the arm tip lies inside the w × (r+4) tip rectangle. I checked this reasoning; it's correct. So
infeasibility of "exactly cover rows 0..r−1, at most once elsewhere" in that rectangle excludes every such board.
SAT gives **UNSAT for all nine** pairs (2,1), (4,1), (6,4), (8,1), (10,11), (12,4), (14,16), (18,19), (20,11).
As controls, (6,3), (10,10), (12,3), (14,15), (18,18) and (20,10) are **SAT**, so the lemmas are tight and the
encoding isn't vacuous. I independently recount that these lemmas cover exactly **318** of the 418 boards,
leaving **100**.

**(b) Whole-board SAT on the remaining 100** (60 s each):

- **63 / 100 UNSAT**, independently confirmed. By the sweep's own method buckets that is all 15 / 15 "M"
  (short notch), 37 / 44 "D" (the 7 misses are w=16, W = 41..59) and 11 / 41 "R" (for example (22,32),
  (24,25)–(24,33)). (2,4) is trivially impossible because no Y fits.
- **37 timed out** (no verdict): (16,41), (16,44), (16,47), (16,50), (16,53), (16,56), (16,59), (22,38), (22,44),
  (24,34)–(24,46), (26,34), (26,40), (28,35), (28,38), (28,41), (30,36), (30,38), (30,40), (30,42),
  (32,37), (32,40), (36,37), (36,38), (36,41) and (38,40).
- The four closest candidates, (36,41) with 276 tiles, (24,46) and (16,59) with 272, and (30,42) with 270,
  were re-run at 900 s. Results are in `close.out`; see the addendum below.

So 318 + 63 = **381 of 418** candidates are excluded by my own independent computation. The other 37, which
are the largest and closest to 1680, rest only on the sweep's two in-house implementations.

## 4. Review of the sweep's method for the uncovered 37

- The decomposition (top scan / bottom scan / exact-covered central strip, height 4 ≤ H ≤ 15) is correct.
  A tile spans at most 5 rows, so with H ≥ 4 no tile meets both processed regions. Every tiling decomposes
  uniquely into the three tile classes. The tile-assignment rule (minimum row = row being processed) is exhaustive.
- The "second computation" uses separate code, but it is **the same mathematical model** (two-ended scan
  plus strip join). It was written in the same session, possibly by the same model. That gives correlated-error
  risk: a shared conceptual slip (for example in the strip-join compatibility condition) would hit both. My
  SAT confirmations of some R-method boards ((22,32), (24,25)–(24,33) and others) are mild evidence that
  the R machinery isn't producing false NOs. Still, a bug that only surfaces at larger sizes can't be ruled out
  by me.

## Issues

| # | Location | Severity | Issue |
|---|---|---|---|
| 1 | cert/R.txt, cert/D.txt (w=16, W≥41); 37 boards listed in §3(b) | **Medium** | I could not independently re-exclude them: whole-board CDCL times out. They include the four closest candidates (areas 1656, 1632, 1632, 1620), which are exactly the cases that decide "280 vs fewer". They currently rest on the sweep's two implementations of one model. **Fix:** give them a genuinely different method: an off-the-shelf SAT with cube-and-conquer, a DLX/Knuth DLX2 run, or an ILP/LP bound, then compare. |
| 2 | RESULT.md "Trust level"; second.md | Low–Medium | "Independent second computation" overstates the independence. It is separate code for the same reduction, written in the same investigation (second.md admits this). Say "second implementation" instead. |
| 3 | RESULT.md "Trust level" | Low | Several certificate rows (R counts mod 2^64, trie node counts) are diagnostics that can't be checked by inspection. RESULT.md says this plainly, which is good, but it means the negative certificate is "replay the program", not a checkable proof object. |
| 4 | Scope (RESULT.md) | Info | The free-tile, asymmetric-tiling-allowed convention is the weakest assumption, so the lower bound also covers a "symmetric tiling required" reading. The upper bound is Sicherman's own panel. Both readings agree. |
| 5 | prior-work.md | Low | Priority is uncertain. The general (non-diagonal) L panel might contain a smaller symmetric shape; that wasn't checked. |

No counterexample or mathematical error was found. Everything I could independently recompute (611/418
enumeration, colouring reduction, panel, all 9 tip lemmas, 63 of the 100 individual boards) agrees with
the sweep.

## Addendum: 900 s runs on the closest four

All four, (36,41), (24,46), (16,59) and (30,42), **TIMEOUT at 900 s** (`close.out`). Plain whole-board CDCL
can't reach these sizes. Issue #1 stands: the decisive near-1680 cases have no independent confirmation from me.
