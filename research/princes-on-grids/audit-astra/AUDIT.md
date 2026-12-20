# Adversarial audit of the grid construction

**Verdict — SOUND.** I found no counterexample or substantive proof gap for the theorem in [PROOF.md](../PROOF.md), lines 3–5. The closest call is `(N,n) = (16,15)`. The largest retained label is 23 and the smallest repair is 24. Every one of the 43 repairs across the 18 classes checks out. The finite cases and both nonexistence claims also pass independent verification.

I use ordered sizes `(N,n)`, zero-based coordinates `(row,column)`, exact Manhattan distance and an arbitrary subset of the allowed labels. Labelled vertices themselves must be covered. This offline review concerns the stated theorem. It does not establish historical attribution, novelty or the wording of the original conjecture.

## Section 5 for −1 ≤ d ≤ 3 and K ≥ 8

### Which lines really disappear? (lines 73–100)

Write ε = 2K−n, so K′ = K−ε. Here e = ⌊(d−1)/2⌋, x = K+e, Q = 2K+e−1 and P = 2K+d−e−2. The lower maxima are smaller by ε.

For d in order −1, 0, 1, 2, 3 the upper bounds on the B column from i ≤ ⌊Q/2⌋ are N, N−1, N−1, N−2, N−1. The A bounds are one smaller. Among A and B, only B at i = K−1 for d = −1 is lost. Its upper q equals Q, its lower q is 2K−1 > Q′, and its right branches require a column at least N. This loses just UL at distance 0.

For C put i = K+s. Being outside requires s ≥ e. Being needed requires s ≤ ⌊(d−e)/2⌋ since the smaller p is 2i−2. Let b = (K+s) mod 2. Substitute p = 2i−1−b above and p′ = 2i−2+b below. The candidate corner distances are

- t(UR) = d−e−2s−1+b
- t(LR) = d−e−2s−ε−b.

Discard negative values separately. This cancels K except for parity, proving the table reduction for arbitrarily large K. The following is my reconstruction. Each corner is followed by t. The numbers after the slash are the printed costs c = t+o in matching order, checked separately. The costs specify the offsets by subtraction.

| d | n | K even | K odd |
|---|---|---|---|
| −1 | odd | LR0 UL0 UR2 / 0 1 2 | UL0 UR0 LR1 UR1 / 0 1 2 3 |
| 0 | even | UR0 LR1 LR2 UR3 / 0 1 3 4 | LR0 UR1 UR2 LR3 / 0 1 3 4 |
| 0 | odd | LR0 UR0 LR1 UR3 / 0 1 2 5 | UR1 LR2 UR2 / 1 2 3 |
| 1 | even | UR0 LR1 / 0 1 | LR0 UR1 / 0 1 |
| 1 | odd | LR0 UR0 / 0 1 | UR1 / 1 |
| 2 | even | UR0 UR1 LR2 / 0 2 3 | LR0 LR1 UR2 / 0 2 3 |
| 2 | odd | UR0 LR1 UR1 / 0 1 2 | LR0 UR2 / 0 2 |
| 3 | even | UR0 / 0 | LR0 / 0 |
| 3 | odd | UR0 / 0 | none |

No line is missing or extra. For example, d = 3 with both n and K odd leaves only s = 1, b = 0. Both distances are −1, explaining the empty entry.

### Geometry and endpoint risks (lines 80–85, 102–104)

For an upper target (r,j), P−p = r+N−1−j and Q−q = r+j. Below, P′−p = n−1−r+N−1−j. The missing C centres lie strictly left of the grid and the missing B strictly right, so the required branch inequalities hold throughout. All shells have t ≤ 3, and both halves have at least seven rows. Thus even the endpoints belong to the correct half.

Measure a target by inward vertical and horizontal displacements a,b from its corner, a+b=t. By reflection the distance to the prescribed repair is always

`(n−1−a) + |N−1−o−b| = D−t−o`.

Indeed b+o ≤ t+o ≤ 5 ≤ N−1 since N ≥ 15. This also proves the formula at a=0, b=0 or t=0. The offsets are 0 through 2, distinct within each corner. LR repairs occupy row 0. UR and UL occupy opposite ends of row n−1, with columns ≤2 and ≥N−3 respectively. The two boundary rows are disjoint from the pattern rows.

### Can a repair collide with a retained label? (lines 102–114)

At d = −1, A at i = K−1 fails both left tests, B there is lost, and C fits only through K−2. At d = 0,1,2 the retained indices are at most K−1. At d = 3 they are at most K. The largest possible value at index i is 3i+2. Subtracting each class's largest cost from D = 4K+d−2−ε gives these safe bounds.

| d | Retained maximum at most | Repair minimum at least | Guaranteed difference |
|---|---:|---:|---:|
| −1 | 3K−4 | 4K−7 | K−3 |
| 0, n even | 3K−1 | 4K−6 | K−5 |
| 0, n odd | 3K−1 | 4K−8 | K−7 |
| 1 | 3K−1 | 4K−3 | K−2 |
| 2 | 3K−1 | 4K−4 | K−3 |
| 3 | 3K+2 | 4K | K−2 |

Every difference is positive at K ≥ 8. The costs within each entry are distinct and nonnegative, so the repairs are mutually distinct and at most D. In the empty entry D = 4K directly bounds 3K+2. At (16,15), B at i = 7 has value 23. The UR repair at t = 3, o = 2 has value 29−5 = 24. This attains the smallest guaranteed gap.

[lines.py](lines.py) compares the symbolic losses as multisets with the printed choices, checks the displayed costs and repeats the geometry numerically on 1,116 grids. At K = 8 or 9 as appropriate, it intersects the missing labels' full spheres with the grid by brute force. It also deletes each repair separately. All 43 deletions leave exactly the predicted t+1 holes apiece. See [lines.log](lines.log).

## Coverage before and after cutting

**Lemma 1 and the mod-4 split (lines 7–44).** The seam rows differ by one, so crossing the seam reduces the available radius by one. Substituting each centre gives the p and q in lines 23–26. For y ≤ 0 take i = ⌊q/2⌋. Above, even q selects B and odd q selects A. Below, exchange A and B. Every chosen offset is at least y, including q = y = 0.

For y ≥ 1 write p = 4a+r. Inverting the right intercepts gives the following family and index.

| Side | r = 0 | r = 1 | r = 2 | r = 3 |
|---|---|---|---|---|
| Upper | C(2a+1) | A(a) | B(a) | C(2a+2) |
| Lower | A(a) | C(2a+1) | C(2a+2) | B(a) |

All C indices are positive with the required parity, and y exceeds their offsets. For A or B, y equal to the offset already works. If y is smaller, q = p−2y has the same parity as p. On both sides the left replacement for A has index 2a−y and offset 2a−y > y since y ≤ a−1. For B it has index 2a+1−y and offset 2a+2−y > y since y ≤ a. This exhausts the four fallback cases. The three families have different residues modulo 3 and strictly increasing values within each family. Their centres are distinct by the two different rows on the right and the distinct columns strictly to the left.

**Lemma 2 (lines 46–58).** The extrema use h = K−1 or K′−1 and y at the left or right boundary. For either A or B, compare its two intercepts in the target half. They satisfy 2q ≤ p+1 above and 2q ≤ p below. Under N+1 ≤ 3x+K, using K′ ≥ K−1, the two slacks are

- 2Q−(P+1) = 3x+K−N−1 ≥ 0
- 2Q′−P′ = 3x+K′−N ≥ 0.

Thus an A or B used on a right branch passes the corresponding left test, also when K′ = K−1. Every other selected witness passes its defining test directly. Using maxima only may keep surplus labels, which are included in the bounds. With x = K+e the first slack is 2K+3e−d−1, nonnegative in both infinite cases. Section 6 does not need that hypothesis.

**Wide grids (lines 60–71).** Here e = ⌊d/2⌋ ≥ 2. Put u = ⌊(e−1)/2⌋, v = ⌊(d−e)/2⌋. Then A,B indices are at most K+u and C indices at most K+v. Since u ≤ e−2 and v ≤ e−1, the extreme columns x+1+K+u and x−1−K−v lie within bounds. To bound 3(K+u)+2 and 3(K+v) by D, use K−ε ≥ 1. It suffices to show 3u+3 ≤ d and 3v+1 ≤ d. The first holds at e = 2 and otherwise follows from (3e+3)/2 ≤ 2e. For d = 2e use 3e/2+1 ≤ 2e. For d = 2e+1 use (3e+5)/2 ≤ 2e+1 for e ≥ 3 and 4 ≤ 5 at e = 2. This includes the thin grids n = 2,3.

**Witness trace.** I checked the chosen branch and actual distance on both sides for 0 ≤ h ≤ 512 and −512 ≤ y ≤ 512, totalling 1,051,650 cells. On every Case I or II grid through N = 60, the selected witness was either retained (1,703,286 targets) or lost and replaced by a verified repair (913 targets). This tests the proof even where several labels could cover a target.

## Finite remainder and independent experiments

**Section 6 (lines 116–120).** There are 7·4 even-height and 6·5 odd-height cases, 58 total. The literal recipe succeeds on 40. All 18 failures are exactly as listed and all repeat a label. In addition (2,2), (4,2), (4,3), (6,3) repeat a centre, and (2,2), (4,3) violate the label range. All sixteen records in [base.txt](../base.txt), lines 1–152, have the right keys, counts, ranges, distinct labels and distinct centres. On every one the minimum hit count over all targets is one.

**Independent construction and checker.** I wrote [placement.py](placement.py), [verify.py](verify.py) and the searches before reading the supplied source code. No supplied program is imported or executed. The constructor parses the printed repair choices. It generates the infinite families through index D+1 and tests need by comparing the radius to the larger distance to the two left corners for A,B or right corners for C. These are exactly the two intercept tests after moving the offset across the inequality. Beyond the loop even 2i−2 exceeds every grid maximum. The constructor keeps a list so duplicate labels cannot disappear through dictionary assignment.

[check_grids.py](check_grids.py) checks the raw recipe first, then uses the 16 explicit replacements. For all 1,770 sizes through N = 60, the split is 1,513 in Case I, 199 in Case II and 58 finite. For the 1,768 successful outputs, the direct checker counted exact distance hits by testing every target against every label. A second checker took each label ℓ at (r,c) and each target row j, marking the in-grid columns c ± (ℓ−|r−j|) whenever ℓ ≥ |r−j|. Both passed. This covered all 1,709,513 targets, including 212,388 boundary targets, all four corners per grid and 82,667 labelled targets.

The row checker also passed all 101,096,414 targets on 33 larger grids. These include K = 512,513 with both height parities and all admissible d through 5, plus (4096,4096), (4095,4095), (8193,4097), (5003,1001), (65535,17), (100000,3), (100003,2). [grids.log](grids.log) records the inputs' hashes and outcomes. As a separate comparison, [compare.py](compare.py) found exact agreement with all 1,768 placements in `all60.txt` up to ordering and between `base.json` and `base.txt`. See [compare.log](compare.log).

### Search and impossibility

[search.py](search.py) uses breadth-first distance layers in the grid graph. For the two exceptions it enumerates every k-element label subset and ordered tuple of k distinct centres, including the empty placement and labels with empty spheres. The count for each k is checked against binomial(D,k) times the falling factorial of nN.

| (N,n) | Counts from k = 0 through D | Total | Maximum covered | Solutions |
|---|---|---:|---:|---:|
| (2,2) | 1, 8, 12 | 21 | 3 of 4 | 0 |
| (4,2) | 1, 32, 336, 1344, 1680 | 3,393 | 7 of 8 | 0 |

A separate Boolean search used one variable per useful centre/radius pair, a positive clause per target and pairwise conflicts for equal centres or equal radii. Branching on the first true option in a shortest unsatisfied clause exhausts its possibilities. A restart changes the tie order and never implies infeasibility. All 136 grids through N = 17 were decided. The 134 positive witnesses passed the direct checker. Only the two exceptions were unsatisfiable. [search.log](search.log) includes the witnesses.

**Proof by hand.** On a 2×2 grid the two radii can cover at most 2+1 targets. On a 2×4 grid every sphere lies in one checkerboard colour. For radius 1 it hits at most two vertices on the centre row and one on the other. For larger radii it hits at most one on the centre row and two on the other. Each colour thus needs two of the four labels.

Write ij for (row i, column j). By symmetry label 4 covers 00 from 13. Its partner must cover 02, 11 and 13. Label 3 reaches at most one target per row, as the required horizontal distances are 3 and 2. Label 2 would need an even-colour centre outside those three, leaving only 00, too far from 13. Thus the partner is label 1, forced to 12. Now 01 cannot be covered by label 3 since its only possible centre 13 is occupied. Label 2 must use 03 or 10 since 12 is occupied too. It then covers neither 03 nor 10. Label 3 cannot reach both as their distances from any one centre sum to four. This proves impossibility independently of the enumeration.

## Issues and severity

All findings below are local wording or reproducibility issues. None changes the verdict.

| Location | Severity | Reason and suggested clarification |
|---|---|---|
| PROOF.md 9–15 | Editorial | For odd n there is a unique middle row. B is the next row. Explicitly restrict the effective-radius formula to centres in A or B. The boundary repairs have a separate distance calculation. |
| PROOF.md 80–85, 100–104 | Editorial | The shell equality implicitly uses the branch direction and the height of the correct half. Both hold as shown above. In the empty entry there is no maximum repair cost, so apply the cost notation only when a repair exists. |
| REPORT.md 9–10 | Editorial | The summary omits the starting indices. Including C at i = 0 would introduce label zero. PROOF.md 18–19 correctly starts C at 1. |
| none.txt 1–18 and dump.py 6–7 | Low | `NONE` means that the raw recipe failed. Sixteen of these sizes have solutions. Interpreting this file as nonexistence results would be false. |
| t4.py 10–15 | Low | The comment describes moving to a free vertex. The draw allows occupied vertices and the original position. The mutation test therefore includes possible collisions and unchanged placements. |
| check2.c 6–15 | Low | A missing or incomplete next header ends the loop without a failure. The exit status alone cannot certify that all intended grids were present. The independent comparison checks the exact set of headers and all records. |
| run.sh 2, big.sh 3–6, ex.py 18 in the parent directory | Low | Both launchers specify an interpreter path absent here, and the solver requests eight workers. The audit uses its own single-process scripts and needs no solver installation. |

## Reproduce

From `princes-grid/audit-astra/` run `./run.sh` with Python 3.10 or later. It regenerates the four local logs sequentially using the standard library. The first three tests need only `../PROOF.md` and `../base.txt` as supplied inputs. The final comparison additionally reads the three companion data files. The recorded run used Python 3.12.3.
