# Irregular domination of all grids (Chartrand–Zhang Conjecture 3.4)

**Theorem.** For all N ≥ n ≥ 2 except (N,n) = (2,2), (4,2), one can place distinct labels from {1,…,N+n−2} on
distinct vertices of the n×N grid so that every vertex w has a labelled vertex v with d(v,w) = label(v) (d = L1 distance).
For the two exceptions no such placement exists.

## 1. Notation
n rows, N columns; rows 0..n−1, columns 0..N−1. K = ⌈n/2⌉, K' = ⌊n/2⌋, d = N − 2K (so d ≥ −1, and d = −1 forces
n = N odd), D = N+n−2. Row A = K−1 and row B = K are the two middle rows (for n odd, A is the middle row and B the one after it). *Upper* cells are (h,y) = row A−h, column x+y,
0 ≤ h ≤ K−1; *lower* cells are (h,y) = row B+h, column x+y, 0 ≤ h ≤ K'−1. Here x is a reference column, fixed later.

A label ℓ in row A or B at column x+α covers the cell (h,y) iff h+|y−α| = e, where e = ℓ if the cell is on the same side as the label's
row (A: upper, B: lower) and e = ℓ−1 otherwise. So it covers
* the cells with y ≥ α on the **right line** h+y = p, p = e+α;
* the cells with y ≤ α on the **left line** h−y = q, q = e−α.

## 2. The pattern
A_i (i≥0): label 3i+1 in row A, column x+i. B_i (i≥0): label 3i+2 in row B, column x+i+1.
C_i (i≥1): label 3i, column x−1−i, in row A if i is even and row B if i is odd.

| | α | upper p | upper q | lower p | lower q |
|---|---|---|---|---|---|
| A_i | i | 4i+1 | 2i+1 | 4i | 2i |
| B_i | i+1 | 4i+2 | 2i | 4i+3 | 2i+1 |
| C_i, i even | −1−i | 2i−1 | (not used) | 2i−2 | (not used) |
| C_i, i odd | −1−i | 2i−2 | (not used) | 2i−1 | (not used) |

Labels are distinct (residues mod 3). Vertices are distinct: A_i, B_i are in columns ≥ x in different rows; C_i are in distinct
columns < x.

**Lemma 1 (the pattern covers the whole plane).** With columns ranging over Z and h over all integers ≥ 0, every upper and
every lower cell is covered: cells with y ≤ 0 by the left line of an A or B; cells with y ≥ 1 by the right line of an A, B or C,
or else by the left line of an A or B.

*Proof.* Let p = h+y, q = h−y.
*y ≤ 0.* Then q ≥ 0, and by the table each q ≥ 0 is the left line of exactly one A_i or B_i on each side, with α ≥ 0 ≥ y.
*y ≥ 1.* Then p ≥ 1.
Upper, p ≡ 0 (mod 4): C_i with i = p/2+1, odd. Upper, p ≡ 3: C_i with i = (p+1)/2, even. Lower, p ≡ 1: C_i with
i = (p+1)/2, odd. Lower, p ≡ 2: C_i with i = p/2+1, even. In all four α < 0 < y, so the cell is covered.
The remaining p are right lines of some A_i or B_i, which covers the cell if y ≥ α. Otherwise use the left line q = p−2y:
* upper, p = 4i+1, α = i, y ≤ i−1: q = 4i+1−2y is odd, the left line of A_j with j = 2i−y ≥ i+1 > y.
* upper, p = 4i+2, α = i+1, y ≤ i: q = 4i+2−2y is even, the left line of B_j with j = 2i+1−y, offset 2i+2−y > y.
* lower, p = 4i, α = i, y ≤ i−1: q = 4i−2y is even, the left line of A_j with j = 2i−y > y.
* lower, p = 4i+3, α = i+1, y ≤ i: q = 4i+3−2y is odd, the left line of B_j with j = 2i+1−y, offset 2i+2−y > y. ∎

## 3. Cutting down to the grid
In the grid −x ≤ y ≤ N−1−x, so left lines have q ≤ Q on the upper side and q ≤ Q' on the lower side, and right lines have p ≤ P,
resp. p ≤ P', where Q = x+K−1, Q' = x+K'−1, P = N−2−x+K, P' = N−2−x+K'. Note Q−1 ≤ Q' ≤ Q and P−1 ≤ P' ≤ P.

Call A_i or B_i *needed* if one of its two left lines satisfies q ≤ Q (upper) or q ≤ Q' (lower); call C_i needed if
one of its two right lines satisfies p ≤ P (upper) or p ≤ P' (lower). Needed A_i, B_i have i ≤ ⌊Q/2⌋; needed C_i have i ≤ ⌊P/2⌋+1.

**Lemma 2.** If N+1 ≤ 3x+K, Lemma 1 uses only needed labels for cells of the grid.
*Proof.* For left lines, and for right lines of C, this is the definition. For right lines of A_i, B_i:
if 4i+1 ≤ P then 2i+1 ≤ (P+1)/2 ≤ Q, the last step being N+1 ≤ 3x+K; if 4i+2 ≤ P then 2i ≤ Q likewise.
If 4i ≤ P' then 2i ≤ P'/2 ≤ Q', the last step being N ≤ 3x+K', true since K' ≥ K−1; if 4i+3 ≤ P' then 2i+1 ≤ (P'−1)/2 ≤ Q'. ∎

So if every needed label has its column in [0,N−1] and is at most D, the needed labels are a solution.

## 4. Case I: d ≥ 4 (no repairs)
Take x = ⌊N/2⌋ = K+e, e = ⌊d/2⌋ ≥ 2, so d ∈ {2e, 2e+1}. Lemma 2 applies: 2K+d+1 ≤ 2K+2e+2 ≤ 4K+3e.
* *A, B fit.* The largest column is at most x+1+⌊Q/2⌋ with ⌊Q/2⌋ = K+⌊(e−1)/2⌋. It is ≤ N−1 iff e+⌊(e−1)/2⌋ ≤ d−2; this holds
  since d ≥ 2e and ⌊(e−1)/2⌋ ≤ e−2 for e ≥ 2.
* *C fit.* Need ⌊P/2⌋+1 ≤ x−1. As P = 2K+d−e−2, this reads ⌊(d−e)/2⌋ ≤ e−1, true since d−e ≤ e+1 and e ≥ 2.
* *Labels ≤ D.* Write D = 4K+d−2−ε, ε = 1 for n odd (then K ≥ 2) and ε = 0 for n even.
  (i) 3⌊Q/2⌋+2 ≤ D iff 3⌊(e−1)/2⌋+4+ε ≤ K+d. (ii) 3(⌊P/2⌋+1) ≤ D iff 3⌊(d−e)/2⌋+2+ε ≤ K+d.
  In both, K−ε ≥ 1, so it suffices that 3⌊(e−1)/2⌋+3 ≤ d and 3⌊(d−e)/2⌋+1 ≤ d.
  (i): for e odd the left side is (3e+3)/2 ≤ 2e as e ≥ 3; for e even it is 3e/2 ≤ 2e.
  (ii): d = 2e: 3⌊e/2⌋+1 ≤ 3e/2+1 ≤ 2e. d = 2e+1: 3⌊(e+1)/2⌋+1 ≤ (3e+5)/2 ≤ 2e+1 for e ≥ 3, and e = 2 gives 4 ≤ 5.

So Case I is proved for every n ≥ 2 and N ≥ 2⌈n/2⌉+4, with no computation.

## 5. Case II: −1 ≤ d ≤ 3 and K ≥ 8 (at most four repairs)
Take x = ⌊(N−1)/2⌋ = K+e with e = −1,−1,0,0,1 for d = −1,0,1,2,3. Lemma 2 applies (2K+d+1 ≤ 4K+3e for K ≥ 2).

**Which needed labels do not fit.** ⌊Q/2⌋ = K−1 for d ≤ 2 and K for d = 3. The columns x+i of A_i all fit. The columns x+i+1 of
B_i fit except for B_{K−1} when d = −1; its only needed line is the upper left line q = 2K−2 = Q.
C_i fits iff i ≤ x−1; the needed ones that do not fit are among i = K−1, K (d = −1, 0), i = K (d = 1), i = K, K+1 (d = 2), i = K+1 (d = 3).

**Repair.** A left or right line that has lost its label is the set of cells at some distance t from a corner of the grid:
the upper right line p is at distance t = P−p from UR = (0,N−1), the lower right line p at t = P'−p from LR = (n−1,N−1), the upper left line q at
t = Q−q from UL = (0,0). Put label D−t−o at distance o from the opposite corner, along the boundary row: at (n−1,o) for UR,
(0,o) for LR, (n−1,N−1−o) for UL. Its distance to each cell at distance t from the corner is exactly D−t−o (as o+t ≤ N−1), so it covers
the **whole** line. That is all the lost label was used for: a C is used only through right lines, and the right line
of the lost B_{K−1} covers only y ≥ K > N−1−x, outside the grid.

Table of lost lines (corner t), followed by the repairs as "corner:t:o → label D−c", c = t+o. It depends only on d and the parities of n and K;
each entry follows by putting the listed i into the table of Section 2 and discarding lines with p > P or p > P'.

| d | n | K even | K odd |
|---|---|---|---|
| −1 | odd | LR:0:0→D, UL:0:1→D−1, UR:2:0→D−2 | UL:0:0→D, UR:0:1→D−1, LR:1:1→D−2, UR:1:2→D−3 |
| 0 | even | UR:0:0→D, LR:1:0→D−1, LR:2:1→D−3, UR:3:1→D−4 | LR:0:0→D, UR:1:0→D−1, UR:2:1→D−3, LR:3:1→D−4 |
| 0 | odd | LR:0:0→D, UR:0:1→D−1, LR:1:1→D−2, UR:3:2→D−5 | UR:1:0→D−1, LR:2:0→D−2, UR:2:1→D−3 |
| 1 | even | UR:0:0→D, LR:1:0→D−1 | LR:0:0→D, UR:1:0→D−1 |
| 1 | odd | LR:0:0→D, UR:0:1→D−1 | UR:1:0→D−1 |
| 2 | even | UR:0:0→D, UR:1:1→D−2, LR:2:1→D−3 | LR:0:0→D, LR:1:1→D−2, UR:2:1→D−3 |
| 2 | odd | UR:0:0→D, LR:1:0→D−1, UR:1:1→D−2 | LR:0:0→D, UR:2:0→D−2 |
| 3 | even | UR:0:0→D | LR:0:0→D |
| 3 | odd | UR:0:0→D | none |

In each entry the c are distinct, and the offsets o are distinct for each corner, so the repair labels and vertices are distinct (UR and UL repairs share
row n−1 but sit at opposite ends). Repairs are in rows 0 and n−1, which are not A or B. It remains to see that every repair
label (≥ D−c_max) exceeds every pattern label in use. Here D = 4K+d−2−ε with ε = 1 for n odd, ε = 0 for n even.

| d | pattern labels in use are ≤ | repair labels are ≥ | enough |
|---|---|---|---|
| −1 | 3K−4 (A_i needed only for i ≤ K−2; B_{K−1} lost; C_i kept for i ≤ K−2) | 4K−4−3 = 4K−7 | K ≥ 4 |
| 0 | 3K−1 | n even: 4K−2−4 = 4K−6; n odd: 4K−3−5 = 4K−8 | K ≥ 8 |
| 1 | 3K−1 | 4K−2−1 = 4K−3 | K ≥ 3 |
| 2 | 3K−1 | 4K−1−3 = 4K−4 | K ≥ 4 |
| 3 | 3K+2 | 4K−0 | K ≥ 3 |

So for K ≥ 8 all labels used are distinct, and all are ≤ D. ∎

## 6. The finite remainder: −1 ≤ d ≤ 3 and K ≤ 7 (so n ≤ 14, N ≤ 17)
Finite computer check, two independent programs. The same construction works for all these sizes except
(N,n) ∈ {(2,2),(3,2),(4,2),(5,2),(3,3),(4,3),(5,3),(6,3),(7,3),(4,4),(6,4),(5,5),(6,5),(6,6),(8,7),(8,8),(10,9),(10,10)}.
For these, other than (2,2) and (4,2), `base.txt` gives explicit solutions (lines "N n k", then k lines "label row col"). For (2,2) and (4,2)
all placements were enumerated and none works. ∎
