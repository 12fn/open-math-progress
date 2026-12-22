# Domino antimagic squares with holes

**Source (citation).** Alison M. Marr, Christina Napier, Lauren M. Nelsen, Luke L. Nelsen and Violeta Vasilevska, [*Domino Antimagic Squares and Rectangles*](https://doi.org/10.2478/rmm-2024-0010), *Recreational Mathematics Magazine* 11(19), 2024, pp. 27–40. The following questions are on [p. 39](https://reference-global.com/download/article/10.2478/rmm-2024-0010.pdf#page=13).

§6.2 asks

> In particular, are there domino antimagic squares of order 5 and 7 with a central hole?

§6.3 specifies the array in Figure 12 (p. 40) and asks

> Consider an 8×8 array in which the four corners and four central entries are designated as empty, as shown in Figure 12. Is it possible to place the 28 dominoes in this array such that the sums formed by the rows, columns, and main diagonals are distinct and consecutive integers? For what larger squares (of order up to 12) and empty entry designations (preferably symmetric) can the dominoes be placed in this way?

**Answer.** Yes at 5 and 7, and yes for all the requested full-set orders. With holes freely designated, the full double-six set works precisely for $8\le n\le13$. Quarter-turn invariant hole sets suffice throughout. The masks shown for orders 9 to 13 have no mirror symmetry. We did not look for ones that do. Order 13 lies outside the range the authors asked about.

**Rules (citation).** Use Definition 2.1 on p. 29 with the empty entries permitted on p. 39. Each unordered pair $0\le a\le b\le6$ can occur at most once, occupying two side-adjacent squares. A hole contributes zero but uses no domino. There must be $2n+2$ distinct consecutive sums including both diagonals.

## Why no other full-set order works (hand proof)

**Facts from the paper (citation).** The full set covers 56 cells, so $n\ge8$. Its pips total 168, so the $2n$ row and column sums together total 336 (§3.4, p. 32). These elementary counts are the authors'. The step from them to an upper bound for boards with holes is ours.

The row and column sums are distinct nonnegative integers, so

```math
336\ge 0+1+\cdots+(2n-1)=n(2n-1).
```

At 14 the right side is 378 and it increases thereafter. At 13 it is 325. If the least of all sums were at least one the lower bound would increase by 26, which is impossible. Thus the interval at 13 must be $0,\ldots,27$ and the diagonals must total $378-336=42$. The example below meets both constraints. The line of sum zero actually contains two covered cells.

## Witnesses (exact computation)

The [eight labelled grids](LAYOUTS.md) are part of the proof. Each repeated letter identifies a single tile, with upper and lower case distinct. For example, in the first grid the top left tile is $2$–$`3`$ and the central row totals $4+6+0+0+0=10$ with a hole between the two tiles. The grids show every sum. The same boards are drawn in [boards/](boards/).

| Order | Tiles | Holes | Range | Diagonals |
|---:|---:|---:|---:|---:|
| 5 | 12 | 1 | 9–20 | 13, 17 |
| 7 | 24 | 1 | 12–27 | 14, 24 |
| 8 | 28 | 8 | 12–29 | 15, 18 |
| 9 | 28 | 25 | 9–28 | 14, 20 |
| 10 | 28 | 44 | 6–27 | 18, 9 |
| 11 | 28 | 65 | 4–27 | 17, 19 |
| 12 | 28 | 88 | 2–27 | 19, 22 |
| 13 | 28 | 113 | 0–27 | 19, 23 |

The independent [checker](check.py) reads the displayed grids directly. It accounts for every cell, groups occupied cells by letter, requires each group to be a pair at Manhattan distance one and compares the unordered labels with the double-six inventory. Disjointness is built into the single token per cell. It checks the unique centre holes at 5 and 7, the exact eight positions at 8, and invariance of the holes under $(r,c)\mapsto(c,n-1-r)$ with zero-based indices. Finally it sums cells by row, column, $r=c$ and $r+c=n-1$, verifies the printed totals and compares the sorted list including multiplicities with the entire claimed interval. All eight pass. This proves existence for the indicated masks.

**Scope.** These variations leave the authors’ results for completely tiled squares and rectangles intact. Their Figure 11 gives central-hole examples at order 3, and their separate order-7 construction with a column of zeros uses an additional strip of cells. Neither the general rearrangeability question in §6.2 nor a classification of individual empty-cell sets or arbitrary double-$`d`$ sets is claimed here.
