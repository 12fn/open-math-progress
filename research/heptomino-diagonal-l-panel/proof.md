# The minimum diagonal L for the order-76 heptomino

## Statement and conventions

Use square lattice cells indexed by their lower left corners. Take

```math
T=\{(0,0),(1,0),(2,0),(3,0),(4,0),(1,1),(2,1)\}.
```

A placement is a translation by an integer vector of any signed coordinate permutation of $`T`$. This is the free heptomino. For integers $`0<w<W`$ put
```math
B(W,w)=\{(x,y)\in\{0,\ldots,W-1\}^2:x<w\ \text{or}\ y<w\}.
```
The side of the removed square is $`h=W-w`$. This is the diagonal case of a rectangular corner cut from a rectangle. A diagonal reflection preserving such an L exchanges the bounding-box side lengths, which must agree, and likewise the side lengths of the removed box. We fix its position at the upper right. No symmetry of the partition is required. A tiling is an unordered partition into placements.

**Theorem.** The least number of copies is **135**. The only attaining parameters are $`W=33,w=21`$. There are 24 partitions of this fixed board, forming 12 pairs under the reflection $`S(x,y)=(y,x)`$.

The source and precise question are in [RESULT.md](RESULT.md). The following is a computer-assisted proof. All computation used in the proof is reproduced by `check_tiles.py` and `check_lower.cpp`. In particular no rectangle-order theorem or presumed lower bound is used.

## Construction

Read [tiles.txt](cert/tiles.txt) as one tile per line with seven consecutive $`(x,y)`$ pairs. The following finite checks prove the construction.

1. For each line form all eight signed coordinate permutations, subtract the two coordinate minima of each image, sort the seven pairs, then take the lexicographically least list. Test equality with the same list for $`T`$. Equality is equivalent to congruence because one may invert either transformation. The test preserves multiplicity.
2. Add the 135 lines as multisets and compare with the multiset listing each cell of $`B(33,21)`$ once.

Both checks pass. In particular $`33^2-12^2=945=135\cdot7`$. The [diagram](panel.png) is a rendering of this certificate. [Panel.lean](lean/Panel.lean) proves the construction separately by a permutation of lists.

## Finite reduction

The area is
```math
A=W^2-(W-w)^2=w(2W-w)=w(w+2h).
```
It must be a multiple of seven. Since $`h\le W-1`$, $`A\ge 2W-1`$. Thus every possible competitor including ties has $`2\le W\le473`$. Also $`w^2<A\le945`$ gives $`w\le30`$. Loop through these side lengths and $`1\le w<W`$, keeping exactly the positive multiples of seven up to 945. For $`W<4`$ none survives. There are 320 cases below 945 and eight at 945. The enumeration is checked again by factoring $`7t=ab`$, where $`a=w,\ b=2W-w`$, $`a<b`$, $`a\equiv b\bmod 2`$, and $`1\le t\le135`$.

## Why there is a short interface

Write $`d=y-x`$. The five cells of the long bar have five consecutive values of $`d`$, in one order or the other. The projection of each extra cell is obtained from that of an interior bar cell by adding or subtracting one. Thus **every tile meets exactly five consecutive diagonals**.

Call the portion swept from the upper left through $`d=3`$ the short sweep and the one through $`d=2`$ the long sweep. To justify joining them, split a full tiling by assigning to the first part every tile with $`\max d\ge3`$. Every remaining tile has $`\max d\le2`$, equivalently $`\min d\le-2`$, by the five-diagonal property. Reflect those remaining tiles. They are precisely the second part, now with $`\max d\ge2`$. The split is unique, with the two parts ordered. No tile can lie entirely in the four intervening diagonals $`2,1,0,-1`$.

The short part must fill $`d\ge3`$ and reaches no lower than $`d=-1`$. The reflected long part in its own sweep fills $`d\ge2`$ and reaches no lower than $`-2`$. After reflecting back, it fills $`d\le-2`$ and reaches no higher than 2. Thus a pair of such partial tilings joins if and only if their occupied sets in the four intervening diagonals are complementary after undoing the reflection. This tests both disjointness and coverage. In particular there is no requirement that either part agree with its mirror image.

## Enumeration of each sweep

Use line index $`r=W-1+x-y`$, increasing from 0, and bit number $`j=\min(x,y)`$. The line length is $`\min(r+1,2W-1-r,w)`$ on $`0\le r\le2W-2`$, and zero elsewhere. Indeed $`x,y`$ are $`j,j+|d|`$ in the order fixed by the sign of $`d`$. The reflection reverses lines while keeping $`j`$.

Start a placement at its smallest line index. Generate all placements on the board by mapping the origin of $`T`$ to each board cell and trying all eight signed coordinate permutations, rejecting exterior cells. These are distinct. The unique line of five cells determines the bar direction up to reversal. The side of the pair and its unequal end offsets fix the remaining choices. Hence the tile has no nonidentity symmetry. This matters when counting.

Just before processing line $`r`$, the chosen placements have starts less than $`r`$ and cover all earlier lines with no overlap. Their extent is at most $`r+3`$. A **profile** records the blank board cells of $`r,r+1,r+2,r+3`$ as four masks. The initial profile has all four lines blank with weight one. Give a profile weight equal to the number of histories retained for it.

To advance, append line $`r+4`$ entirely blank. While there is a blank cell on line $`r`$, take its highest bit and branch over every placement starting on $`r`$ containing this cell and contained in the current blanks. Equivalently take only those whose highest bit on the first line is the chosen bit. Remove the placement from the blanks and recur. With no blanks on $`r`$, discard that line. Add the incoming weight to the new profile once per completion.

This recursion generates each possible set of new tiles exactly once. In a completion the chosen cell has one owner, whose start cannot be later and whose earlier start would mean it had already been placed. Induction on the number of blanks proves the assertion, including the empty transition. Each branch uses only recorded data since all new tiles end at $`r+4`$. Equal profiles have exactly the same extensions, so summing their weights loses no multiplicity. Each unpruned history is an actual partial tiling.

### Local rejection test

The checker can discard histories that cannot extend to a whole tiling. After a transition, starting at the new first line, take a patch comprising the first ten cells of each of eight successive lines, taking a whole line if shorter. Test a second patch using the last ten cells instead. On either patch the required cells are just the remaining blanks. For the last four lines use all board cells in the patch since past placements cannot reach them.

Project **every** board placement starting on any of the eight lines onto the patch by intersection. Ignore empty projections. A global completion would restrict to an exact cover of the required cells by these projections. No future tile meeting the patch can start beyond the eighth line, and earlier placements are accounted for in the blanks. Forgetting the rest of a projected tile can admit spurious local covers, which causes no loss. Thus failing either test rules out a whole-board completion. To test existence one can deduplicate identical nonempty projections and recurse at the lowest required bit, trying contained projections with that lowest bit. This is complete by the same unique-owner argument. These local covers never enter the weights.

Consequently pruning may reduce intermediate counts, but never deletes either history arising from a full tiling. Every final match still joins actual partial tilings.

### Final transition and count

At $`r=W-3`$, the current table is exactly the retained short profiles, on $`d=2,1,0,-1`$. Keep this table. Advance one more line from each entry, with no new pruning, yielding long profiles on $`d=1,0,-1,-2`$. If $`H`$ is the four-mask sequence of long blanks and $`C`$ is the sequence of full short lines, look up
```math
C\mathbin{\mathrm{xor}}\operatorname{reverse}(H).
```
Indeed, the short blanks must equal the occupied cells of the long part after reflection. For each such transition add the product of its source weight and the weight at the lookup key, using zero for absence. This counts ordered pairs of compatible histories. By the unique split, each board partition contributes exactly once, even though a reflected partition can be different. An empty table at any earlier step gives count zero.

## Reproducibility and result of the computation

[check_lower.cpp](check_lower.cpp) implements the preceding procedure. It is a separate implementation from the depth-first discovery search. Its `Board` generates Cartesian placements, `Patch` implements projected covers, `Profiles` stores exact keys and weights, and `Transition` performs the branching and final join. The finite transcript [frontiers.txt](cert/frontiers.txt) is regenerated and compared line for line. No transcript entries guide pruning.

* Line masks fit in 32 bits by $`w\le30`$, hence a profile fits in 128. The all-ones table sentinel cannot occur. Linear probing compares complete keys, including at rehash. The patch uses 80 bits. Its memo table belongs to one board, step and side and compares all 40 variable bits. Collisions can only require recomputation.
* Weights are unsigned 64-bit integers. Before accepting any addition the checker tests for wraparound. At the join it checks the product against the remaining capacity by division by the positive source weight. All these checks pass. Hash mixing uses unsigned modular arithmetic. No SHA-256 equality is used to infer mathematical equality of profiles.
* Each row gives $`W,w`$, the count, then the numbers of distinct profiles after successive transitions up to the short cut or first empty table, and a SHA-256 digest. For each reported layer in order, hash the distinct count (eight bytes), the entire slot array (16 bytes per slot), and the weight array (eight bytes per slot), little endian, including empty entries. The initial table and the final join have no layer hash input. The digest is cumulative within one board. The checker regenerates these arrays in memory, avoiding very large proof files.

The computation gives zero on all 320 strict competitors. The equality cases are as follows.

| $`W`$ | $`w`$ | $`h`$ | Tilings |
|---:|---:|---:|---:|
| 31 | 27 | 4 | 0 |
| 33 | 21 | 12 | 24 |
| 39 | 15 | 24 | 0 |
| 57 | 9 | 48 | 0 |
| 71 | 7 | 64 | 0 |
| 97 | 5 | 92 | 0 |
| 159 | 3 | 156 | 0 |
| 473 | 1 | 472 | 0 |

This proves the minimum and the counts. A second check verifies the 24 partitions from [all.txt](cert/all.txt) directly as sets of sets, with partners under $`S`$. In fact $`S`$ cannot fix any tiling. The tile owning $`(0,0)`$ would have to map to itself, impossible because the unique five-cell bar would change direction. The board has no additional nonidentity isometry, since an isometry preserves its bounding square and the missing corner. The 24 partitions therefore yield exactly 12 equivalence classes. $`\square`$
