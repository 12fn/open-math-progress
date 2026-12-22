# Minimum diagonal L for the free Y hexomino

## Theorem

Among nondegenerate grid L shapes with reflection symmetry across a diagonal, the minimum number of congruent **free** Y hexominoes in an exact tiling is **280**, of area **1680**. The tile consists of the five cells `(0,0), …, (4,0)` and the cell `(1,1)`. Copies may be translated, rotated by multiples of 90 degrees and reflected. Symmetry is required of the region. Copies may cross either extension of the notch sides, and no invariance of the partition is required.

The lower bound uses exhaustive computation. The text below proves the reduction and gives the algorithms and their correctness arguments. The finite checks, including the list of negative cases and the upper bound, are reproducible by the commands in [RESULT.md](RESULT.md).

## Shape and upper bound

An axis-aligned grid L is a rectangle with a rectangular block removed at a corner, with both arms of positive width and extension. Diagonal reflection interchanges the two directions of its bounding rectangle, hence the bounding rectangle is square. It must also interchange the directions of the missing rectangle, which is therefore square as well. Move the missing square to the upper right by a grid isometry. For integers $`0<w<W`$, the remaining cells are
```math
L(W,w)=\{(x,y)\in\{0,\dots,W-1\}^2:x<w\text{ or }y<w\}.
```
Conversely every such shape has the required symmetry. Write $`h=W-w`$ for the notch side.

The [last hexomino in the published panel](https://sicherman.net/nl/6lallq.png) gives the upper bound. In [panel.txt](panel.txt) the header is $`(W,w)=(47,24)`$ in that order, followed by one line of six cell pairs per tile. [verify.py](verify.py) checks six distinct cells, five consecutive positions in a row or column and an adjacent sixth cell at the second or fourth position. It removes the cells from the board, checking containment before each removal and emptiness at the end. There are 280 copies and $`47^2-23^2=1680`$. The theorem `YPanel.panel` in [lean/Panel.lean](lean/Panel.lean) independently establishes this existence statement by proving a permutation of cell lists.

## Arithmetic reduction

Suppose there are $`n<280`$ tiles. Then
```math
6n=A=W^2-h^2=w(2W-w)\le1674.
```
Since $`h\le W-1`$, we have $`A\ge2W-1`$, and $`A>w^2`$. It suffices to try $`w\le40, W\le840`$, a slightly loose bound. An odd $`w`$ would make the area odd. Thus $`w`$ is even, so $`4\mid A`$, hence $`2\mid n`$.

Use [Michael Reid's coloring](https://sicherman.net/mikereid/y6_rect.html)
```math
c(x,y)=\tfrac12\left((-1)^x+(-1)^y\right).
```
On a horizontal bar the alternating signs in the long direction sum to the sign at its first cell, canceled by the sixth cell. Across the bar the signs sum to four times the row sign. The same argument with coordinates exchanged handles a vertical bar. Each Y therefore contributes $`2`$ or $`-2`$, and the board total must be divisible by four. A square of side $`a`$ starting at $`(0,0)`$ has weight zero for even $`a`$ and $`a`$ for odd $`a`$, by summing the two coordinates separately. The notch starts at $`(w,w)`$, an even translation. Subtracting gives zero for even $`W`$ and $`w`$ for odd $`W`$. Thus an odd $`W`$ requires $`4\mid w`$.

[verify_all.py](verify_all.py) loops over every integer pair in these bounds with $`W>w`$. There are 611 after the area test and 418 after the coloring test. Lean checks the list of surviving sides separately for each width by using $`1-c`$ and the rectangle sum, as detailed in [lean/faithfulness.md](lean/faithfulness.md).

## The computational certificate

The certificate is a collection of explicit exhaustive **replay plans and transcripts**. The checker rebuilds the placement universe and the reachable states. It must reproduce each transcript and obtain an empty family or an unsuccessful exhaustive search. A count of zero modulo a machine word never suffices for acceptance. An error, a resource limit or early termination cannot count as an exclusion.

A record gives its method, width and outer side (or required tip depth), parameters, diagnostic counts and the verdict `NO`. The dispatcher starts with the arithmetic candidate set and removes each record's targets, requiring a nonempty subset of the remaining cases each time and no residue. The successful run partitions the 418 cases as follows.

| File | Method | Plans | Boards |
|---|---|---:|---:|
| [cert/tips.txt](cert/tips.txt) | Arm-tip obstruction | 9 | 318 |
| [cert/corners.txt](cert/corners.txt) | Direct exact cover | 15 | 15 |
| [cert/D.txt](cert/D.txt) | Ordered recursion | 44 | 44 |
| [cert/R.txt](cert/R.txt) | Two scans with a central strip | 41 | 41 |

### Tip and ordered recursion

A tile's span in either direction is at most four steps. Number the rows at the end of the vertical arm from zero inwards. If $`h\ge r+4`$, all tiles that meet the first $`r`$ rows are wholly within the first $`r+4`$ rows, a rectangle of width $`w`$. It suffices to find that no packing in this rectangle covers its first $`r`$ rows, even allowing arbitrary holes in the other four. The successful obstruction pairs $`(w,r)`$ are
```math
(2,1),(4,1),(6,4),(8,1),(10,11),(12,4),(14,16),(18,19),(20,11).
```
Each applies to every length satisfying the inequality.

[check.cpp](check.cpp) uses this rectangular test in mode 2 and the whole L in modes 0 and 1. For each possible branch junction and each axial unit vector $`v`$, use offsets $`-v,0,v,2v,3v`$ and either perpendicular unit vector. These are exactly the eight orientations. Reject a placement if any cell is outside. Sort the region by increasing inward row then column for the tip, by decreasing $`y`$ then increasing $`x`$ in mode 0, and lexicographically by $`(y-x,x)`$ in mode 1.

At each node the prefix before index $`i`$ is covered. Skip covered cells until reaching the first uncovered index. If the required prefix is covered, succeed. Otherwise any tile in a completion covering the first missing cell must have that cell as its earliest cell. Try all such placements disjoint from the occupied suffix. Every child makes progress and no completion is omitted. The suffix mask is relative to its current index. A check on every placement enforces a maximum offset of 127, so no update drops a still-relevant bit. The failure cache checks both the index and the entire mask. Only a complete failure is cached. Replacement can increase work but cannot create a false rejection. The last input parameter is the base-two logarithm of the cache size. The reported count is the number of uncached branching calls.

### Short notches

[corners.py](corners.py) enumerates each bar from its near endpoint in each cardinal direction and adds either perpendicular neighbor of the second cell. Reversing the bar handles the other bump position. Only contained placements are retained. One integer bit represents each placement. Branch on a free cell, trying every still-allowed tile covering it. Delete that tile's cells and disable all intersecting placements. Every completion chooses exactly one branch, and a cell with no options means failure. Choosing a cell with few options affects only speed. The transcript counts nonterminal calls.

### Whole-row transfer for the 41 large cases

[rows.cpp](rows.cpp) works from the top and bottom, independently. Record parameters $`d,H`$ mean that the top scan processes $`d`$ rows, the bottom scan processes $`b=W-d-H`$ rows, and an unprocessed central strip has height $`H`$. The constraints $`d\ge W-w`$, $`b\ge0`$, $`4\le H\le15`$ ensure a full-width central strip and ensure no Y meets both processed regions. Columns are visited from the right by reflecting the board horizontally. Reflection preserves the allowed shapes.

**State invariant.** After $`k`$ scan rows, retain exactly the family of occupancy patterns on the next four rows produced by packings that cover the processed region, with every tile meeting it. Outside-board positions are zero. All cells of these tiles farther ahead than the processed region lie in these four rows. At depth zero there is only the empty pattern. Two packings with identical patterns impose identical future constraints.

Represent a pattern as a word of length $`W`$ with one four-bit letter per column, low bit nearest the processed part. A family is a trie with identical suffix families shared. Node 0 is the empty language. Node 1 contains the empty word. Every other node contains the union over 16 letters of that letter prefixed to each word of the corresponding child. All nonempty words from a node have the same length, so a nonempty node identity also fixes its depth in any fixed-width scan. `combine` implements union recursively letter by letter. `intern` returns 0 on an all-zero child vector and otherwise compares all 16 entries before reusing an identity.

**One step.** Each new tile must have minimum scan row equal to the row being processed. Partition these tiles by the minimum column of their bounding boxes. The box corner itself can be empty. For each column, form all disjoint subsets of the contained orientations with those minima, including the empty subset. In particular this allows a tile that misses the current corner. The bar direction, side and offset in `step` enumerate all eight choices. The subset loop extends a snapshot of the list for each placement, retaining the old subsets too.

Scan columns from left to right in the reflected coordinates. The carry stores the still-relevant cells of tiles chosen at earlier columns of this step. It has five bits per column, for the current row and the next four. Read an input trie letter disjoint from the carry. Choose a subset disjoint from both so that bit zero of their union equals the board indicator at the current cell. No later bounding box can affect this column. Emit bits 1 through 4 as the output letter, then shift the carry by five bits. Collisions with later input letters are tested upon reaching those columns. At the end the carry is empty because the tiles were contained. `extend` unions all answers with a common output letter. Thus each valid extension appears, and every emitted word comes from one such extension. This proves the invariant by induction.

**Join.** Every tiling splits uniquely into tiles meeting the top, tiles meeting the bottom and tiles wholly in the central strip. Conversely choose one pattern from each scan. If disjoint, these two packings can be combined whenever the remaining strip cells can be filled by internal tiles. The top pattern uses the four highest strip rows in reverse order, the bottom pattern the four lowest in forward order. They may overlap in the range of rows they address. The bit intersections in `join` forbid double coverage.

Process strip columns in order. For every compatible pair of trie edges, insert their marked cells into the pending occupancy. In `fill`, choose the lowest vacant cell of the current column. Try all disjoint internal placements whose first cell in column-major order is this cell. This is exhaustive by the same first-uncovered argument as above. Advance only on a full column and discard it. Accept only at simultaneous terminal nodes after all columns, with empty pending occupancy. Failure at the roots therefore proves impossibility.

**Implementation bounds.** A row-step tile fits in a five-by-five mask. The join needs at most $`5H\le75`$ bits while filling a column, stored in an unsigned 128-bit integer. After a full-column shift it needs at most $`4H\le60`$ bits, stored in 64 bits. In a placement's first column there is always a set bit below $`H`$, so the low-word first-bit operation is valid. Trie nodes are created after their children. Compaction marks reachable nodes and copies them in increasing index order, renaming each child before its parent. The memo table is cleared each row. It checks every key component. Union keys have their first index offset by the capacity, separating them from transfer keys. The transfer key is the old nonempty node and carry, the join key the two nonempty nodes and pending mask. Node depths determine the column. No fingerprint alone licenses reuse. An exhausted node table exits with an error. The row counts recorded after each step are language sizes modulo $`2^{64}`$ for diagnostics. The decision uses the language itself.

## Conclusion

The replay gives failure for every surviving smaller region. [A separately implemented computation](second.md) checked the same exclusions, including a fresh enumeration of all candidate sizes. Together with the coordinate witness this proves the asserted minimum. No claim about uniqueness, other polyominoes or general asymmetric L shapes follows.
