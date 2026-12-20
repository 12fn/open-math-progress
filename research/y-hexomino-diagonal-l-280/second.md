# Second implementation (separate code for the same reduction)

[The main proof](proof.md) uses the standalone checker `verify_all.py`, `check.cpp`, `corners.py` and `rows.cpp`. This second route is separate source. It has its own board enumeration, tile generation, representation of families, search and transcript verification. The programs were written in the same investigation. They share the mathematical reduction, including the possibility of meeting two scans at a strip, and they run on the same machine. This is independent implementation, not independent authorship.

[The second dispatcher](crosscheck.py) varies \(w,h\) directly up to the area bound. It computes the weight of the outer square minus that of the translated notch and compares it with twice the tile count modulo four. It tests that its own plans exhaust the survivors. The full second computation accepts a negative record only when its own executable reports failure to tile and reproduces all the recorded counts. The `--part boundaries` option is a separate comparison with the primary solver.

## What the records mean

* [cert/small.txt](cert/small.txt) contains T records for 9 tips, C for 15 short notches, Z for 44 individual boards. T collects the successive numbers of reachable masks after each required row. C records a recursion count. The meanings of Z and B are below.
* [cert/Z.txt](cert/Z.txt) adds 29 Z records. These specify width, side, scan mode and family sizes before each successive row or diagonal up to termination.
* [cert/B.txt](cert/B.txt) contains 12 records with width, side, top depth, gap height, then the two final family sizes. The cuts can differ from the primary plans. For a direct comparison, `python crosscheck.py --part boundaries` runs the primary program at precisely these cuts under the scope wrapper. Both families can contain trillions of distinct masks, although a diagram may use only a few million nodes.

The positive control is the published panel. The primary checker also has to reject a false NO on that tileable region. The second route's role is to check the lower bound.

## Small obstructions

[strip.cpp](strip.cpp) computes explicit sets of reachable masks in a strip of constant width. Each state records occupancy of the next four rows. Start from the zero mask. Fill holes in the current row from left to right. Each new tile has its topmost row at the current row. A horizontal bar may start one row farther down if its bump is in the current row. Generate all positions and orientations with the given first cell and reject intersections. Shift completed rows and retain distinct results. A fifth row, stored separately during filling, becomes the fourth after the shift. Full mask equality resolves any hash collisions. Failure means no pattern is reachable at the required depth, exactly the obstruction used in the proof. Exceeding the exploratory size threshold does not produce an accepted zero.

[search.cpp](search.cpp) lists placements by bar endpoint and maintains a table of intersecting placements. It branches on a cell with few currently available placements, blocks the intersecting rows of the exact-cover matrix and updates the option counts. Any uncovered cell with no option rules out a branch. Undoing these changes restores the parent. Randomization only orders branches and breaks ties. The command uses seed zero, order 1 and a million-node limit. A limit reports `?`, rejected by the dispatcher. Successful negative checks exhaust all possibilities.

## Binary decision diagrams

[zdd.cpp](zdd.cpp) and [second.cpp](second.cpp) use the same binary engine **within this second computation**. Its variables are cells, ordered by column then row. A node represents a family of subsets of the unprocessed cells. Terminal 0 is the empty family and terminal 1 contains exactly the empty set. The triple \((x,l,h)\) means all sets in \(l\), together with the sets in \(h\) augmented by cell \(x\). Child variables come strictly later. If \(h=0\), return \(l\). Node interning compares actual triples.

The scan begins at terminal 1. In a full scan process either rows (mode 0) or diagonals (mode 1), sorting ties by column. In a two-ended scan process rows from each edge toward the strip. Assign every contained tile to its first cell in the processing order, which differs from the variable order.

After a prefix, the sets are exactly the possible occupied cells beyond the prefix, with every placed tile meeting the prefix. At focus \(c\) there are two cases.

1. Keep all sets containing \(c\), removing \(c\) from each.
2. For each tile \(T\) starting at \(c\), keep all sets disjoint from \(T\) and add \(T\setminus\{c\}\) to each.

Take their union. Case 2 ensures that the newly covered focus was previously free. All possible continuations fall into one of these cases, proving the invariant by induction. A complete scan succeeds exactly when its family is nonempty.

`take` implements these operations by walking the sorted cell list and retaining the appropriate branch at each affected variable. An absent variable is necessarily absent from every represented set. For a new nonfocus variable, `make(x,0,z)` forces it present. Variables earlier than the next affected position recurse on both children. `step` factors out an unchanged prefix of the variable order. `add` computes union by splitting on the smallest leading variable. The operand missing that variable contributes only to the low branch. Interning and the rule for a zero high child preserve semantics.

Single-cell transforms are cached using a negative operation identifier disjoint from union's nonnegative node indices. Each focus gets a block of 128 values. The already-covered operation uses offset 8, placements use offsets 16 through 72 in steps of 8, and the number of remaining cells, at most 6, separates their suffixes. For a fixed orientation there is at most one translate with given first cell, since each order is translation invariant on contained cells. The bound of eight placements per focus is checked. Each cache hit compares both components of the key. Collection preserves reachable nodes by marking from the root and copying children before parents, clearing caches. An exhausted table is fatal. Family counts are diagnostic unsigned 64-bit sums. No count determines acceptance.

## Two-ended binary join

For B, [second.cpp](second.cpp) uses the same strip decomposition proved for the primary method. Its scan operations are per cell. It reflects the board horizontally for \((w,W)=(36,41)\) to change the order of the join. After the two scans the families contain only strip cells. Generate every contained internal Y, ordered by its first strip cell in column-major order.

At each cell, traverse both diagrams concurrently. If the pending mask from internal tiles contains this cell, both diagrams must omit it. Otherwise either exactly one diagram includes it, or both omit it and a new internal Y must cover it. In the latter case try every disjoint internal Y starting here. Shift the mask one cell and continue. Each placement is confined to the strip and its last cell is processed before the end. Thus simultaneous arrival at the accepting terminals after the final cell suffices. The failed-state cache compares both node indices, the position and the complete pending mask. Its hash is only for indexing. The pending mask has 128 bits, enough for the five-column span at height at most 15. This proves the binary join criterion independently of the implementation in `rows.cpp`.
