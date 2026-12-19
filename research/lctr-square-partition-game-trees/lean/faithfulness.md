# What the Lean theorems count

The reference is [Gottlieb, Krnc and Muršič, arXiv:2207.05599v2](https://arxiv.org/pdf/2207.05599v2). All Lean declarations below are in namespace `LCTR`.

## From the paper to the definitions

| Paper | Lean in [Game.lean](Game.lean) | Correspondence |
|---|---|---|
| §2.1, partition and Young diagram | `Shape` | `w i` is the length of row $i+1$. The natural-number widths are antitone, and `stop` says `w r = 0`. Thus all widths from `r` onward vanish. |
| Size of a partition | `Shape.area` | Sum of the first `r` widths. Extra zero rows have no effect. |
| $\lambda[1,0]$ | `Shape.top` | Shift the widths by one and decrease the row bound by one. |
| $\lambda[0,1]$ | `Shape.left` | Subtract one from every width, truncating at zero. Any newly empty rows are trailing zeros. |
| §2.4, tree nodes | `nodes e s` | On a nonempty diagram count the root and the two recursively computed contributions. Equal descendants are counted with their multiplicities. |
| §3.1, LCTR | `lctr := nodes 1` | Each of the two moves exists at every nonempty position. An empty diagram contributes one terminal node. |
| §3.2, Downright | `downright := nodes 0` | A top move means stepping down and a left-column move means stepping right. An empty result contributes zero, so only steps to existing boxes give children. |
| §7.2, square | `square n`, `square_area` | Width $n$ for the first $n$ rows, zero thereafter. Its size is proved to be $n^2$. |

Every finite nonincreasing list of positive integers gives a `Shape` by padding with zeros and taking its length for `r`. Conversely, deleting the zero suffix of any such `Shape` gives a partition. Two encodings give the same partition exactly when their width functions agree. The theorem `nodes_ext` proves that equality of widths suffices for equality of counts even for different row bounds.

In particular, `s.w 0 = 0` tests emptiness. On a nonempty shape the top result is nonempty exactly when row 2 exists, and the left result is nonempty exactly when row 1 has at least two cells. These are precisely the Downright legality conditions. Iterating the restrictions gives the southeast subdiagram of the rook's current box by the paper's equation (1). Each recursive call decreases `s.r + s.w 0`. The definition counts the tree recursively without a depth cutoff or any identification of repeated positions. Both moves from one box give leaves in LCTR, in agreement with Lemma 25. Table 1's staircase entries also count coincident subpositions separately.

For $n=0$ the paper has no box on which to start Downright. Lean includes this case by using the same empty-child convention as in the recursion. The positive-size result is independent of any choice of starting play on an empty board.

## Proof structure

* [Rectangle.lean](Rectangle.lean) proves the shifted product identity, convergence to one and the strict fixed-area comparison `rect_lt`. Its `rect h x k` is $P_h(x;k)$ in [the paper proof](../proof.md).
* [Rows.lean](Rows.lean) proves `row_nat`, `row_sum`, `rect_nat`, and `row_convex`. Convexity follows by multiplying nonnegative, nondecreasing convex functions on the nonnegative half-line.
* [Game.lean](Game.lean) proves `nodes_formula` by first-move induction. The use of Pascal's identity in `row_split` and `score_split` proves the row sum satisfies exactly the required recursion. No binomial path-count assertion is assumed.
* [Mixture.lean](Mixture.lean) uses $j=h-1$ to index the rectangles. The functions `weight` and `profile` realize the decomposition. Theorem `mix_bound` applies finite Jensen to each row.
* [Conjecture27.lean](Conjecture27.lean) proves the equality case, then `conjecture27` (both maxima), `square_counts`, `node_relation` and `sharp_bounds`. The last theorem gives both sharp inequalities and both equivalences for equality. Counts are written with one added to each side of the usual formulas to avoid natural-number subtraction.

## Rechecking

From the problem directory run `FC="$HOME/lean/formal-conjectures" python3 lean/check.py`. The wrapper uses the installed Lean 4.33.1 and the prebuilt Mathlib dependencies under FC, with no Lake update. The local FC manifest pins Mathlib v4.33.1 at `0df444a360eaa60ab8c11dca51a86af692955474`. Each run compiles the source files in a fresh subdirectory, checks the five printed axiom reports and tests a false modified count. The only axioms reported are `propext`, `Classical.choice` and `Quot.sound`. No numerical search or finite enumeration enters the Lean proof.
