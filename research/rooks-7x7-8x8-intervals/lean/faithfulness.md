# Mapping the Lean statements to the problem

The source for this item is [Erich Friedman, November 2011](https://erich-friedman.github.io/mathmagic/1111.html).
Take the row index as the lower endpoint, the column index as the upper
endpoint, and the piece type from the Rooks heading. Only row zero is at
issue. The arXiv paper in the prior-work notes is about domination.
It supplies no hypotheses to the Lean proofs.

All definitions and theorems below are in the `Rooks` namespace of
[Rooks.lean](Rooks.lean). See [the paper proof](../proof.md) for notation.

| Problem or proof object | Lean representation |
|---|---|
| Board and pieces | `Square n` is a pair of indices in `Fin n`, row first. `Board n` is a finite set of these pairs. Every subset is permitted. Set membership means exactly one rook is present, and `B.card` counts the rooks. |
| Attacks under ordinary blocking | `along B f g p` fixes coordinate `f` and uses strict comparison in coordinate `g`. Each side contributes its own 0 or 1 for existence of a rook. On a nonempty finite ray the unique closest rook attacks and every farther rook is blocked by it. Thus the existence indicators give exactly the number of distinct attackers on that line. `attacks` adds the two perpendicular lines. Their only common square is the target, excluded by strict comparison. |
| Vacancies attacked exactly i times | `bin B i` filters the complement of the board in all squares. Attacks on occupied squares impose no conditions. |
| Equal use of all integers in [0,b] | `Balanced B b` requires a common natural number `t > 0` for every bin from 0 to b inclusive and requires every vacancy to have count at most b. This excludes both the completely full board and any count outside the interval. |
| Active lines and mixed squares | `rows` and `cols` are coordinate images of the rooks. Their cardinalities are u and v. Their complements have sizes r and c. `mixed` is the disjoint union of the two products with exactly one active coordinate. |
| Line counts | `classify`, `zero_bin`, `mixed_count`, `mixed_le`, `room_for_three` and `total` give the geometric and counting steps. `many_singles` counts lines with a single rook by summing the sizes of projection fibers. `forced` is inequality (3). Natural subtraction realizes the maximum with zero. |
| General obstruction | `area` bounds the active rectangle. `no_four_equal` only assumes positive equality of bins 0 through 3, even if there are vacancies with larger counts. `no_long` applies it to any endpoint at least 3. |
| Short intervals | `one_test` and `two_test` are implications from actual boards to necessary conditions. `TwoTest` checks the total again so truncated subtraction cannot validate a negative rook count. `index` packages each image cardinality with the proof it is at most n. |
| Seven cells | `item7` explicitly quantifies over every board of sizes 7 and 8 and lists the seven negations. It follows from `seven` and `eight`, which cover all positive endpoints, with the exception of endpoint 2 at size 8. |
| Extra minimum | `small_eight` leaves only full rectangles for candidate sizes below 16 passing `TwoTest`. `gaps` counts internal empty lines. `doubles_full` and `full_equation` count exactly the doubly attacked vacancies there. `eight_lower` proves the bound. `exampleBoard` uses zero-based indices 1, 2, 5, 6 on each axis, matching the GS illustration. `example_ok` and `minimum_eight` prove attainment and optimality. |

The hand proof sorts the two line counts by symmetry. The finite Lean
decisions use **both** orders, over all of `Fin (n+1)` on both axes.
The three exhaustion lemmas, `small_eight` and the checks of the concrete
board use `decide +kernel`. The proof reads no generated arithmetic
table and calls no external solver. The link from nearest visible pieces
to occupied rays is the elementary interpretation above. The file does
not implement a separate move generator or formalize historical claims.

Run `bash verify.sh` from the project root. The audit checks the dependency
reports for the five principal results and verifies that two deliberately
false finite statements fail for the expected reason. The proof uses
Lean 4.33.1 and the prebuilt Mathlib supplied via `FC`.
