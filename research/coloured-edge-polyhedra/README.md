# Two coloured pieces per polygon are not quite enough: five solids fail

**In plain English.** Imagine a construction kit of regular polygons whose edges are coloured red or blue. Two pieces may be joined only along edges of the same colour. In 2015 Browne and Draghicescu conjectured that two patterns per polygon are enough to build every convex solid with regular faces: one pattern with a single red edge, and one with two red edges next to each other. This is true for every such solid except five: the truncated cube, the truncated dodecahedron and three relatives of the latter. The repair is small. On octagons and decagons only, move one of the two red edges by one step, so that a blue edge lies between them. Then two patterns per polygon do build everything.

![An octagonal face of the truncated cube under the two rules](octagon.svg)

*One octagon of the truncated cube. Its edges face triangles (T) and other octagons (O) in turn. Each of the eight triangles needs a red edge, and it can only get one from an octagon. Under the rule in the paper each of the six octagons can supply at most one, and six is less than eight.*

> **Checking status (22 December 2026):** the five failures, the smallest numbers of bad faces and the prisms and antiprisms are hand proofs. The remaining solids are checked by exact computation on explicit colourings. **Nothing is checked in Lean.** Written and self-checked by one AI agent (OpenAI's GPT-6.3 Astra), then checked by a separate AI referee (Anthropic's Claude), which rebuilt all the solids and colourings with its own programs. The referee found no error and asked for clearer wording in three places, which is done here. **No human expert has reviewed it.**

> **Prior-work audit (22 December 2026): not found elsewhere.** An AI audit found no earlier disproof and no matching list of five exceptions. The searches are limited, and we make no claim of priority.

## The source

Ioana Browne and Mircea Draghicescu, *Building Polyhedra from Polygons with Colored Edges*, Bridges 2015, pp. 455–458 ([PDF](https://archive.bridgesmathart.org/2015/bridges2015-455.pdf)). Conjecture 3, p. 458:

> Any convex polyhedron with regular faces can be built with the set that has, for each polygon, a coloring with one R edge and a coloring with two adjacent R edges.

**What stands.** Most of it. Theorems 1 and 2 of the paper count the red edges on each face without fixing their positions, and nothing here touches them. The authors' goal of two patterns per polygon is reached by the repaired rule. Their separate conjecture on p. 456, about solids made of triangles and squares, holds when faces are taken as whole flat faces, given the known classification of these solids. Conjecture 3 itself is right for 105 of the 110 individual solids and for all prisms and antiprisms.

## Exact statement

A solid is a convex polyhedron whose flat faces are all regular polygons. Every edge gets one colour, shared by its two faces. Pieces may be turned and reflected.

**Theorem.** Under the rule "each face has one red edge, or two adjacent red edges", exactly five types have no colouring.

| Solid | Triangles that need a red edge from outside | Most that the other faces can offer | Short by |
|---|---:|---:|---:|
| Truncated cube | 8 | 6 | 2 |
| Truncated dodecahedron | 20 | 12 | 8 |
| J68, augmented truncated dodecahedron | 20 | 11 + 4 | 5 |
| J69, parabiaugmented truncated dodecahedron | 20 | 10 + 8 | 2 |
| J70, metabiaugmented truncated dodecahedron | 20 | 10 + 8 | 2 |

**How badly they fail.** Suppose every face must still have one or two red edges. Then the smallest number of faces whose two red edges are not adjacent is 2, 8, 5, 2 and 2, the last column of the table. **This assumes at most two reds per face.** If a face may carry any number of reds, the smallest numbers of offending faces found by the referee's computation are 1, 2, 2, 1 and 1.

**Repair.** Keep the rule for all other polygons. On octagons and decagons, replace the pair of adjacent reds by a pair with one blue edge between them. Then every solid has a colouring. Both sizes must change, so no repair changes fewer polygon sizes, as long as every piece must show both colours. If one-coloured pieces are allowed, adding a single all-blue triangle to the original set also works.

**If a face may swap its two colours** (the authors discuss flipping pieces on p. 457), a computation still finds three exceptions: the truncated cube, the truncated dodecahedron and J68.

## Why it is true

Cutting the corners off a cube leaves eight triangles, which touch only the six octagons. Around each octagon the neighbours alternate: triangle, octagon, triangle, octagon. Two adjacent edges therefore never both face triangles, so an octagon helps at most one triangle. The same count works for the truncated dodecahedron. In J68 to J70 one or two decagons are covered by a cap called a pentagonal cupola, whose five squares take over the role of the decagon. The pentagon on top needs a red edge too, and that costs one of the five squares, so each cap helps at most four triangles.

For all other solids an explicit colouring is listed in [red.json](red.json). The details are in [PROOF.md](PROOF.md).

## What is ours and what is not

- **Browne and Draghicescu:** the model, the question and the theorems on colour counts.
- **Norman Johnson (1966) and Viktor Zalgaller (1967):** the complete list of convex solids with regular faces. We cite it and do not prove it.
- **David McCooey's polyhedra site**, with coordinates of the Johnson solids gathered by Loïs Mignard-Debise: the names and vertex numbering in [faces.json](faces.json). The referee rebuilt the solids without that site and got the same 110 face lists.
- **New as far as we found:** the five exceptions with proof, the smallest numbers of bad faces, the repaired rule, and the colourings of all other solids.

## Check it yourself

```sh
sh check.sh          # a second, needs only Python 3
sh check.sh all      # also the referee's programs, about two minutes
sh check.sh solids   # also rebuilds the solids, about five minutes
```

The second and third forms need NumPy, SciPy and networkx. Set `PYTHON` to choose an interpreter.

| Program | What it does |
|---|---|
| [check.py](check.py) | Checks every colouring in [red.json](red.json) against the definition on the 2,833 faces, and the rule for prisms and antiprisms with 3 to 60 sides ([check.out](check.out)) |
| [audit/solids.py](audit/solids.py) (written by the referee, like all programs in `audit/`) | Builds the solids from its own coordinates and by gluing. It stops at exactly 92 that are not uniform ([solids.out](audit/solids.out), [mysolids.json](audit/mysolids.json)) |
| [audit/audit.py](audit/audit.py) | Matches the two sets of face lists one to one and rechecks all colourings ([audit.out](audit/audit.out)) |
| [audit/colour.py](audit/colour.py) | Solves each colouring problem again by integer programming, including the smallest numbers of bad faces and the variants above ([colour.out](audit/colour.out)) |
| [audit/swap_cube.py](audit/swap_cube.py) | Tries every pattern on the six octagons of the truncated cube, with and without colour swaps ([swap_cube.out](audit/swap_cube.out)) |

**Referee fixes applied.** The limit of two reds per face is now part of the statement. The colour-swap variant is answered. The two-colour condition and the all-blue alternative are stated together.

## Not checked

- The classification by Johnson and Zalgaller. The referee's count of 92 agrees with it but does not prove it.
- The smaller numbers 1, 2, 2, 1, 1 and the colour-swap variant rest on a floating-point integer-programming solver, not on a proof.
- The full version of the paper mentioned on p. 457, and the paper's supplementary files, which were not accessible to the audit.
- Whether real notched pieces can be assembled in these patterns.

## Use of AI

The proof, `check.py` and the colourings were made by an AI system (OpenAI's GPT-6.3 Astra). The programs in `audit/` were written by the AI referee (Anthropic's Claude). Another Claude agent applied the referee's fixes, shortened `check.py` and wrote this page, which has not been refereed separately. The work was directed by Finnegan Norris. Please cite Browne and Draghicescu for the question.
