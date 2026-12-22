# Scope of the Lean development

Run `FC="$HOME/lean/formal-conjectures" ./lean/check.sh` from the work directory. It uses the pinned toolchain and prebuilt Mathlib made visible by `lean/run.sh`. It builds the two imported local modules in a fresh directory and removes their outputs. The seven printed dependency lists should each consist of `propext`, `Classical.choice` and `Quot.sound`. The numerical certificates are checked by independent Python programs. There are no large finite computations in Lean.

This is a **partial formalization** of [the proof](../proof.md). In particular `Extremal.count` is a theorem with geometric hypotheses. The paper proof establishes why they apply. The formalization of the actual product-measure inequalities is separate. Here is how to interpret each file.

## Cycle.lean and §3

- `E` indexes tree edges and `C` indexes colours, with `col : E → C` naming the blocks. For edge `x`, delete it and arbitrarily label the two components by the two Boolean values. `side x a` is the component containing the edge `a`. The value when `x = a` is irrelevant. The field `compatible` holds because when `x` separates `a` from `y`, there is a connected subgraph containing `a` and `x` that avoids `y`.
- `Sep x a b` means that `x` occurs strictly between edges `a` and `b`. It is unchanged among retained edges by contraction of any others. `inside` proves the interval property using compatibility. In the path model `Arrow col i j` is exactly the arrow in §1, since the extreme edges have colour $i$. The Lean statement only needs cuts, so the path requirement need not appear among its hypotheses.
- `Peelable` means every nonempty induced subgraph has a sink, equivalently acyclicity for finite colours. `extract` takes a smallest nonempty subset without a sink and proves that the arrows there are exactly a permutation. Each orbit would itself be stuck, so minimality makes it one cycle. `Cuts.pattern_iff` proves the equivalence between failure of peelability and the retained-edge pattern (3) on such a subset. The argument in §3 from (3) to the common centre and actual coordinates is on paper.

## Count.lean and Sections 2–4

Take `V S A` to be the normalized volume of the projected vertex hull on the coordinates in `S`, with the edges outside `A` set to zero length. For §2's tight drawings, `width` is the number of active edges of a colour, `box` the product in (2), and `Perfect` equality on every projection with all edges active. The hypotheses `Laws` are supplied as a proof parameter.

| Field | Justification in the geometric model |
|---|---|
| `upper` | (2) for tree drawings with zero lengths allowed. |
| `empty` | The nonempty drawing has zero-dimensional volume one. |
| `lower` | The segment over one point in the sink argument in §3. |
| `subadd` | In its own coordinate separate edge `x` from the other active edges of its colour. The two height functions add after the root is put at zero. If the coordinate is absent, erasure does nothing. |
| `loss` | Strict loss for the selection in (3). The proof passes to the star and uses either of the strict inequalities in §3. |

`split_box` proves the matching product identity for this erasure. `Laws.trim` shows equality survives all contractions. `Laws.perfect_iff` proves the two directions of the criterion including the induction on projected axis sets. In `count` use as `X` the finite set of balanced path partitions of one tree, with an arbitrary naming of their colours for each partition. `G` is the tree automorphism group acting on these partitions. `M` is the invariant subset of perfect objects. The statement identifies its number of orbits multiplied by the group order with the fixed-point sum testing only peelability. The passage from actual polycubes to these sets, verification of the hypotheses, and summation over unlabelled tree shapes are paper arguments.

## Fibre.lean and Star.lean

- With arbitrary finite vertex index set `I`, the other coordinates are `b : I → D`. `liftHull b h` is the actual real convex hull of the lifted points. `join` adds the two vertical fibres over each common base point. `volume_subadd` proves subadditivity for product measure with Lebesgue measure along the height, by measuring the interval fibres. `volume_strict` proves strictness given interior and a missing point in the fibre sum. Both allow repeated base points.
- In `Star` take the axes to be `Option J` with `none` the distinguished last axis. `p` is the successor permutation. The centre is `none` in the point type. `some (i,false)` and `some (i,true)` encode $u_i$ and $u_{p(i)}-u_i$, respectively. `base` omits the last coordinate, `inner` and `outer` keep just the indicated contribution to the last coordinate. `Star.strict` proves the strict comparison of actual volumes in the second strict-loss proof of §3. It proves the interior and separating half-space arguments, and the missing point by averaging, for any permutation. Use Lebesgue measure for the base. Passing from product measure to normalized volumes, applying (2), and transporting the inequality to the cut model are on paper.

## Period.lean and Sections 5–6

- `coeff` gives a one-variable coefficient sequence for a list of edge-orbit weights, with false for 1 and true for 2. For the empty product the coefficient at zero is one and the others vanish. For a positive part of weight $w$ the coefficient at $`a<w`$ vanishes and otherwise is the old coefficient at $a-w$ plus the new coefficient at $a-w$. This follows by separating part size one from sizes greater than one. `onePart` and `twoPart` implement precisely these recurrences.
- A `Factor` represents one colour cycle with nonempty weight list and offset zero or one from $q$. `degree` sums list lengths minus one per cycle. A `term` multiplies the cycle factors. `weighted` sums such products with rational weights, exactly the form of (4) after choosing the colour cycles of larger total. The paper proves this reduction and the bound `degree ≤ 3*d-3`.
- `Vanish k` means the step-two difference of order $k$ vanishes for every positive argument. `coeff_order`, `term_order` and `weighted_order` establish this using recurrences and the product rule. `formula` proves the Newton expansion valid at every $b+2m$ with $b\ge1$, given the upper bound on term degrees. The sharpness construction, enumeration of schemes, verification of the six numerical rows, and group action on lengths remain outside Lean.

