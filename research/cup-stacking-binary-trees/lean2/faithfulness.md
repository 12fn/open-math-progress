# Cup stacking on every vertex of a complete binary tree

The claim here is the range **h ≥ 4** of Veselovac, Conjecture 5.1, and Fay–Hurlbert–Tennant, Conjecture 30. The [parent account](../README.md) distinguishes this range from assertions about smaller heights. The [original Lean statement comparison](../lean/faithfulness.md) gives the source passages about the game. This development uses those definitions unchanged.

## Statements to inspect

[All.lean](All.lean) gives two formulations.

```lean
theorem Cup.allTargets (h : ℕ) (s : Cup.V) (hh : 4 ≤ h) (hs : s.length ≤ h) :
    Cup.Solvable h s

theorem Cup.stackable (h : ℕ) (hh : 4 ≤ h) :
    Cup.Game.Stackable (Cup.treeGraph h)
```

The first theorem quantifies over all paths of length at most the height. The second quantifies over the vertices of a Mathlib graph and measures jumps with that graph's own distance. Neither theorem takes a certificate, a solver or a finite-range hypothesis as a premise.

## The board and the legal moves

* [Cup/Defs.lean](../lean/Cup/Defs.lean) represents a vertex by a list of Booleans. The empty list is the root. Each entry specifies one downward edge. [Cup/Graph.lean](../lean/Cup/Graph.lean) restricts to paths of length at most h in `TV h`. Adjacency in `treeGraph h` is exactly appending one bit in either direction. This gives two children at each depth below h, with all leaves at depth h. `treeGraph_connected` and `card_TV` establish connectivity and the count 2^(h+1) − 1.
* The distance in `Cup.dist` drops the common prefix, then adds the two distances to the common ancestor. `treeGraph_dist` proves equality to Mathlib's graph distance. This also gives the length of the unique simple path on a tree.
* A configuration records a natural number of cups at each path. `Cup.init h` places one cup at each vertex of the tree and zero elsewhere. The constructor of `Cup.Step h` requires two vertices in the tree, both occupied, at distance exactly the size of the source stack. The distance condition rules out a self move. `Cup.move` empties the source and adds all its cups to the destination. Other vertices keep their loads. No condition is imposed on intermediate vertices. A vertex once empty stays empty by `Reach.zero_stays`.
* `Cup.Reach` is the reflexive transitive closure of this step. A proof gives a finite sequence of legal jumps. `Cup.solved h s` has precisely 2^(h+1) − 1 cups at s and zero everywhere else. `Cup.Solvable h s` requires that s belongs to the tree and that this configuration can be reached from `init h`.
* [GraphGame.lean](GraphGame.lean) defines `Game.Jump` for graphs using distinct occupied vertices, whole-stack transfer and `SimpleGraph.dist`. `Game.Target` uses one cup per vertex and a final pile of `Nat.card` cups. `Game.Stackable` means that each target has its own solution. `Step.graph`, `Reach.graph` and `Solvable.graph` restrict any play of the path game to the actual vertices. The last step uses both the graph distance theorem and the cardinality theorem. This direction suffices to obtain the graph conclusion.

## How the proof reaches arbitrary targets

The ingredients come from the [root proof](../lean/Cup/Main.lean), the [descent in allv2](../allv2/proof.md) and the [computer-assisted proof in grind3](../grind3/proof.md). The provenance recorded by [grind3/RESULT.md](../grind3/RESULT.md) for the earlier project and allv2 is `research/cup-stacking-binary-trees/` at `4b4bab0f0285435e5f7a6cb89e4187e816a97a47`. The build reads the supplied sibling directories.

1. **Symmetry.** `A h t` solves the all-false path of depth t. [Transport.lean](Transport.lean) proves that flipping specified bits at every depth gives a distance-preserving involution. `Reach.copy` transports a play. `A.any` sends this representative to a requested path of the same length.
2. **Exports.** In [Export.lean](Export.lean), `Z m l c` starts with a full height-m subtree and l occupied ancestors in a stem. The sibling branches above the subtree are empty. The intended target is c edges from the subtree root, with l < c. A play leaves every nonempty stack at path p of size `c-l+p.length`, exactly its distance to the intended target. The final jumps are deferred. [Plus.lean](Plus.lean) also defines `ZP`, which requires an empty stem at the end. `ZP.weaken` recovers `Z`. Both versions have separate split and shave proofs.
3. **Composition.** At complementary heights i and j above the leaves in opposite halves of a height-L tree, the distance is 2L−i−j. The original `Cross.real` and the lemmas in [Exchange.lean](Exchange.lean) turn exchanges of multisets of loads into actual jumps. A band `Band w K L` leaves every vertex above the bottom K+1 levels at one cup and requires load plus height equal to w for every occupied vertex in the band. Lifting to height m and taking w = m+c makes every such stack ready. `Reach.frame` permits a disjoint unused configuration to accompany a play. Shaving preserves the prepared band during the play on the upper tree. Splitting joins the two child plays, sending the root with one child's stem.
4. **Descent.** [Descent.lean](Descent.lean) solves a subtree containing the target and prepares the off-path siblings. `Pending.step` allows several siblings and pending path vertices. `Pending.finish` uses an isometric embedding of the stem on the real target path, so ordinary Z suffices. `solve_ready` performs the remaining jumps to the occupied target, using conservation of cups to identify the terminal configuration. The one-level rule `A.next` uses `Z m 1 (t+2)` to pass from `A m t` to `A (m+1) (t+1)`.
5. **Closing columns.** [Closure.lean](Closure.lean) uses four consecutive heights and four-layer shaving to extend each fixed distance c. If b is the first height, the conditions 72 ≤ b+c and c+4 ≤ 3b suffice. For larger heights the required band fits by `shortBands`, proved using existing mixed states and `Cup.goodState_all`. The root is supplied by `Cup.theoremA`. Columns.lean (written by [gen.py](gen.py), not stored here) proves every depth through 100 at every admissible height. In the remaining descent, the off-path subtree has m = h−1, c = depth+1, hence 102 ≤ c ≤ m+2. `Cup.allExports` supplies exactly this full interval. The induction in `Cup.of_exports` then proves `Cup.allTargets`.

## Uniform construction and finite coverage

The formal proof changes the level schedule and reduces the finite tables. Its checks need only the witnesses selected for this proof.

| Distance or weight | Checked argument |
|---|---|
| w = m+c ≥ 65,536 | [Bands.lean](Bands.lean) and [Large.lean](Large.lean) prove a balanced four-layer band at `level w` and `ZP m l c` for every l < c and m ≥ `level w`. They also prove 4·`level w` ≤ w. |
| 5,400 ≤ w < 65,536 | [Buffer.lean](Buffer.lean), [Kits.lean](Kits.lean) and [Medium.lean](Medium.lean) use extra donors and levels 31 and 37. The corollary `Large.improvedExport` applies whenever w ≥ 5,400, w ≤ 4m and l < c. |
| c ≥ 2,701 and c ≤ m+2 | These inequalities imply m+c ≥ 5,400 and m+c ≤ 4m. |
| 725 ≤ c ≤ 2,700 | [Climb.lean](Climb.lean), BTable and XTable use four- and seven-layer bands and one starting export per c. `Cup.deepExports` combines them with the infinite interval. |
| 102 ≤ c ≤ 724 | [Span.lean](Span.lean), LTable and LowTable combine direct plays with more flexible receiver groups. `Cup.middleExports` proves all m with c ≤ m+2 in these columns. |
| Depth at most 100 | The finite beginnings, longer descents and `closeColumnWith` prove `Cup.bounded`. This includes every target of every tree of heights 4 through 100. |

For the uniform part, a group supplies packets from one half, while receivers in the other half start with prescribed loads. The four plays on 15 cups in [Groups.lean](Groups.lean) include the splits 6+9 and 7+8. Switching a split shifts one cup between the two classes of receivers. [Design.lean](Design.lean) proves the integer layout and divisibility conditions. [Packing.lean](Packing.lean) reserves consecutive sizes for exact adjustments. [Buffer.lean](Buffer.lean) also uses differences of three, with unit differences for the remainder. The packing relation consumes precisely the supplied multiset. [Segment.lean](Segment.lean), [Credit.lean](Credit.lean), [Top.lean](Top.lean) and [Prepare.lean](Prepare.lean) handle the path and upper part of the tree. [Half.lean](Half.lean) and [Assembly.lean](Assembly.lean) implement the two directions of transfer.

[Levels.lean](Levels.lean) uses 45 below 2^20, 100 below 2^46 after that, and the integer square root divided by 10 from 2^46 on. The two inductions first build the smaller donors and then supply the upper exports at strictly smaller weight. At the fixed levels 45 and 100 the upper plays cover all 147 required stem lengths. The balanced band has at least two fifths of the remaining stacks in each of the bottom two levels. The numerical estimates, recursive calls and the strict decreases are Lean proofs.

An additional route to large heights is kept in [Relay.lean](Relay.lean) through [VeryTall.lean](VeryTall.lean). It uses leaves holding 4 through 8 cups to relay selected stacks across the tree. The final all-height argument goes directly through `allExports` and does not need this alternative.

## What the kernel checks

The Python programs select paths, expand plays and propose allocations. They generate Lean declarations with explicit operands. Their exit codes and the external verifier's reports carry no logical weight in the theorem.

* Direct plays are replayed either on concrete trees or by a verified packed representation. [Heap.lean](Heap.lean) proves the ancestor and distance test for heap indices. [Packed.lean](Packed.lean) represents stacks as base-1024 digits in arbitrary-precision naturals. Each move checks the bounds, both occupancies, the distance, and that no carry occurs when adding to the destination. Zero padding is a no-op. A failed check gives a zero state, which cannot lead to an accepted nonzero final state. [Bank.lean](Bank.lean) checks the initial and final conditions at every vertex. [TailReplay.lean](TailReplay.lean) gives stem vertices compact indices and proves the distance tests for them as well. [Inventory.lean](Inventory.lean) verifies counts and composed checkpoints. The largest primer uses checkpoints to limit recursion depth.
* The arithmetic records group identical allocations. [Fingerprint.lean](Fingerprint.lean) proves injectivity of an exact base-2^48 encoding of multisets with cardinality below 2^48. [Allocation.lean](Allocation.lean) checks the load equation of each batch and exact equality of the receiver and packet inventories. [Records.lean](Records.lean), [Layer.lean](Layer.lean), [Cargo.lean](Cargo.lean) and [Seven.lean](Seven.lean) produce actual plays, including upper supplies for whole-tree exports and seven-layer bands.
* [Plates.lean](Plates.lean) checks plays on the bottom four layers of a height-seven tree. These use 240 cups, leaving the 15 upper cups in place. Lean recomputes the final population and proves how to repeat and combine groups. [Flex.lean](Flex.lean) uses them as an additional source of initial receiver loads at smaller weights.
* Concrete replay and batch tests use `decide +kernel`. Derived rows use theorems with explicit numerical side conditions. Complete intervals are proved by `rangeNil`, `rangeSucc` and induction, so deleting a needed entry or leaving out an endpoint cannot establish the interval. The proof does not assume that a particular search is exhaustive or that the source corpus is correct. [STATUS.md](STATUS.md) records the final axiom checks and build.
