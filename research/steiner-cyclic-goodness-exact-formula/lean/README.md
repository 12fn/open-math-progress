# Formal statement and checks

Run from the project root with Lean 4.33.1 and the installed Mathlib build.

```bash
export FC="$HOME/lean/formal-conjectures"
bash scope.sh bash lean/check.sh
python3 -B lean/generate.py | cmp lean/Exact.lean -
```

The first command after the export checks [Exact.lean](Exact.lean) without producing compiled modules. The [axiom reports](verified.txt) contain only `propext`, `Classical.choice` and `Quot.sound`. The comparison is optional. It regenerates the one-file proof using selected parts of [the supplied source](../base/lean/Main.lean), [Color.lean](Color.lean), and proof terms generated from the new tables. The extra source fragment depends on the preceding declarations in Exact.lean. Lean checks the final file directly, independently of all Python and C++ programs.

## Scope

* `Cyclic.STS` requires triples of distinct points and exactly one block through every distinct pair. `Good` uses all starting positions and the forward differences modulo the order. `feasible v` quantifies over all STS on the positions and all bijections to positions. This permits arbitrary systems since a bijection to positions transports a system to that point set. `Lc` is the supremum over natural lengths.
* `upper` applies to arbitrary point types and orders. `exact_witness` proves feasibility of the stated integer quotient at every admissible order from 37 on. `exact_formula` proves equality of the supremum to that quotient. Together these show it is a maximum. The additional impossibility claim about translation by one in Section 1 of the paper has a paper proof only.
* The [base formalization notes](../base/lean/faithfulness.md) describe the weight bound, the ordinary pack invariant, the step-one and step-two prefix sums, and the three inherited sharp cases. The bound on the difference in `Pack.runRows` has been relaxed by one for the new endpoint pairs and its proof rechecked. The new `nearEnd` and `nearMid` use $d=s-1$, so the endpoint differences are 1 through $d$ and $d+2$.
* A colored pack `CP` evaluates a linear form on weights indexed by distance and start residue. As in the base, a count of one gives existence and uniqueness, and adding packs takes the union of the block families. `tag_shift` controls the start residue under translation. `cedge` restricts the ordinary edge lemma to one translation class. `CP.row` proves the three contributions of a colored row, including the possible reversed orientation of the last edge. `CP.forget` converts the pack to an ordinary one when the three color contributions group into equal inventories.
* In each colored case, Lean checks every row, the permutation of the key weights by associativity and commutativity, then the exact sum of the interval contributions by telescoping and ring normalization. Parameters in the lemmas named `order...plus` range over all naturals. The numerical part is the first order, with increments 36 or 108 according to the lemma statement. Each singleton has its own lemma. The final case split is proved by integer arithmetic.
