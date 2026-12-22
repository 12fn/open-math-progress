# How the Lean theorem models Jeffs's question

The source is [Jeffs's dissertation](https://www.math.cmu.edu/~amzij/pdf/Amzi_Jeffs_Thesis.pdf), especially §1.3, Definitions 3.1.1 and 4.1.1, Corollary 4.5.13 and Question 7.2.10. The formalization uses incidence columns with an arbitrary finite row type. It does not assume all candidate codes have six rows.

## From codes to tables and back

This translation is an explanation in words. Only the part about tables (`realize`) is a Lean theorem.

* For a code take its words as the row type. Each neuron gives a column, the rows whose words contain it. Distinct words differ on some column, and the empty word is the unique blank row. Conversely such a table defines the word at row x as the set of columns containing x. Treating equal columns as one loses no support of an intersection, since repeating a factor changes nothing. Thus this conversion works for codes with duplicate or silent neurons as well.
* In **Model.lean**, `Generated N s` means that s is empty or is the support of a nonempty designation of columns of N. This is Definition 1.3.3 restricted to proper trunks, adjoining the empty set. It makes no difference to the surjection or isomorphism tests whether the empty trunk is checked separately. A nonempty designation excludes the blank row, so no full trunk is counted.
* `ofColumns` constructs a `Code` from a separating table with a blank row. The structure stores the resulting proper trunks as a finite set, including the empty trunk. `generated_closed` proves intersection closure. `saturated` proves the converse representation theorem by induction over a nonempty designation. `realize` proves that rereading the trunks of any `Code` as columns gives an isomorphic code. Hence all the modeled objects have actual neuron presentations.
* `Morph` requires each target trunk to have its exact inverse image in the source family. `Minor D C` asks for a surjective morphism from C to D. `iso_def` proves that the family transport definition `Iso` is equivalent to a bijection with morphisms in both directions. `orbit_eq` identifies equality of sets of isomorphic codes with isomorphism itself.
* `rank` uses Corollary 4.5.13 as the definition of rank, subtracting the one empty trunk. `rank_iso` proves invariance. `level` is a set of orbits, quantified over all `Code` representatives satisfying the two minor tests and specified rank. `width` takes its natural cardinality. The proof of `count` gives an explicit bijective correspondence with a finite set, so no infinite-set default value of natural cardinality is used.

## The interval

**Base.lean** uses rows 0 through 4 for a through e in the paper proof and row 5 for the blank word. B is already in the upper labeling. The Python certificate `checks/intervals/certificate.json` stores the lower family in other row labels, and `check.py` checks the relabeling. The extra empty support in each Lean family corresponds to a silent neuron. `rigid_test` and `rigid` force a permutation taking B into U to be the identity. Endpoint closure, separation and the blank row are checked here.

**Finite.lean** proves that every closed family between the labeled endpoints is B union one of the seven additions in `opts`, and that they all work. It uses the two forced intersections and a split on four membership propositions. `sizes` counts these additions by rank. Finite reductions use `decide +kernel` for the substantive checks.

**Result.lean** proves `normalize` by turning the two given surjections into bijections using finite cardinalities, then applying rigidity to the inverse composite. `below` gives the converse for inclusions. `unique_rep` rules out mergers. `count` gives the actual orbit count at every rank. `Neural.profile` and `Neural.counterexample` give the five counts and a failure of weak increase followed by weak decrease on the endpoint rank range.

The code formalizes the negative answer. The further theorem on ideal lattices and arbitrarily many peaks, in [intervals.md](../../intervals.md), is separate and is not in Lean. The dissertation's grading theorem is cited, not re-proved. Run `bash lean/check.sh` from the main folder with FC pointing to a prebuilt formal-conjectures checkout. It rebuilds the four modules (order: Model, Base, Finite, Result) and checks the axioms.
