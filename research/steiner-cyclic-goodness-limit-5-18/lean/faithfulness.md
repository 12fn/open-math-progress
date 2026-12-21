# Formal statements and the paper proof

The Lean namespace is `Cyclic`. The formalization uses Lean 4.33.1
and prebuilt Mathlib. The single compilation unit [Main.lean](Main.lean)
can be checked without writing compiled modules.

* `STS V` is a set of sets of points, each containing precisely three
  distinct elements. The pair field requires exactly one block through
  any two distinct points. The ordering `e : V ≃ Fin v` sends points
  to positions. `steps s i` is the value of the cyclic difference
  `i-s` on this finite type. `steps_cases` proves its usual formula.
  `Good S e k` forbids a block with all its point positions less than
  k steps from any start.
* `upper` allows arbitrary point types and orders. In the formal proof
  a triangle of shorter distances has one side at least K unless
  some K-window contains it, by `window`. The lemma `localScore`
  uses the triangle inequalities. The sum uses ordered pairs with
  weight zero on the diagonal, which doubles the paper total. As in
  the order-21 proof, rotating an ordered pair through its completing
  point gives a permutation. No automorphism of the family is assumed.
* `Pack v k F` describes blocks that each contain a pair at distance
  at least k. For any distance weight w, the intended linear form F(w)
  is the sum of w over starter distances, with one term for the short
  orbit. The formal invariant uses only indicator weights `hit d`.
  At each unordered pair of distance d the integer F(hit d) is
  nonnegative, is positive exactly for covered pairs, and if equal
  to one implies uniqueness of the covering block. `Counts.plus`
  proves this invariant survives union. Truncation of the information
  above one is sufficient since `Pack.design` requires one everywhere.
* `Pack.row` proves the invariant for developing a single starter,
  including the folding of its longest difference. `edge` proves
  existence and uniqueness of a translation on pairs at the same
  shorter distance. `shortOrbit` handles the cosets for v divisible
  by three. `close` justifies the window condition.
* `R` and `P` are prefix sums with steps one and two. This permits
  proofs of distance multiset equalities by telescoping with an
  arbitrary weight. `runRows` implements a nested run of position
  pairs. `endpoints` verifies the four formulas and three small cases
  in the appendix. `rising` and `sloping` describe consecutive pieces
  of the middle construction between omitted indices and rotation
  breakpoints. In a sloping piece the coordinates can be interchanged
  and indexed in reverse since only the distance inventory matters.
  `insertRow` uses the three distances minus one as parameters.
  All range constraints, both possible folds, pair coverage, and
  the window threshold are verified by Lean.
* `feasible v` takes all systems with point type `Fin v` and all
  orderings. Every system of size v can be transported there by
  relabeling. Moreover `upper` already bounds every point type,
  and all lower witnesses live on this point type. `Lc v` is the
  natural-number supremum. `bounds` proves it is attained on the
  stated domain, as well as both inequalities. `exact_progression`
  gives the target equality. `full_limit` uses the real epsilon
  definition along the admissible integers. Natural subtraction
  in the lower bound agrees with ordinary subtraction here.

The search and Python checkers contribute no axioms. The generated
case applications specify concrete integer expressions, with no
reliance on trusting their generator.
