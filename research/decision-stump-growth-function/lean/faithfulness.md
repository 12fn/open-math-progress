# What the kernel checks

The source is [Leboeuf, LeBlanc and Marchand, 2022, pp. 8–10](https://arxiv.org/pdf/2210.10781#page=8).
Run `FC=~/lean/formal-conjectures bash lean/check.sh` from the project root.
The script uses the existing Mathlib build in that checkout, checks fresh local
modules in dependency order with Lean 4.33.1, and checks the printed axiom
lists. All local theorems below are in namespace `Stump`.

## Statement

* `Orders.lean` defines `Sample m l` as `Fin m → Fin l → ℝ`. Each index is
  an example. `Injective x` says the feature vectors of distinct examples
  differ. This amounts to enumerating the paper's sample of cardinality
  $m$. Conversely, forgetting the enumeration gives a sample. The bijection
  transports all parts and labels without changing counts. Both parameters
  are positive natural numbers in the final statements.
* `below x i t` filters all example indices by $x_{ai}\le t$ with a real
  threshold. `Ix l` is `Fin l × Bool`. The Boolean selects this filter or
  its complement in `side`, implementing both signs in §5.1, including at
  ties. `realizable x s` asks for one such signed test with side exactly $s$.
  `side_chain` proves nesting at a fixed sign and coordinate.
* `Growth.lean` defines `sides` by the test above and the two strict
  nonemptiness conditions $`1\le |s|<m`$. `parts s` is the finite **set**
  of two finite sets $`\{s,s^c\}`$. `splits` is the image of `sides` under
  `parts`, so all repetitions and orientation are forgotten. This is
  precisely Definition 5 for $a=2$ because a nonconstant output needs
  distinct labels on the two leaves and either such assignment works.
  `twice` proves the factor of two, including at a balanced split.
* `binary` represents each labeling by the set given the positive label.
  Assigning the same label to both leaves yields either constant. Distinct
  labels give the signed sides already counted. Thus inserting the empty
  and full sets implements the binary case of (1).
* `theorem7` states that the right hand side of (4) is the greatest
  attainable split count in the sense of Definition 6. The sum is over
  `Ico 1 m`, i.e. $1,\ldots,m-1$. `exact_counts` proves the undivided
  equality with twice the count, so natural-number division loses nothing.
  The same theorem proves the upper bounds even for repeated rows and
  gives one injective sample attaining the bound at every rank.
  `growth` states the corresponding greatest attainable binary count.

## Proof correspondence

| File | Argument in [the proof](../proof.md) |
|---|---|
| OddCut | Rational weights, bipartite cut bound, odd-cut uncrossing and Tutte via Mathlib's `SimpleGraph.tutte`. Preservation of weights suffices because the two coloring properties are explicit hypotheses. |
| Network | `Band` carries $m,r,k,t$ and the necessary inequalities. Outputs consist of free starts, all rank-$`k`$ labels, and higher labels. Inputs are a second copy of the higher labels. `moved` and `fixed` verify the two transposition properties. |
| Flow | `share` divides mass equally among neighbors. `incoming` proves equal total incoming mass at equal ranks by transporting along a permutation. `matching` instantiates the odd-cut theorem. |
| Routes | `Routing` gives an involutive mate function. `covers` proves a bijection at every routed rank between starts and used outputs. `paired` indexes the disjoint pairs by a feature and a Boolean. |
| Chains | `Good` records sizes, nesting, disjoint ends and distinct-set counts. `hall_step` uses double counting and finite Hall. `through_middle` finds the first rank with at least $2\ell$ sets. |
| Saturation | For $2\ell>W_r$, the formal proof applies `through_middle` to $\lfloor W_r/2\rfloor$ features when positive. At most one top set remains. Pair that set (or any top set if none is missing) with a disjoint mate and fill the remaining slots with this pair. Complete downwards. This alternative to the paper proof's extra vertex works also for $m=1$. |
| Orders | `pref` glues the two chains using complementation. The first prefix index containing an example is its coordinate, cast to $\mathbb R$. `cuts`, `distinct` and `realized` prove the threshold, injectivity and realization properties. |
| Growth | Rank upper bound, simultaneous attainment, unordered split and binary counting, and the three final statements. |

The proof is symbolic throughout. There is no finite table, external search,
or large decision computation in the Lean dependency chain. Each final theorem
reports exactly `propext`, `Classical.choice`, `Quot.sound`. The multiclass
corollary in the paper proof and the extra finite assertion about one ordered
list working for many feature counts are outside these Lean statements.
