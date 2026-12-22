# Correspondence with Zheng's chemical trees

See [the source](https://match.pmf.kg.ac.rs/electronic_versions/Match60/n2/match60n2_555-566.pdf), pp. 556–557, 559–561, 565, and the [paper proof](../proof.md). All Lean identifiers below are in namespace `Randic`.

## Domain

The model is the inductive type `Limb` in [Tree.lean](Tree.lean), with an extra root leaf understood. It is a direct recursive presentation of the trees. Here is the equivalence argument.

1. For each occurrence of a constructor take a **fresh** vertex, and add one separate root vertex. Connect each occurrence to the occurrence immediately containing it, or to the root if outermost. Even two identical subterms give disjoint occurrences. There are no loops or repeated edges. Every vertex reaches the root by following its parents. A deepest vertex on a hypothetical cycle would need two parents. Hence this is a tree. The external root has degree one. Each other vertex has one parent, so the constructors `tip`, `line`, `fork`, `fan` give degrees one, two, three, four, respectively. The number of constructor occurrences is `edges a`, so the order is `edges a + 1`.
2. Every finite chemical tree on at least two vertices has a leaf, for instance an endpoint of a longest path. Choose one as root. Each other vertex has a unique predecessor on the unique path from the root, leaving at most three children. Give the children arbitrary orders and encode them bottom up. The sole child of the root thus gives one value of `Limb`. Decoding it returns the original tree up to isomorphism by the parent relation. The chosen root and orders may change the representative. All statements concern existence or inequalities over all representatives, so multiplicity is immaterial.
3. `branched` detects any constructor of degree at least three. Its negation means a single chain of unary constructors ending in a tip, exactly a path. `path` proves existence for every order at least three and `path_index` gives the value for all these path representatives. Only orders at least ten occur in the finite theorem.

The constructor-to-graph equivalence above is the mathematical interpretation of the datatype. There is no separate Lean equivalence theorem with Mathlib's `SimpleGraph` or graph isomorphism quotient.

## Formulas and theorems

| Lean | Mathematical meaning |
|---|---|
| `index x a d` | Original sum on all edges of the limb, including its parent edge with parent degree $d$. Child calls pass the current degree. `index x a 1` is Zheng (1). |
| `pathValue x n` | $2\cdot 2^x+(n-3)4^x$, with real subtraction. |
| `normalize`, `excess` | Multiply by $4^t$ with $t=-x$. `gain` subtracts one per edge. `X t a (U t)` is exactly the normalized difference from the path of the same order. |
| [Exponent.lean](Exponent.lean) | `U,W,V` and `A,B,C,F` as in §1. `Root r` records $`3/4<r<4/5`$ and $F(r)=0$. `root_exists` and `Root.unique` prove existence and uniqueness on the positive half-line. |
| [Bound.lean](Bound.lean) | `upper` proves strict loss for any branched limb up to and including $r$. |
| [Family.lean](Family.lean) | `family k m` has $j=k+1$ fours in §4, with $m$ extra twos. `eventual_win` gives every sufficiently large order. `pair` and `pair_win` give the witness at $t=1$. |
| [Coupons.lean](Coupons.lean), [Crossing.lean](Crossing.lean) | `coupons a p` counts edges between degrees one and two as a real number. Here $p=2/d$ before raising to $t$. `fee` is $qa$ in §5. `crossing` proves that a nonpath tying or beating the path at $`0<s<1`$ beats it at every $t>s$. |
| [Threshold.lean](Threshold.lean) | `rivals n` restricts to branched limbs of order $n$. `bad n` is the set of positive $t$ at which some rival ties or wins. `cut n` is its infimum and `alpha n` is the negative of that cut. `cut_bad` proves attainment for $n\ge10$. The definition at smaller orders does not affect convergence. `mono_step` is nondecrease of the original endpoint. |
| [Result.lean](Result.lean) | `classification` proves both open and closed endpoint conventions and a nonpath tie at equality, in the original index. `poly` is $D$ in the proof. `zheng` is the p. 557 equation's left side $Z$. `solution` proves convergence, the unique negative root, strict separation of every finite endpoint, and $`Z(\beta)<0`$. `refutation` rules out convergence to **any** zero of $Z$. |
| `example117` | The explicitly constructed `family 9 0` beats the path at $-4/5$. The separate edge-list checker verifies a labelled example without interpreting Lean terms. |

## Verification boundary

Run `bash lean/check.sh` from the work directory. The wrapper uses Lean 4.33.1 and the prebuilt Mathlib under the directory specified by `FC`, defaulting to `~/lean/formal-conjectures`. Each project module is recompiled in dependency order. [Audit.lean](Audit.lean) prints theorem types and dependencies. The script checks for exactly `propext`, `Classical.choice`, `Quot.sound` on all seven audited results. The last test sends a one-sign change in the proposed equation through Lean and requires failure in the algebraic proof. All numerical comparisons in the Lean proof are small rational power inequalities. No table of generated trees or decimal approximations is imported. The 18-place enclosures and the original root's numerical location are additional results in the paper and Python checker. Lean needs only the coarser bracket and the strict sign at the true limit.
