# Correspondence with Chang, Chen and Yan

See [arXiv:1103.2203, §§II and VII](https://arxiv.org/pdf/1103.2203) and [Filomat p. 36](https://www.pmf.ni.ac.rs/filomat-content/2013/27-1/F27-1-4.pdf#page=14). All project declarations are in namespace `Gasket`. The main statements are in [Main.lean](Main.lean).

## The objects being counted

* In `chang_chen_yan`, the only hypothesis is that the natural number $d$ is positive. The corner type $A$ is `Fin (d+1)`. Auxiliary lemmas use an arbitrary finite label type with decidable equality.
* [Graph.lean](Graph.lean) defines `V A n` as the disjoint sum of $A$ and the interior vertices `Inside A n`. At zero this interior is empty. At a successor it is the disjoint sum of the two-element subsets of $A$ (`Edge A`, the junctions) and $A$ times the previous interior. The embedding `copy n i` sends corner $i$ to exterior $i$, any other corner $j$ to the unordered pair $`\{i,j\}`$ and interior $x$ to $(i,x)$. Thus the only overlap of different copies $i,j$ is the specified junction. `SG A 0` is the complete simple graph, and the next graph is the supremum (edge union) of the embedded graphs. This is the $b=2$ convention in §II and the complete-graph gluing on preprint p. 18. The equality `vertex_count` proves (2.3).
* [Count.lean](Count.lean) defines `count A n` as the cardinality of the sets satisfying Mathlib's `SimpleGraph.IsIndepSet` on this graph, cast into $\mathbb R$. `pinned n s` also requires, for every $i$, membership of its outer vertex **if and only if** $i\in s$. Thus $f,g,s,t$ use $`\varnothing,\{i\},A\setminus\{i\},A`$, respectively. No sum over choices of the exceptional corner occurs. The multiplicities in §III, in particular (3.1), and the stage-one specialization in §VII require this exclusive interpretation. The prose after (7.2) uses a subscript 4 in the all-corners description. The ratio display and the general $d+1$ description fix the intended $t_d$.
* `join` and `fill` are equivalences splitting subsets into their corner and interior choices and then the interior into junctions and copy interiors. `restrict_copy` identifies the induced boundary as `row`. `indep_step` says exactly that independence holds in every copy. These yield the exact count equations `pinned_zero`, `pinned_step` and `count_total`.

## Proof map

| Formal result | Mathematical step |
|---|---|
| [Matching.lean](Matching.lean), `legal_iff`, `M_split`, `chunk_size`, `M_count`, `first_stage` | Selected junctions form a matching on the unused labels. Splitting by one label proves the recurrence with both initial values and identifies the first stage. |
| [Base.lean](Base.lean), `ratio_bounds`, `ratio_mono`, `shift`, `base_good` | The consecutive matching-count ratios are monotone. The first positive stage has the four properties in `Good`. |
| [Glue.lean](Glue.lean), `glue_good` | The four properties are preserved. Mathlib's `four_functions_theorem_univ` on the lattice of junction subsets replaces the paper proof's one-bit summation argument. |
| [Geometry.lean](Geometry.lean), `total_card`, `glue_geom` | Each occupied junction contributes twice, each occupied exterior once. Summing geometric weights gives the exact power of $1+r^2$. |
| [Odds.lean](Odds.lean), `add_odds`, `sandwich`, `glue_odds` | The two ratios in (7.2) bound every single-corner insertion ratio and control the next step. |
| [Bounds.lean](Bounds.lean), `exact_step`, `nested` | The two sides of (7.1) nest as the stage increases. |
| [Limit.lean](Limit.lean), `entropy` | The limiting value is the supremum of the lower endpoints. The free and empty boundary normalizations converge to it and the exact denominator has the required limit correction. |
| [Count.lean](Count.lean), `positive_stages` | The abstract sequence `seq base n` equals the actual pinned counts at stage $n+1$. |
| [Main.lean](Main.lean), `for_corner`, `chang_chen_yan`, `accuracy` | Restore the full sequence starting at zero for the limit, identify the same $z$ for every corner by uniqueness, and state the inequalities for every $m>0$. The corollary gives positivity, nesting and width. |

In particular `Tendsto` uses the actual unrestricted graph count divided after taking the natural logarithm by the cardinality of the actual vertex type. There is no assumption of limit existence or of a recurrence. All denominators in (7.2) are positive by `accuracy`.

## Audit boundary

Run `FC=~/lean/formal-conjectures lean/check` from the project root. This uses the specified Lean toolchain and prebuilt Mathlib dependency paths. Only local proof modules are rebuilt in a fresh directory. The script checks the printed dependencies of both graph theorems against exactly `propext`, `Classical.choice`, and `Quot.sound`. It then alters the formula in a temporary copy and requires an elaboration failure at the proof. The Lean development is symbolic throughout. The Python example certificate is checked separately and does not enter any Lean statement.
