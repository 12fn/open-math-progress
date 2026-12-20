# Lean 4.33.1 and the paper

Read [§2 and Definition 1](https://arxiv.org/pdf/2401.11912#page=2) and [Theorem 5](https://arxiv.org/pdf/2401.11912#page=8) with the following correspondences. The formal results are in namespace `Diversity`.

| Paper concept | Lean definition and interpretation |
|---|---|
| Alternatives | `Names` is a list of natural numbers. A ground set has `Nodup`. The standard labels are `List.range n`, starting at zero. |
| Linear order | `Rank` assigns a natural rank to each name, smaller being better. `Valid X D` requires unequal ranks on every distinct pair in X for every row of D. Only comparisons matter. Ranks outside X are immaterial. Every strict linear order on X can use its positions as ranks. |
| Domain | `Domain` lists rank functions. Repetitions of an order do not affect the existence of voters or the number of distinct views. All subsets of the finite set of linear orders can be listed. |
| Condorcet | `CD X D` quantifies over **all** lists P with entries in D and odd length. Membership permits repetitions. `Wins` means twice the number of votes exceeds the profile size. The conclusion is transitivity on X. Use `CD` together with `Valid`. |
| Triple restrictions | `Chain D a b c` witnesses the strict ranking abc. `Free` excludes its three rotations occurring together. Quantifying over every ordered triple includes both orientations. Repeated labels cannot satisfy the required chains. `no_rotations` and `transitive` prove the criterion from majority voting. |
| Restriction to S | `view S w` is the matrix of comparisons indexed by S in its list order. Equality of two matrices is exactly equality of restricted rankings. `view_eq` makes this explicit. |
| (6,s)-abundant | `Rich S D s` requires at least s entries from D with pairwise distinct views, equivalent to at least s distinct restricted orders by taking one preimage of each. `Abundant X D s` requires this for every duplicate-free six-element list contained in X, so every ordering of every six-set is covered. |
| Unitary and never conditions | `Rule` enumerates the six choices compatible with the identity, in the digit order in [proof.md](../proof.md). `Allows` uses the two banned three-letter words. `Follows` tests every increasing triple. `give_rules` proves the simultaneous choice exists. |
| Finite upper lemma | `EmptyTable n s` means every system has some six-set on which fewer than s permutation words are allowed. The type of a system accepts arbitrary naturals, but only increasing triples among the first n names matter. `score` uses a mathematical filter of `S.permutations` by `Follows` for each singleton word, interpreted by position. It is specified using classical decidability. |
| Exact value | `Optimum n s` asserts existence on n labels and exclusion of s+1 on every set of size at least n. The latter also excludes every larger threshold by the definition. |

## What the kernel proves

[Majority.lean](Majority.lean) handles arbitrary electorates. [Upper.lean](Upper.lean) chooses an order, sorts the available names by it, takes the first n and transports witnesses along the injection. It derives the exclusion from a local obstruction, without a hypothesis on maximal restrictions. [Finite.lean](Finite.lean) proves that counting ordinary permutations suffices for that obstruction. Sorting by each rank function produces a permutation. Distinct views give distinct permutations satisfying the same rules.

[Lower.lean](Lower.lean) verifies Boolean tests against the mathematical definitions. [encode.py](encode.py) packs the positions of the names from each certificate into four-bit fields. For example, the field at offset zero is the zero-based rank of label 1. For each six-set the script selects indices of s rankings whose matrices have strictly increasing binary encodings. The proofs check that the selected rows exist in sufficient number and their encodings increase. Equal matrices would give equal encodings, so even an encoding collision could only make the test harder to pass. The kernel checks all six-sets using `sublistsLen`, then `rich_mono` transfers the result to every enumeration of each six-set. Invalid rows, cyclic triples or insufficiently many distinct projections cannot pass the combined tests.

The generated `Case6.lean` through `Case9.lean` prove `witness6` through `witness9` unconditionally, using `decide +kernel` for the large tests. They do not rely on correctness of the generator. The separately implemented Python checker verifies the human-readable rankings and exact histograms directly.

## External boundary

[Results.lean](Results.lean) proves `exactEight` **given** `EmptyTable 8 42`, and `exactNine` **given** `EmptyTable 9 40`. The corresponding premises for `exactSix` and `exactSeven` are `EmptyTable 6 46` and `EmptyTable 7 43`. The theorem `exclusions` derives the requested general upper bounds from the two eight- and nine-point premises. These are explicit theorem arguments. The finite emptiness computations are supplied by the two external C++ implementations. No external computation is imported as a Lean proof. Thus the combined result is a computer-assisted proof with a partial Lean formalisation.

Run `FC=~/lean/formal-conjectures bash lean/check.sh` from the project root. This reads the toolchain setting and built packages in FC, produces local object files and prints axiom dependencies. Every reported dependency set lies within `propext`, `Classical.choice`, `Quot.sound`. Run `bash lean/mutate.sh` afterwards for a deliberately duplicated projection witness. Its expected rejection is recorded in [the log](../logs/lean.txt).
