# What the kernel checks

The toolchain is Lean 4.33.1 as pinned by formal-conjectures. Only the Lean standard library is needed. Run `./lean/check.sh` from the project root with `FC` pointing at that checkout. The script compares toolchain pins, regenerates certificate source on standard output, checks byte equality, then checks the actual Lean files with one worker. There is no dependency on a precompiled certificate. The theorem statements are specific to **two surviving letters**, as in [Wei–Ge §1](https://www.academia.edu/101470011/Spectrum_of_sizes_for_perfect_2_deletion_correcting_codes_of_length_4) and [Chee–Ge–Ling p. 34](https://arxiv.org/pdf/1008.1343#page=2).

| Paper object | Lean representation |
|---|---|
| Alphabet $X$ of size $q$ | Naturals strictly less than $q$ |
| $X^n$ | Lists satisfying length and range clauses |
| Set $C$ of $m$ words | A list with length $m$ and `Nodup` |
| $p\in D_{n-2}(w)$ | `[p.1,p.2].Sublist w`, order retained |
| Cover | Every pair in range is a sublist of some word in $C$ |
| Disjointness | `List.Pairwise` excludes every common pair between different entries. One comparison per unordered pair suffices by symmetry. |
| Perfection | All five clauses of `Perfect n q m C` in Verify.lean |

The recursion `pairs` generates the pairs formed with the head and every later position, followed by all pairs in the tail. The theorem `mem_pairs` proves the sublist equivalence by induction. Within each word `ball` erases duplicate embeddings. The checker concatenates those balls and partitions by bits. Only the permutation property of this reordering is used. The comparison target `square q` has exactly the desired members by `square_mem` and has no duplicates by `square_unique`. The theorem `sound` transfers membership and absence of duplicates to the unsorted list, obtains disjointness by the pairwise concatenation lemma, and uses nonempty balls to preclude duplicate words. Thus no injectivity assumption about an arithmetic encoding or correctness assumption about sorting is needed.

**Codes.lean** gives 33 instances of `Perfect`, including `ok_code_4_19_62` and `ok_code_4_34_196`. Replacing the first word by four zeroes is checked to fail in both cases. The Python generator only writes literals and theorem invocations. No word search or result from Python is trusted by Lean.

**Parts.lean** and **Frames.lean** check ordered-pair multiplicities for partial collections as permutations of explicitly filtered squares, plus lengths and alphabet bounds. The even collection uses its own increasing pairs to define an undirected edge list. The check requires both directions, and the separate count theorem verifies 40 edges and the degree sequence. The other finite targets include the graph with seven missing edges, both cross-group squares, and the loopless square on 11 vertices.

All large evaluations use `decide +kernel`. The printed dependencies are subsets of `propext`, `Classical.choice`, `Quot.sound`. The general inequalities, the graph constructions using the finite outputs, the asymptotic theorem, and the small negative exhaustions are outside this formalization. No published existence or nonexistence result is postulated in the Lean development.

**Completion.lean** gives the remaining logical step at length four. `Achievable` existentially quantifies the code list. `lowerFour` rounds up twice by adding the appropriate denominator minus one before division. `upperFour` uses the two floor divisions. `classified` includes the three exceptional spectra explicitly. The theorem `classification_of_previous` takes the inherited part of Wei–Ge Theorem 1.4 as an explicit **hypothesis** and discharges exactly the two gaps using the checked codes. This does not independently verify the earlier papers.
