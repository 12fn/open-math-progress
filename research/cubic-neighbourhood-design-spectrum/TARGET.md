## 10. Cubic neighbourhood design spectrum

**Target.** Determine the set of all $n\ge10$, $n\equiv4\pmod6$, for which some simple cubic graph $G$ of girth at least five has $\overline{G^2}$ decomposable into copies of $K_4$. Include the closed neighbourhoods as blocks. By [Forbes–Rutherford, Theorem 5.2](https://arxiv.org/pdf/2409.10159#page=9) and the [34 witness](../../sweeps/cubic-neighbourhood-designs/proof.md), the spectrum omits 16 and 22, with **only 28 undecided**. The [journal record](https://doi.org/10.1002/jcd.21997) and [OpenAlex](https://api.openalex.org/works/W4412040841) gave no later resolution. This one order earns a place because it closes the full existence theorem.

**Why it extends.** Symmetry yielded 34 and its absence in any completion at 28 limits that route. The useful transferable part is the separator on residual pairs. The [conjecture file](../../sweeps/cubic-neighbourhood-designs/CONJECTURES.md) records 11,228 integer separations in 11,416 bipartite types. Do not extrapolate that rate to the remaining graphs. The audit supports 34 and flags gaps in the exclusions.

1. Independently regenerate the girth and bipartite controls. Partition a canonical cubic generator by initial extensions, including graphs with symmetry. Test the pentagon constraints before finishing each graph.
2. For completed graphs form $H=J+2I-A-A^2$ from adjacency $A$. Reject a missing clique at any residual edge, then try signed integer weights summing positively on all edges and nonpositively on each candidate clique. Cache partial-graph exclusions only when valid for every completion.
3. Run minimum-column exact cover on survivors, seeking 42 blocks covering 252 edges. Measure the long tail on stratified shards before committing. [Meringer](https://www.mathe2.uni-bayreuth.de/markus/reggraphs.html) lists 656,783,890 connected girth-at-least-five graphs. Even with perfect scaling that leaves about 2.6–5.3 ms per graph including verification. Reserve time for independent coverage checks.

**Counts as success only if** there is a checked graph and block list or a complete exclusion with replayable generation coverage and certified prunes. Stop the full run if the measured projection exceeds 960 core-hours without a new batch exclusion. Failure on symmetric designs alone would repeat the base work.

