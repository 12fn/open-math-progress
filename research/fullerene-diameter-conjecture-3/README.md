# Diameter additivity of icosahedral fullerenes: Conjecture 3 fails as printed (small slopes)

> **Checking status (21 December 2026):** found and self-checked by one AI agent (OpenAI GPT, via Codex), then attacked by an independent, deliberately hostile AI referee from a different vendor (Anthropic Claude) that built the fullerenes with its own code, plus a web prior-work audit. **Re-checked on our other machine** (21 December 2026) by a separate AI run, which built the fullerenes with its own construction and found all 46 diameters agree. Not checked by any human.

**What this shows, and its scope (21 December 2026). Read this first.** Conjecture 3 of [Silva, Nicodemos, Ponciano and Dantas (MATCH 96 (2026) 669–691, p. 690)](https://match.pmf.kg.ac.rs/electronic_versions/Match96/n2/match96n2_669-691.pdf#page=22) reads: "If G_{i,j} is a fullerene graph with icosahedral symmetry such that i = i1 + i2 and j = k1 i1 + k2 i2, with k1, k2 ∈ N*, then diam(G_{i,j}) = diam(G_{i1,k1 i1}) + diam(G_{i2,k2 i2}) + 1." **As printed it is false.** For example diam(G_{2,4}) = 28, but the conjecture requires diam(G_{1,2}) + diam(G_{1,2}) + 1 = 29. Further failures include (2,6): 39, against a prediction of 40 from the split (1,2) + (1,4); (2,7); (4,7) for both splits; and (5,11) for all four splits. There is also an infinite family.

**What survives.** Every explicit counterexample here uses a slope k of 1 or 2. (The infinite family does not say which of its splits fails.) The paper itself proposes the full range: the sentences before the conjecture speak of "all graphs" $`G_{i,j}`$ and say that "every pair (i, j) can be decomposed", and pairs with j < 3i have no split with both slopes at least 3. A restricted version may still be true: the paper's Theorem 4 assumes k > 2, and our values fit diam = 6j + 2i − 1 whenever j ≥ 3i, which would make the identity hold automatically when both slopes are at least 3. We have not proved that.

**Prior work.** The source's own Table 2 (p. 690) already contradicts the conjecture: it lists 39 at (2,6), while the split (1,1) + (1,5) requires 9 + 31 + 1 = 41, and all three of these values are correct. Values collected by [Dantas, Linder, Nicodemos and Silva (2020)](https://mc.sbm.org.br/wp-content/uploads/sites/9/sites/9/2021/12/46-P27.pdf) (Theorem 5, from Andova and Škrekovski 2013; Theorem 7, from Nicodemos's 2017 thesis; and their Theorem 11) also imply it cannot hold for all splits, because different splits of (2,6) would force 41, 40 and 39. We found no public statement making either comparison. What this note adds is certified values, further counterexamples including totals where no split works, and the infinite family.

**Verification.** An independent [Opus referee](audit-opus/AUDIT.md) built G_{1,2} and G_{2,4} with its own Goldberg–Coxeter construction. Both are cubic and planar with 12 pentagons, 140 and 560 vertices, and chiral icosahedral symmetry (|Aut| = 60). It reproduced the diameters 14 and 28 and matched all 46 tabulated values, with controls C20 = 5, C60 = 9 and D(k,k) = 10k − 1. The Lean refutation passes with standard axioms; it proves facts about the folder's graph definition, and the independent construction links them to the real fullerenes. A second AI reader (Claude) checked the page again on 23 December 2026: it recomputed all 46 diameters with its own program, extended the table to 6 ≤ i ≤ 9, and reread the source and the proof (its Lean rerun stopped before the refutation was reached). Its corrections are included.

For the spherical fullerene graphs of Silva, Nicodemos, Ponciano and Dantas,

```math
\boxed{\mathrm{diam}(G_{2,4})=28\ne 14+14+1=29.}
```

Both summands are $G_{1,2}$, of diameter 14. Even knowing just that $D(2,4)$ is even would suffice, since $2D(1,2)+1$ is odd. Here and below $D(i,j)=\mathrm{diam}(G_{i,j})$.

## Exact statement settled

The source is the publisher's paper, *Settling the Andova and Škrekovski Conjecture for Spherical Fullerene Graphs $`G_{i,ki}`$*, MATCH Commun. Math. Comput. Chem. 96 (2026), 669–691. I found no corresponding arXiv posting. The following is transcribed from [p. 690, Conjecture 3](https://match.pmf.kg.ac.rs/electronic_versions/Match96/n2/match96n2_669-691.pdf#page=22), with mathematical typesetting normalized.

> **Conjecture 3.** If $G_{i,j}$ is a fullerene graph with icosahedral symmetry such that $i=i_1+i_2$ and $j=k_1i_1+k_2i_2$, with $`k_1,k_2\in\mathbb N^*`$, then
>
> ```math
> \mathrm{diam}(G_{i,j})=\mathrm{diam}(G_{i_1,k_1i_1})+\mathrm{diam}(G_{i_2,k_2i_2})+1.
> ```

The graphs are the carbon-vertex graphs of pp. 673–675. The included angle at the two-step bend is $120^\circ$, giving $60^\circ$ between forward lattice vectors, consistent with Figure 3 and Corollary 1. All counterexamples have positive first indices. The restriction $k>2$ in Theorem 4 does not appear in Conjecture 3.

## Stronger conclusions

| Total and decomposition | Actual | Proposed |
|---|---:|---:|
| $(2,6)=(1,2)+(1,4)$ | 39 | $14+25+1=40$ |
| $(2,7)=(1,2)+(1,5)$ | 45 | $14+31+1=46$ |
| $(5,11)=(4,8)+(1,3)$ | 77 | $58+19+1=78$ |

* **No choice of split works at $(5,11)$.** All four unordered decompositions predict 78, 83, 79 or 81. The displayed split uses consecutive slopes and a nonintegral total ratio.
* **Infinitely many failures.** For every $`n\ge3`$ at least one of four specified splits at $(n,4n-2)$ and $`(n,4n+2)`$ fails. Each has distinct slopes at least 2. Applying the four equalities would force the same difference of diameters to be 25 and 26. See [proof.md](proof.md) for the full argument.
* **A discrepancy in the source matters here.** Table 2 gives 13 at $(1,2)$, while the verified value is 14. At $(3,6)$ the diameter is 43, contrary to Figure 4 and the $14i$ rule quoted in MATCH. The largest distance from a vertex incident with a pentagon is only 42. The proof gives an explicit pair at distance 43.

## Trust and scope

**High confidence, computer-assisted proof with a kernel-checked refutation.** [proof.md](proof.md) derives the correspondence with the paper, proves why the finite checks work, and gives the infinite argument. [check.py](check.py) uses only the Python standard library. It builds the mesh from global node triples in closed rhombi. It verifies distance labels and complete source coverage by checked permutations. [search.py](search.py) instead follows centroid steps across seams and uses breadth-first search. The checker imports none of it.

[Lean 4.33.1](lean/faithfulness.md) independently checks the coordinate graph computations from definitions using `decide +kernel`. The small refutation, the $(2,6)$ and $(2,7)$ tests and the $(3,6)$ correction are formalized. The four constants and the cancellation argument are also formalized. The short refutation depends on `propext` and `Quot.sound`. The large split check and infinite result additionally use `Classical.choice`. The toolchain matches the specified formal-conjectures checkout. The development only needs Lean's standard library.

The identification with the source drawing is proved on paper. The full 46-case table, pentagon restrictions and exhaustive split tests for $(4,7)$ and $(5,11)$ use the standalone Python verification. No general diameter formula or verdict for the restriction to slopes strictly greater than 2 is claimed. The original Andova–Škrekovski bound is a different question.

## Reproduction

Run from this directory. No network, external graph library or regeneration is needed.

```sh
python3 check.py
python3 mutate.py
python3 audit.py
FC=~/lean/formal-conjectures ./lean/run.sh core
FC=~/lean/formal-conjectures ./lean/run.sh all
```

* The first command checks all compressed witnesses in [cert](cert/) and the case deductions. Expected output is in [checked.txt](checked.txt). For just the short example run `python3 check.py 1 2` and `python3 check.py 2 4`. Each verifies a diameter separately.
* The audit command rechecks every certificate and compares both Markdown data tables with the results.
* The Python mutation test verifies controls and rejects changes to the diameter, orbit coverage, a distance, the source and the indices on five graphs. No certificate is altered on disk.
* The short Lean command builds [Core.lean](lean/Core.lean) and its dependencies. The full command checks the additional examples in [Result.lean](lean/Result.lean) and [Infinite.lean](lean/Infinite.lean). Both rebuild their dependencies sequentially, print axiom dependencies and run [the Lean mutations](lean/mutation.py). Those use valid and corrupted label, lower-bound and graph inputs. Allow several minutes for the full run. See the [clean build log](lean/verified.txt). The large graph comparison is split into four checked intervals to limit kernel memory.
* Optional regeneration uses `python3 search.py` for the JSON witnesses and `python3 lean/make.py` for the packed Lean witnesses. These overwrite their generated files. Run the checks above after regeneration. The independent verifier is the authority for the Python results.

## Prior work and further questions

[Prior-work log](PRIOR_WORK.md) records the version, citation, literature, OEIS, MathOverflow and AI-project searches. I found no explicit earlier resolution. The even value at $(2,4)$ and the value 39 at $(2,6)$ already appear in the source itself, so the basic contradiction is implicit in its data. No claim of priority is made. See [CONJECTURES.md](CONJECTURES.md), [ESCALATION.md](ESCALATION.md) and [NOTES.md](NOTES.md) for the remaining patterns, the extension question and the work log.
