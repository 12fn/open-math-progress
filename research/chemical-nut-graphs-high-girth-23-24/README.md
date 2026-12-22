# Chemical nut graphs of girth at least eight on 23 and 24 vertices

> **Checking status (21 December 2026):** computed and self-checked by one AI agent (OpenAI GPT, via Codex), then attacked by an independent AI referee from a different vendor (Anthropic Claude) that regenerated the whole census with its own pipeline, plus a web prior-work audit. **Re-checked on our other machine** (21 December 2026) by an AI agent with a different generator: all 93 bins for 21–24 vertices match, and all 63 graphs were re-verified from the definition. Not checked by any human.

**Prior work and verification (21 December 2026).** This extends the census of chemical nut graphs by girth of Coolsaet, Fowler and Goedgebeur (their Table 2, and House of Graphs). Both stop at 22 vertices, and we found no later extension. An independent [Opus referee](audit-opus/AUDIT.md) built nauty 2.8.9 and regenerated every connected graph with degrees 2–3 and girth ≥ 8 on 21–24 vertices, using its own girth prune (valid, since girth ≥ 8 passes to induced subgraphs). It classified all candidates with its own exact integer determinants. Every bin matches, and the nut sets agree up to isomorphism; the 21- and 22-vertex controls match the published counts (5/1 and 0/0). All 63 positives were re-verified with exact nullspaces. The paper counts exact girth while House of Graphs counts cumulatively; the table below gives both. Unpublished.

**Verdict — settled by exhaustive computation.** At order 23 the counts for girth ≥ 8 and ≥ 9 are **59 and 13**. At order 24 they are **4 and 2**. Every nut counted here with girth at least nine has girth exactly nine.

| Order | Girth = 8 | Girth = 9 | Girth ≥ 10 | Girth ≥ 8 | Girth ≥ 9 |
|---:|---:|---:|---:|---:|---:|
| 23 | 46 | 13 | 0 | **59** | **13** |
| 24 | 2 | 2 | 0 | **4** | **2** |

The representatives are ready to use in [nuts23.g6](nuts23.g6) and [nuts24.g6](nuts24.g6), one graph6 string per line. [positives.txt](positives.txt) includes the kernel vectors and principal determinants.

## Exact question

Shortlist item 6 (unpublished note) asks, “Complete the last two columns at 23, then 24 if practical.” Its reference is the [House of Graphs chemical nut table](https://houseofgraphs.org/meta-directory/nut#chemical_nut), headed “Girth ≥ 8” and “Girth ≥ 9” in those columns.

This extends a published table. Kris Coolsaet, Patrick W. Fowler and Jan Goedgebeur, [Generation and properties of nut graphs, arXiv:1709.04254v1, p. 12](https://arxiv.org/pdf/1709.04254#page=12), label it “Table 2: The numbers of chemical nut graphs.” The final two headers are “g = 8” and “g ≥ 9”. Their abstract reports “all chemical nut graphs up to 22 vertices”. The [MATCH paper](https://caagt.ugent.be/jgoedgeb/paper-nutgraphs.pdf#page=12) has the same endpoint. In **their** column convention the extensions are **(46, 13)** and **(2, 2)**. The request to go further comes from the shortlist.

We count unlabelled simple undirected connected graphs of the specified order with maximum degree at most three, shortest cycle length at least the stated threshold and a one-dimensional kernel of the real adjacency matrix with a generator nonzero at every vertex. Each graph is counted once up to arbitrary graph isomorphism. There is no planarity, regularity or biconnectivity requirement. Vectors are witnesses, without multiplicity in the count.

## Evidence and trust

* [Proof and algorithms](proof.md). Two independent C++17 implementations agree class by class. [The search](search.cpp) grows outwards from a shortest cycle, computes canonical forms by individualization and refinement, and uses modular elimination with a proved bound. [The verifier](check.cpp) builds graphs by adding paths or attaching cycles, tests isomorphism by explicit bijections, and uses exact integer determinants. No external graph library or scout code is required.
* [The checked table](cert/counts.tsv) gives every nonempty candidate bin by order, exact girth and number of cubic vertices. Candidates are connected simple graphs of degrees two and three, allowing either degree to be absent. A leaf would force a zero coordinate. At order 23 there are 125,811 candidates of girth at least eight, including 7,381 of girth at least nine. At order 24 the corresponding counts are 477,021 and 23,456. Including controls at 21 and 22, the independent reconstruction accounts for **647,429** classes, each matched exactly once. The control nut pairs agree with the published cumulative (6, 1) and (0, 0).
* [All positive records](positives.txt) have a short [Python check](witnesses.py) and additional [Lean proofs](lean/Results.lean) of the lower bounds. [Faithfulness and limits](lean/faithfulness.md) maps the definitions to the paper. Lean checks simplicity, degrees, connectivity, exact girth, kernel dimension and support over the reals, and separation up to isomorphism. It includes the six control positives.
* **Trust level — computer-assisted proof with independent exhaustive replay.** The upper bounds and absence statements rely on the mathematical coverage arguments and execution of ordinary compiled code. A kernel-checked formalization of exhaustive generation, isomorphism rejection and all negative tests was beyond this run. The positive Lean proofs have only `propext`, `Classical.choice` and `Quot.sound` as reported dependencies. The two C++ implementations were written in the same session and run on the same platform. They have distinct algorithms and no shared source.
* Prior-work report (unpublished note). No competing coverage of either requested row surfaced. This is limited by search access and indexing. Credit the original authors and House of Graphs for the baseline and the supplied scout for the predicted order-23 pair and path-growth lead. Later papers on degree signatures and edge frustration stop at 22 for the chemical census.

## Reproduction

Run from this directory on Linux. The wrapper `./scope` runs the requested `systemd-run --user --scope -q -p MemoryMax=6G`, pinning to CPUs 0–3. Use Bash, GNU coreutils, gzip, awk, cmp, g++ with C++17 and Python 3.10 or newer. No downloads are needed on the supplied machine.

```sh
./scope ./verify
./scope python3 mutations.py
./scope ./replay
./scope python3 witnesses.py
./scope ./sanitize
```

1. `verify` builds the standalone checker, streams every supplied shard into it, compares the table, and checks the positive extract and both .g6 files. The success line is `VERIFIED 647429 classes`. It works without building the search.
2. `mutations.py` uses that checker. It requires rejection for a sign-flipped vector coordinate, a sign-flipped determinant, a duplicate class and a complete stream missing one positive record. The first three are short adversarial inputs with the precise failure reason checked. The last exercises the final coverage check.
3. `replay` builds and executes the search into temporary relative paths and compares the uncompressed records and table byte for byte. The original certificates are left intact.
4. `witnesses.py` checks just the positive ensemble using edge-deletion distances, rational elimination and an isomorphism invariant. It also runs two negative tests. It needs only the standard library and `positives.txt`.
5. `sanitize` is an extra replay through both programs with GCC undefined-behaviour checks and standard-library assertions enabled.

For Lean 4.33.1, with the specified cached Mathlib installation, use

```sh
export FC=~/lean/formal-conjectures
./scope lean/verify
./scope python3 lean/mutate.py
```

The Lean verification script compares the positive extract and the regenerated Lean source, compiles the general lemmas locally and checks the concrete theorems with `decide +kernel` for finite computations. The mutation script changes one generator entry to zero and requires rejection. The helper reads the toolchain and package paths from FC without building in FC.

## Certificate format

`cert/NN-II.gz` holds up to 80,000 ASCII lines per shard. Concatenate the decompressed streams in filename order. Each line begins with a graph6 string, exact girth and number of degree-three vertices. A negative record ends there. A positive record adds the signed determinant after deleting the last row and column, then the $n$ integer kernel entries in graph6 order. The gcd is one and the last entry is positive. These decimal fields are whitespace-separated. The full census is supplied; that it is complete rests on the coverage proof and on independent programs regenerating the same list. The verifier checks both the presence and the absence of witness fields.

For graph6 here the first character minus 63 is $n$. Subtract 63 from each remaining character and take six bits most significant first. The edge $(i,j)$ for $`0\le i<j<n`$ has zero-based bit position $j(j-1)/2+i$, with final zero padding. To extract the requested representatives alone, one graph6 string per line, use

```sh
awk 'substr($1,1,1) == "V" || substr($1,1,1) == "W" {print $1}' positives.txt
```

The order characters are V and W for 23 and 24. The second field can additionally select exact girth.
