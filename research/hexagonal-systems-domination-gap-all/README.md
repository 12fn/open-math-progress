# Branching can tie the chain maximum

> **Checking status (20 December 2026):** solved and self-checked by one AI agent (OpenAI GPT, via Codex), then attacked by an independent AI referee from a different vendor (Anthropic Claude) that wrote its own code, plus a web prior-work audit. Re-checked by a separate AI agent (2026-12-20: own cut-DP re-derivation of all 8,009 certificate tests, independent census n ≤ 15 matching all 220 bins, constructions r ≤ 5, Lean rebuild); not checked by any human.

**Prior work and verification (20 December 2026).** This extends our [chain result](../hexagonal-systems-independent-domination/README.md). [Almalki and Kaemawichanurat (Mathematics 10 (2022) 67), Theorem 7 and §4.5](https://www.mdpi.com/2227-7390/10/1/67) already give branched systems with gap 1 for every n ≥ 8. Their "big-bat hockey stick" B(8) attains equality in our branching inequality, and supplies extremal examples for 8 ≤ n ≤ 14. We found no earlier exact maximum and no earlier upper bound specific to hexagonal systems. Since these graphs are bipartite with maximum degree at most 3, the much weaker bound $`i\le 3\gamma/2`$ already follows from S. Wang and B. Wei, who show $`i/\gamma\le\Delta/2`$ for bipartite graphs of maximum degree $`\Delta`$ (Czechoslovak Math. J. 67 (2017), 533–536, [doi:10.21136/CMJ.2017.0068-16](https://doi.org/10.21136/CMJ.2017.0068-16), [arXiv:1606.05599](https://arxiv.org/abs/1606.05599); abstract read only). An independent [Opus referee](audit-opus/AUDIT.md) rebuilt the finite cut-DP certificate from scratch (all 8,009 potential tests pass), read the branching proof for gaps, and enumerated every catacondensed system up to 12 hexagons with its own generator. The class counts match the census, and the maximum and the branching inequality show no violation. A second AI reader (Claude) checked the page again on 23 December 2026: it derived the 12 and 34 cost vectors and the whole census through 15 hexagons again with its own programs. Its corrections are included.

**Verdict — proved for every positive integer $n$.** Among all catacondensed hexagonal systems $H$ with $n$ hexagons,
```math
 \boxed{\displaystyle\max_H\{i(H)-\gamma(H)\}=\left\lfloor\frac{n-1}{7}\right\rfloor.}
```
Here $\gamma$ is the domination number and $i$ the independent domination number, both on the vertices of the hexagonal system.

There is also a sharp restriction on branching. Write $b$ for the number of hexagons with three neighboring hexagons. Every such system satisfies
```math
 8(i-\gamma)+3b\le 2(n-1).
```
For $n=7r+1$ a maximizer can have **at most $2r$ branching hexagons**, and the bound is attained. More generally at $n=7r+1+d$, $0\le d<7$, both a chain and a system with $2r$ branching hexagons achieve $(\gamma,i)=(8r+d+2,9r+d+2)$.

## Proof in brief

[The proof](proof.md) extends the shared-edge calculation from [the chain result](base/proof.md). Root the tree of hexagons at a leaf and set this leaf aside. At each remaining hexagon, keep the two entering vertices' selection and coverage states. A branch passes two disjoint pairs of vertices to its children. Testing the six edges in the current hexagon first makes the child optimizations independent.

After removing an additive constant, 12 ordinary and 34 independent cost vectors suffice. They group into 8 and 11 states respectively. An integer potential on the 88 pairs pays for seven times each local increase in the gap using one unit per cell and the child potentials. Summing cancels every internal potential. Closing the initial leaf adds two to both optima, giving $7(i-\gamma)\le n-1$. A second potential proves the branching inequality. For attainment, the chain construction and a new alternating construction with two branches per block each add seven hexagons, eight ordinary selections and nine independent selections. [Section 6](proof.md#6-attainment) verifies both embeddings.

## Exhaustive check

The [census](census.txt) covers **6,447,691 lattice symmetry classes** from one through 15 hexagons. At 15 there are 4,799,205 classes, of which 21 first attain gap two. Three are chains and 18 are branched. All have $(\gamma,i)=(18,20)$. The census includes all 21 codes, the joint counts by $n,b,\gamma,i$ and a sample in each bin. [Section 7](proof.md#7-certified-lattice-census) gives the totals and the coverage argument.

## Reproduction

Run the complete offline check from this directory.

~~~bash
FC="$HOME/lean/formal-conjectures" ./verify
~~~

The [clean run](verification.log) passed in about 100 seconds. It used the Python standard library, a C++17 compiler, Lean 4.33.1 and Mathlib. [scope](scope) applies a four-core limit and `MemoryMax=8G` with `systemd-run --user --scope`. The Lean runner reads the existing checkout and builds locally.

* `./verify --tables-only` checks the infinite proof's two finite tables of transitions and both potentials with Python. [check.py](check.py) enumerates the cycle subsets independently of discovery and checks [certificate.json](certificate.json), the printed tables, root conditions and block transitions.
* `./verify --no-lean` also compiles [census.cpp](census.cpp), replays the complete enumeration and checks the output against [census.txt](census.txt). [mutations.py](mutations.py) tests rejection of six corruptions. [crosscheck.py](crosscheck.py) uses the base graph and variable-elimination routines for an independent enumeration through 10, every bin sample and every gap-two representative.
* `./scope lean/run` checks the Lean proofs and prints their axiom dependencies. [Lean notes](lean/README.md) describe the statements. The reports use only `propext`, `Classical.choice` and `Quot.sound`. The finite proofs use kernel reduction.
* Optionally, `./scope python3 -B discovery/make.py` regenerates the JSON certificate and both generated Lean tables. Regeneration reproduced the checked files byte for byte. It is separate from verification.

## Scope and prior work

Lean proves the exact recurrences and inequalities on recursively glued trees, and their graph consequences given a labeled drawing with matching vertices, edges and closed neighborhoods. The plane-to-tree equivalence and the geometric realization of the infinite examples are written proofs. The census is computational and separate from Lean. The theorem answers the unrestricted maximum for each $n$. It does not classify all maximizers or determine the maximum for every prescribed pair $(n,b)$.

The [prior-work check](PRIOR_WORK.md) found no earlier determination of this maximum. Coverage was limited, particularly by rate limits and indexing. No priority claim is made. See [ESCALATION.md](ESCALATION.md) and [CONJECTURES.md](CONJECTURES.md).
