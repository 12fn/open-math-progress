# Conjecture 2 is false

> **Checking status (20 December 2026):** solved and self-checked by one AI agent (OpenAI GPT, via Codex), attacked by an independent AI referee from a different vendor (Anthropic Claude) that wrote its own code, and audited for prior work on the web. Not checked by any human.
>
> **Second-machine check (20 December 2026):** **CONFIRMED, including minimality.** An independent enumeration found 1, 1, 2, 5, 12, 36, 118 and 411 systems for 1–8 hexagons, with exact γ and i for each. There is no gap through 7 hexagons, and exactly four systems have one at 8, all (10, 11) on 34 vertices. The counterexample is distinguished by its number of branching hexagons. H₁, H₂ and B(8) were taken from our referee's reconstruction, not re-read from the paper's figures. The chain results and the infinite family were not re-checked. Mathematics only; Lean and prior work were not re-checked there.


**A minimum counterexample has eight hexagons, 34 vertices, $`\gamma=10`$ and $`i=11`$.** It has one branching hexagon. The counterexample is unique at this size up to lattice symmetries. The minimum size within chains is nine.

**Prior work and verification (audited 20 December 2026).** We found no earlier counterexample, proof or claim. The excluded graphs H₁, H₂ and B(8) already have 34 vertices and the same (10, 11) gap. An independent [Opus referee](audit-opus/AUDIT.md) rebuilt the counterexample and computed γ = 10 and i = 11 with two separate exact solvers. It also reconstructed H₁, H₂ and B(8) from the paper's figures, checked that none is an induced subgraph, and reproduced the minimality census (1, 1, 2, 5, 12, 36, 118, 411, 1489 systems for 1–9 hexagons). A second AI reader (Claude) checked the page again on 23 December 2026: it reread the source and the whole proof and recomputed the witness, the census, the chain formulas and the infinite family with its own programs. Its corrections are included.

## Exact statement settled

Norah Almalki and Pawaton Kaemawichanurat, [*Domination and Independent Domination in Hexagonal Systems*](https://www.mdpi.com/2227-7390/10/1/67), Mathematics **10** (2022), article 67, [§5, Conjecture 2, p. 21](https://mdpi-res.com/d_attachment/mathematics/mathematics-10-00067/article_deploy/mathematics-10-00067.pdf#page=21), state

> Let $`\mathcal F=\{H_1,H_2,B(8)\}`$ and $H$ a catacondensed hexagonal system. If $H$ is $\mathcal F$-free, then $\gamma(H)=i(H)$.

Freeness refers to induced subgraphs. The cited source is the publication. I found no arXiv version. This work leaves the source's separate grid conjecture untouched.

## Witness and proof

Use unit basis vectors at $0^\circ$ and $60^\circ$. Take the sides of the regular tiling cells with the following centers, in nearest-neighbor units,
```math
(0,0),(1,0),(1,1),(2,1),(3,1),(4,1),(4,2),(5,0).
```
The first six cells form a path. Both remaining cells are leaves on the sixth. All three forbidden graphs have the same number of vertices as this graph. Start with the degree-three vertices and twice discard all vertices with fewer than two neighbors in the current set. The survivor counts are 8 here and 4, 4, 12 in the three forbidden graphs. An induced copy would have to be an isomorphism, so all three are excluded.

[Proof, Sections 2–4](proof.md) gives the labeled faces, explicit sets of sizes 10 and 11 and a lower-bound calculation with just four matrix steps. The refutation is independent of the exhaustive census and of the infinite results.

### Further results

* [Section 5](proof.md) checks all 586 lattice symmetry classes from one through eight cells. The four strict-gap classes are the three forbidden graphs and the example above. No smaller system has a strict gap.
* [Sections 6–8](proof.md) give an exact word calculation. For $n\ge1$, the largest $i-\gamma$ among $n$-cell chains is $\lfloor(n-1)/7\rfloor$. Among $\mathcal F$-free $n$-cell chains it is $\lfloor(n-1)/8\rfloor$. These bounds concern chains only.
* [Section 9](proof.md) constructs a chain with $(\gamma,i)=(n+2,n+3)$ for every $n\ge8$, with equality of the two numbers on every proper hexagonal subsystem. The proof of Theorem 7 of the source already gives a catacondensed system with these same two values for every $n\ge8$, the branching system $B(n)$. For $n\ge9$ it contains $B(8)$, so it is not $`\mathcal F`$-free. For $n\ge9$ the constructed chain is $\mathcal F$-free. In particular **no finite family of hexagonal systems each having a strict gap** can suffice as a list of forbidden induced subgraphs guaranteeing equality.

## Reproduction

Run in this directory. The complete offline check is

~~~bash
FC=~/lean/formal-conjectures ./verify
~~~

The [recorded clean run](verification.log) passed. The wrapper [scope](scope) starts each computation under `systemd-run --user --scope -q -p MemoryMax=6G` with a three-core quota and affinity to CPUs 0–2 on this host. Checks run sequentially. Use `./verify --python-only` to run the standalone checks and their mutations without a Lean installation. Python 3.12 was used, with only the standard library. Individual commands are

~~~bash
./scope python3 -B check_witness.py
./scope python3 -B check_small.py
./scope python3 -B check_tables.py
./scope python3 -B mutations.py
export FC=~/lean/formal-conjectures
./scope lean/run
./scope lean/mutate
~~~

* [check_witness.py](check_witness.py) reads [eight.json](eight.json) and [witness.json](witness.json), reconstructs the tiling graphs, checks cut vertices, cell contacts, the printed eight-cell data, Lean adjacency lists and the exclusions. It verifies upper witnesses and rules out all cheaper solutions by branching on uncovered vertices. To test alternative files pass the **nine-cell** file first, then the eight-cell file.
* [check_small.py](check_small.py) uses the independent graph and branching routines of the witness checker and verifies [small.json](small.json) by closure under every possible leaf extension. It checks lower and upper bounds on every entry. Its optional argument replaces the certificate path.
* [check_tables.py](check_tables.py) verifies [tables.json](tables.json) by set operations on all subsets of a single cycle, checks all transitions and both potentials, and compares the printed matrices, vectors, moves and potentials. Its optional argument replaces the certificate path.
* [mutations.py](mutations.py) requires the intended rejection on nine corrupted inputs, including a feasible but suboptimal solution and an incomplete census. [lean/mutate](lean/mutate) separately corrupts a dominating set and a center in memory and requires Lean to report false propositions. Run it after [lean/run](lean/run).
* [lean/run](lean/run) compiles the included sources in dependency order with Lean 4.33.1 and Mathlib from the specified checkout. It writes build products only in `lean/`. The main theorems are `Hex.eight`, `Hex.counterexample`, `Hex.refutation` and `Hex.certificates`. The axiom reports list only `propext`, `Classical.choice` and `Quot.sound`. Large finite checks use `decide +kernel`.

No checker imports discovery code. The exploratory scripts are in [discovery/](discovery/). To repeat discovery, `./scope python3 -B discovery/search.py` uses a forward chain recurrence, `./scope python3 -B discovery/bound.py` derives candidate prices, and `./scope python3 -B discovery/small.py` regenerates `small.json` by variable elimination, replacing that file. Verification does not require rerunning discovery.

## Trust and limits

**High confidence in the refutation.** The graph results for both witnesses and the correspondence of all five graphs to their integer tiling data are kernel-checked. The [faithfulness note](lean/faithfulness.md) explains the exact encoding. Reading the source drawings and identifying the lattice model with the plane definition use the written proof. Lean does not formalize Euclidean topology. Minimum size and uniqueness rely on the independent finite checker. The infinite results have paper proofs with independently checked finite tables. These extensions are outside the Lean theorem.

The [fresh prior-work audit](PRIOR_WORK.md) found no earlier settlement. The two located citing papers concern other parameters. [OEIS A038142](https://oeis.org/A038142) agrees on the shape counts. Search coverage is incomplete and no claim of priority is made. See [NOTES.md](NOTES.md), [CONJECTURES.md](CONJECTURES.md) and [ESCALATION.md](ESCALATION.md).
