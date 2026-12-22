# Conjecture 7.1 is false

> **Checking status (20 December 2026):** solved and self-checked by one AI agent (OpenAI GPT, via Codex), attacked by an independent AI referee from a different vendor (Anthropic Claude) that wrote its own code, and audited for prior work on the web. Not checked by any human.
>
> **Second-machine check (20 December 2026):** **CONFIRMED.** An independent agent built the 10-vertex graph from this description and checked all 1,024 subsets: connected, α = 3, forcing number 3, empty anti-core, and {2,7} the only maximal independent set below α. The minimality claim and the (n,k) characterisation were not re-checked there. Mathematics only; Lean and prior work were not re-checked there.


**A smallest counterexample has 10 vertices.** It is connected, has an empty anti-core and satisfies $`f(G)=\alpha(G)=3`$, yet has a maximal independent set of size two.

**Prior work and verification (audited 20 December 2026).** We found no earlier refutation, proof or claim of Larson and Van Cleemput's Conjecture 7.1. Their own P₄ example concerns only the converse. The anti-core (vertices in no maximum independent set) and the forcing number (minimised over maximum independent sets) follow their definitions on pp. 470 and 472. The 10-vertex counterexample was independently re-checked by a separate script: α = 3, f = 3, empty anti-core, connected, and a maximal independent set of size 2. Unpublished; no human mathematician has checked it.

## Statement settled

Craig Larson and Nico Van Cleemput, [*Forcing Independence*, p. 475](https://hrcak.srce.hr/file/166555#page=7), *Croatica Chemica Acta* **86** (2013), 469–475, [doi:10.5562/cca2295](https://doi.org/10.5562/cca2295). This is item 5 of the supplied shortlist. The following transcribes the journal statement with the line break removed.

> **Conjecture 7.1.** If $`G`$ is a graph with an empty anti-core and $`f(G) = \alpha(G)`$ then $`G`$ is well-covered.

The journal PDF is the source cited in item 5. No arXiv identifier was provided for this paper and I found no corresponding arXiv version. The graph forcing number is the **minimum** size of a set contained in exactly one maximum independent set.

## Witness and exact bounds

Take cliques on the consecutive groups $`\{0,1\},\{2\},\{3,4\},\{5,6\},\{7\},\{8,9\}`$. Join consecutive groups completely, adding no further edges. Pairing consecutive groups gives a partition into three cliques. Taking one representative each from groups 1, 3, 5 or from groups 2, 4, 6 gives triples that collectively cover every vertex. Every chosen vertex can be replaced while keeping the other two, by switching within a doubleton or moving 2 to 0 or 7 to 9. So only full triples can force. The independent pair $`\{2,7\}`$ meets or neighbors every vertex and is maximal.

More generally, **the pairs of order $`n`$ and independence number $`k`$ admitting a counterexample are exactly**
```math
k\ge3,\qquad n\ge 2k+4.
```
The original implication holds for maximum degree at most three. The example has maximum degree four. These statements concern finite simple undirected graphs. The order and independence number criterion allows disconnected graphs.

The [complete proof](proof.md) proves the lower bound for all orders by counting private neighbors of a minimal independent set with no maximum extension. It also proves sufficiency and explains both certificates.

## Evidence and trust

**Kernel-checked theorem and direct mathematical proof.** Lean 4.33.1 with Mathlib proves the refutation, the ten-vertex witness including connectivity and maximum degree, the degree restriction and the full order criterion. See [the definition map](lean/faithfulness.md) and [audited declarations](lean/Audit.lean). The dependency check found only `propext`, `Classical.choice` and `Quot.sound`. The finite proof tables use `decide +kernel`. Lean does not read the Python results.

**Separate exhaustive check.** [check.py](check.py) reads the graph and checks all subsets directly for independence, maximum size, maximality, vertex coverage and uniqueness of a maximum superset. It also checks connectivity, degrees, the full supplied maximum families and every smaller maximal set. It imports neither constructor. No graph search or enumeration of all graphs is required.

| Certificate | Subsets checked | Edges | Maximum sets | Smaller maximal sets | $`f=\alpha`$ |
|---|---:|---:|---:|---|---:|
| [Path of cliques](certificates/path.json) | 1,024 | 16 | 24 | {2,7} | 3 |
| [Reconstructed scout lead](certificates/scout.json) | 4,096 | 41 | 16 | {0,6} | 3 |

Both are connected with empty anti-core. The supplementary twelve-vertex control and exact enumeration counts are verified by Python and the paper argument. The main Lean proof uses only the ten-vertex graph. The supplied scout folder contained the markdown leads without their linked programs.

## Replay

Run from this directory with Bash, Python 3.10 or newer (standard library), Lean 4.33.1 and the existing built Mathlib packages under FC. All mathematical checks are offline.

```bash
FC=~/lean/formal-conjectures ./verify.sh
```

The following commands isolate individual checks.

```bash
python3 construct.py | cmp - certificates/path.json
python3 construct_scout.py | cmp - certificates/scout.json
python3 check.py certificates/path.json
python3 check.py certificates/scout.json
python3 mutation_test.py
FC=~/lean/formal-conjectures ./lean/check.sh
```

The combined script compares reconstructed certificates byte for byte and runs both originals via [mutation_test.py](mutation_test.py). Ten deliberately corrupted JSON inputs must be rejected with the expected reasons. One adds edge 0–3 and updates the degree and triple data, leaving the forcing claim false. The Lean script rebuilds all local modules with warnings treated as errors, checks the axiom reports and rejects both a corrupted replacement table and a nonindependent pair. Expected rejection lines indicate successful negative tests. [The replay transcript](verification.txt) records the run.

## Scope and priority

I found **no earlier public settlement** in the [prior-work check](PRIOR_WORK.md). This does not establish priority. In particular, I could verify the five OpenAlex reference links but lacked full text for three citing papers. The previously published exchange criterion is credited in the proof. The result settles the forward implication for general graphs by counterexample. I make no claim of uniqueness of the smallest graph, or of the minimum connected order for each larger independence number.

See also [the work log](NOTES.md), [conjecture inventory](CONJECTURES.md) and [outcome assessment](ESCALATION.md).
