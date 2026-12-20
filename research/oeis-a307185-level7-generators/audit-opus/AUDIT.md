# Adversarial audit: A307185(7) = 415,513,391 level-7 generators

Auditor: Opus (independent re-implementation). Date: 2026-12-20.

## Verdict: **SOUND**

A from-scratch graph-level orderly enumeration (no Burnside, no series) reproduces a(1..7) and the full sink-count refinement exactly: **a(7) = 415,513,391**.

## 1. Definition check

RESULT.md and proof.md use the following definition, following Gambette–Berry–Paul Definition 2.1 ("a biconnected strict level-k network"):

* A directed acyclic multigraph with a single root of type (in, out) = (0,2).
* Exactly k hybrids of type (2,0) or (2,1).
* Every other vertex is a tree vertex of type (1,2).
* Parallel arcs are allowed. They are needed even at level 1, where the generator is a root with a double arc to a hybrid sink.
* The underlying undirected multigraph has no cut vertex.
* Isomorphism is directed multigraph isomorphism. There are no leaf labels and no plane order.

"Strict level-k" means exactly k reticulations. Because the whole graph is one biconnected component, the level equals the hybrid count. This is the standard reading.

Arc counting forces t = k - 2 + s tree vertices, where s ∈ [1,k] is the number of hybrid sinks. I check that relation independently below.

The interpretation reproduces **every** published term, 1, 4, 65, 1993, 91454, 5539121 (a(1..6), with a(6) from Orden's deposit and the OEIS b-file). My from-scratch brute force also reproduces it (below). So there is no definitional drift.

## 2. Independent enumerator (`gen_audit.cpp`)

I wrote this from scratch. It shares no code, ideas or runtime with `inventory.py` or `check.py`, which both use cycle-index/Burnside algebra over hybrid-label permutations. Mine generates actual graphs and tests isomorphism directly.

* **Generation.** Vertices are placed in a topological order in which each vertex's key (max parent index, min parent index, type) is non-decreasing. Every DAG has such orders: the greedy "smallest available key" order produces one, and conversely every order with non-decreasing keys is a greedy order. A key sequence determines the labelled graph, so every graph is generated at least once. The out-capacities are root 2, tree vertex 2 and hybrid ≤1. At the end every root and tree out-stub must be used. Hybrids with unused capacity are the sinks. Parallel arcs are allowed, including tree→hybrid double arcs. Pruning uses only the necessary stub inequality D + T_left ≤ 2·H_left.
* **Biconnectivity.** A direct test: for each vertex, delete it and check that the underlying undirected graph stays connected (bitmask BFS).
* **Isomorphism.** A sequence is accepted iff it is the lexicographically least key sequence among all greedy orders of its graph. That set of orders is isomorphism-invariant. The check is an exact branch-and-bound over tie choices. Each class is therefore counted exactly once, with no hashing and no storage.
* Runs were split by s and into 3 interleaved subtrees at depth 6, one core each, under `systemd-run --user --scope -p MemoryMax`.

### Results (per number of hybrid sinks s)

| k | s=1 | s=2 | s=3 | s=4 | s=5 | s=6 | s=7 | total | theirs |
|---|---:|---:|---:|---:|---:|---:|---:|---:|:--:|
| 1 | 1 | | | | | | | 1 | = |
| 2 | 2 | 2 | | | | | | 4 | = |
| 3 | 17 | 32 | 16 | | | | | 65 | = |
| 4 | 203 | 740 | 785 | 265 | | | | 1,993 | = |
| 5 | 3,520 | 19,569 | 35,592 | 26,068 | 6,705 | | | 91,454 | = |
| 6 | 78,409 | 603,768 | 1,611,332 | 1,940,115 | 1,079,460 | 226,037 | | 5,539,121 | = |
| 7 | 2,150,116 | 21,401,437 | 76,990,501 | 133,023,773 | 119,184,366 | 53,339,080 | 9,424,118 | **415,513,391** | = |

Every cell through k=6 matches `certificates/counts.json` exactly, sink refinement included. Raw k=7 logs: `k7_part{0,1,2}.log`, `k7_t12_part{0,1}.log`. The k=7 per-part class counts, summed per s, give the row above.

## 3. Their method

* `inventory.py` cuts hybrid in-arcs to get forests of unordered binary trees. It applies Pólya cycle indices with fixed hybrid-label permutations, inclusion–exclusion on terminal hybrids and the two lift types of an i-cycle onto in-ports. Bridges are removed by inverse substitution N(P, −G). I replayed it in 0.8 s and it regenerated `counts.json` byte for byte.
* `check.py` recomputes each fixed count with layered dependency graphs and an explicit bridge test. I replayed it in 27 s and got `ACCEPT`.
* Both share the problem interpretation and the Burnside framing, as the authors admit. My enumerator removes that common-mode risk: it uses no orbit counting, no series and no permutation lifts.
* The Lean part checks only the integer recurrence and coefficient extraction, not the graph-to-series translation. The authors state this honestly in `lean/faithfulness.md`. With an independent graph-level enumeration agreeing in every cell, the paper-only steps (proof.md §§4–7: the cut-edge criterion, terminal cycles vs true sinks, and the dyadic automorphism restriction) are corroborated empirically through k=7.

## 4. Issues

| # | Location | Severity | Issue |
|---|---|---|---|
| 1 | RESULT.md "Evidence"; inventory.py / check.py | Low (now mitigated) | Their two "independent" programs share the interpretation and the Burnside/cycle-index framing, so a modelling error would have hit both. My graph-level orderly enumeration settles this. |
| 2 | lean/Count.lean, faithfulness.md | Info | The Lean theorem is arithmetic only. The graph decomposition (proof.md §§4–7) is a written proof that was not machine-checked. It is disclosed, and the empirical agreement above covers it for k ≤ 7. |
| 3 | proof.md §8 "Dyadic restriction" | Info | The argument (automorphisms fix the root, the out-degree is ≤2, so the order is a power of 2) is correct. It is used only to shrink the Lean domain, and the Python code doesn't depend on it. |
| 4 | RESULT.md "Prior work" | Info, outside the math | Priority claims rest on searches with acknowledged rate limits. Not audited here. |

I found no duplicate classes, missed classes, degree-constraint errors or isomorphism-handling errors.

## Replay

```sh
g++ -O3 -march=native -o gen_audit gen_audit.cpp
for k in 1 2 3 4 5; do for t in $(seq $((k-1)) $((2*k-2))); do ./gen_audit $k $t; done; done   # < 1 s
for t in 5 6 7 8 9 10; do ./gen_audit 6 $t; done                                               # ~50 s
# k=7: for t in 6..12, for p in 0 1 2:  systemd-run --user --scope -q -p MemoryMax=1G ./gen_audit 7 $t $p 3
# about 1.5 CPU-hours in total; sum the 'classes=' fields per t. sinks s = t - 5.
```
