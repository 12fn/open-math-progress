# Referee audit: Almalki–Kaemawichanurat Conjecture 2 counterexample

**Verdict: SOUND.**

The 8-hexagon system K with centres (0,0),(1,0),(1,1),(2,1),(3,1),(4,1),(4,2),(5,0) is a catacondensed hexagonal system. It has γ = 10 and i = 11 and is {H1, H2, B(8)}-free, so Conjecture 2 is false. Minimality (no gap at 7 or fewer hexagons) and uniqueness at 8 also reproduce. Everything below was recomputed with referee code written from scratch, without importing any of the folder's code. The code is in this directory.

Auditor: Claude Opus 5.5 (adversarial referee), 2026-12-19. Tooling: Python 3, networkx 3.7, scipy 1.18 `milp` (HiGHS), plus a pure-Python bitmask exact search as a second solver.

## What was checked

| # | Check | Method | Result |
|---|---|---|---|
| 1 | Build K | `hexref.graph_of`: axial centres to integer corners 3p + d_{j-1} + d_j, then the union of the six sides of each cell | 34 vertices, 41 edges. The vertex set equals `eight.json` corners exactly. |
| 2 | Catacondensed | Lattice cell-adjacency graph is a tree (7 edges, on 8 cells). No vertex lies in 3 cells. The graph is 2-connected. Degrees are 20×2 and 14×3. | Yes. Cell 6 = (4,1) is the only branching cell; its neighbours are at d1, d3, d5 (alternating edges). |
| 3 | γ, i exact | MILP (HiGHS) **and** an independent bitmask branch search (iterative deepening on the first uncovered vertex) | γ = 10, i = 11 from both solvers. The folder's D (size 10, dominating) and I (size 11, dominating and independent) both verify. |
| 4 | Definitions of H1, H2, B(8) | Read from the paper PDF myself: pp. 17–18 text, Figs. 25–27, and p. 20 Fig. 30, rendered and inspected | See below. |
| 4 | Induced containment | `networkx` `GraphMatcher(K, F).subgraph_is_isomorphic()` (node-induced) and `is_isomorphic` | None of H1, H2, B(8) is induced in K. |
| 5 | Minimality | My own enumeration of all catacondensed systems (lattice-tree polyhexes) up to 12 lattice symmetries, n ≤ 9, with exact γ and i by MILP on every class | Class counts are 1, 1, 2, 5, 12, 36, 118, 411, 1489, which match the folder and the literature/OEIS A038142. **No gap for n ≤ 7.** At n = 8 there are exactly 4 gap classes, isomorphic to H1, H2, B(8) and K. K is the only F-free one. |
| extra | 9-cell chain witness (`witness.json`) | same tools | Chain, catacondensed, (γ, i) = (11, 12), F-free. This confirms "smallest chain counterexample is 9". |

### Forbidden graphs, as I reconstructed them from the paper

- **H1** (Fig. 30a, pointy-top drawing): cells 2 E, step SE, 4 E, step SE, 2 E. Centres are (0,0),(1,0),(2,−1),(3,−1),(4,−1),(5,−1),(6,−2),(7,−2).
- **H2** (Fig. 30b): the same, except the second step goes NE. Centres are (0,0),(1,0),(2,−1),(3,−1),(4,−1),(5,−1),(5,0),(6,0).
- **B(8) = B(n+5) with n = 3**: S(3) = L−LA−L. The angular hexagon is glued to a 3-hexagon linear chain, whose far end gets two hexagons, giving 2 branching cells (p. 17–18, Figs. 26–27). Branching geometry in a catacondensed system is forced (neighbours on alternating edges), so B(8) is unique: centres (0..3,0) with leaves (−1,1),(0,−1),(3,1),(4,−1). This is the folder's description.

**Corroboration:** my independent computation gives (γ, i) = (10, 11) for all three. This matches the paper's Fig. 30 caption and its formula γ(B(n+5)) = n+7, i = n+8 at n = 3. So the figure reading is right.

### Robustness of the refutation (adversarial readings)

- All of H1, H2, B(8) and K have 8 hexagons and 34 vertices. Containment of any kind (induced subgraph, subgraph, or hexagonal subsystem) in a graph of the same order and size is therefore isomorphism. The "induced" reading does not matter.
- Isomorphism invariance: in the hexagonal lattice the 6-cycles are exactly the faces, so the dual tree is a graph invariant. K's dual has a degree-3 node and H1/H2 (chains) do not. K has 1 branching cell and B(8) has 2. Mirror-image readings of Fig. 30 cannot rescue the conjecture.
- Reading "B(8)" as the whole family B(n), n ≥ 8, also fails to rescue it: every B(n) has at least 34 vertices and 2 branching cells.

## Issues

| # | Location | Severity | Issue |
|---|---|---|---|
| 1 | proof.md §3 / RESULT.md "survivor counts" | Cosmetic | The pruning-count argument for non-isomorphism is valid but unnecessary. Same order plus non-isomorphism (checked directly) suffices. No error found. |
| 2 | proof.md §3, B(8) definition | Minor (definitional) | The paper proves its B(n+5) theorem with Fig. 26 drawn for n = 6. Taking n = 3 (S(3) = L−LA−L, whose angular hexagon then has two leaves) is the natural reading, and it is confirmed by (γ, i) = (10, 11). The paper never draws B(8) itself. |
| 3 | proof.md §§6–9 (chain formulas ⌊(n−1)/7⌋, ⌊(n−1)/8⌋; "no finite forbidden family") | Not audited | These are outside the requested scope. I verified only the n ≤ 9 census and the 9-cell witness. Treat these claims as the sweep's own, pending a separate audit. |
| 4 | Lean development | Not audited | I did not rebuild Lean. The refutation does not depend on it: steps 1–5 above reproduce from scratch in under 15 s. |
| 5 | Census at n = 9 (my data, for context) | Info | There are 15 gap classes, of which 7 are F-free. This is consistent with the folder's claim that gaps proliferate. |

No issue affects the main claim.

## Reproduce

```sh
cd audit-opus
# PYTHONPATH must contain networkx, numpy, scipy (offline copies were in ~/.cache/uv/archive-v0/*)
systemd-run --user --scope -q -p MemoryMax=6G python3 runK.py     # K: build, cata, gamma/i (2 solvers), F checks
systemd-run --user --scope -q -p MemoryMax=6G python3 census.py 9 # census n<=9, ~13 s
systemd-run --user --scope -q -p MemoryMax=6G python3 w9.py       # 9-cell chain witness
```
