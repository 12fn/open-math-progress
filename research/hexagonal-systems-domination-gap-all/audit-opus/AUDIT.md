# Referee audit: max (i − γ) over catacondensed hexagonal systems = ⌊(n−1)/7⌋

[Note added on 23 December 2026: `RESULT.md`, named below, is now `README.md`.]

**Verdict: SOUND.** I tried to break it three ways: by reading the proof, by re-deriving the finite certificate with my own code, and by brute-force enumeration with my own generator and solvers. Nothing broke. The upper bound covers arbitrary branching and even covers formal "helicene" gluings that collide in the plane. The lower-bound families embed in the lattice and hit the bound exactly.

Referee: Opus, 2026-12-20. Everything is in this folder. No git, no network except pip, at most 4 cores, with heavy runs under `systemd-run --user --scope -p MemoryMax=6G`.

## What I ran (all my own code)

| Check | Tool | Result |
|---|---|---|
| **Re-derive the infinite-proof certificate from scratch** | `ref_dp.py` | My own subset-enumeration DP uses the states, marking rule and normalisation of §3. Starting from E and closing under A, S, R and ordered F gives exactly **12 ordinary and 34 independent normalised vectors**, the same sets as `certificate.json`. The label-level transitions are well defined (every vector in a label gives the same destination and charge), and they equal the printed unary and binary tables entry by entry. The root claim also holds: S always charges 1 and closure (4) adds 1, on every vector in both modes. **All 8,009 potential tests pass** for both p and q, using the printed p and q. All entries are ≥ 0. |
| DP sanity | `ref_dp.py` | Whole-tree DP values equal the census/SAT values on all 219 bin-sample words. |
| **Exhaustive enumeration n = 1..12** | `ref.cpp` | Own generator. It builds abstract port-trees of hexagons with no two fused sides adjacent (no ortho fusion), grows them by adding leaves, and dedupes by the minimum over (root cell, start port, orientation) of a DFS serialisation. Each structure is flagged *lattice* (embeds in the hex lattice with cell adjacency equal to the tree) or *non-lattice* (a helicene-type collision). Graphs are built by union-find gluing, with V = 4n+2 and E = 5n+1 asserted. γ and i come from my own exact branch-and-bound, and every returned set is re-verified as dominating, or as independent and dominating. |
| Lattice class counts | " | 1, 1, 2, 5, 12, 36, 118, 411, 1489, 5572, 21115, 81121 for n = 1..12. These are the known catacondensed benzenoid counts, and they equal census.txt. |
| Bins (n, b, γ, i) | " | My joint histogram for n ≤ 12 is **identical** to census.txt (106 bins). The counts for Δ = 1 and for branched Δ > 0 match the §7 table. |
| max Δ and the branching inequality | " | max Δ = ⌊(n−1)/7⌋ for every n ≤ 12 (0 for n ≤ 7, 1 for n = 8..12). **Zero violations** of 7Δ ≤ n−1 or 8Δ+3b ≤ 2(n−1) among lattice systems. |
| Helicene-type (non-lattice) gluings | " | 1, 5, 35, 200, 1121, 5919, 30509 abstract-only structures for n = 6..12 (the n = 13 run was killed for time). **Zero violations.** Some have Δ = 1 from n = 10 on, which is still within the bound. This matches the proof's claim (§2, §5) that the upper bound holds for every formal glued tree. |
| SAT cross-check of the solver | `sat_check.py` (python-sat, CaDiCaL, seq-counter cardinality) | This is a separate geometric word→graph builder with fractional corner coordinates. It reproduces (γ, i) for all 220 census bin samples through n = 15 and for all 21 gap-two words. My C++ solver agrees on the same words. |
| Extremal examples | `wordcheck.cpp` (128-bit build of the same solver plus lattice check) | n = 8: SARSSARE (b=0), SARSSFEE (b=1), SFESSFEE and SFSSFEEE (b=2) all have (γ, i) = (10, 11), and b = 2 makes 8Δ+3b = 14 = 2(n−1) tight. n = 15: all 21 gap-two words have (18, 20) and embed in the lattice. The chain (SARSSAR)²E gives (18, 20). The alternating family with b = 4 gives (18, 20) with equality in the b-inequality. Larger cases: n = 22 gives (26, 29) for both the chain and the b = 6 family. n = 29 gives (34, 38) for both the chain and the b = 8 family (gap 4, inequality tight). Padded cases d = 2, 3, 6 give (8r+d+2, 9r+d+2) as claimed. All embed without accidental contact. |

## Proof read (proof.md), focused on branching

- **§2, plane to tree.** This is correct. The Euler count gives n−1 shared sides, and cells share at most one side, so the cell graph is a tree. Consecutive shared sides of one cell would force an internal vertex. So a degree-3 cell has exits {ab, cd} relative to the entry xy (alternating sides), and E/A/S/R/F are exhaustive. The upper bound is explicitly proved for formal trees, which include all planar ones, so geometric realisability matters only for the lower bound. That is checked.
- **§3, cut DP at a branching cell.** I hunted for a missed attachment case or a local-to-global leak:
  - The children of F are vertex-disjoint and have no edges between them. The only edge between the two exit pairs is bc, which lies inside the cycle and is handled by the cycle test/marking. So child optimisations are independent given W.
  - An entering endpoint tagged u can only be covered by its in-cell neighbour (a or d) or by the other endpoint. The latter is excluded because an "x" tag on the other endpoint makes this one covered, and states ux and xu do not exist. Entry sides are disjoint from exit sides, so no child can cover it. The rejection rule is therefore exact.
  - Exit states ux and xu cannot arise, because exit pairs are cycle-adjacent. Independent mode never produces xx because of the edge test. My DP asserts both.
  - Every vertex is charged exactly once: 4 fresh vertices per cell, plus 2 at the root closure (4).
  - Normalising by min{cc, xc, cx} and carrying charges is additive, as in (3). The xx entry can be −1 (label T) and that is handled.
- **§4–5, cancellation.** Summing the local inequality over the cells of t telescopes. Each non-root pair appears once as an output and once as a child input, and the E cells have no inputs. Σδ = B_i(t) − B_γ(t) = Δ, because both modes add exactly 2 at the root (verified on all 46 vectors). The F count in t equals b, because the root leaf is S and every F cell has degree 3. The p, q ≥ 0 drop is valid. No hidden assumption remains: closure and the label-level well-definedness are what make checking 88 label pairs sufficient, and I verified both independently.
- **§6, embeddings.** The written projection argument is plausible, and my lattice check confirms the specific instances for r ≤ 4. I did not re-prove the general-r embedding beyond those instances. The argument is the simple "projection on d1 increases by 4 per block" argument and I see no hole in it.

## Issues

| # | Location | Severity | Issue |
|---|---|---|---|
| 1 | proof.md §6 (alternating construction, general r) | Low | The embedding for all r rests on the written projection argument. I machine-checked r ≤ 4 (n ≤ 29) and padded variants. The argument reads correctly. A general-r machine check is not available, and it isn't needed, because the chain family alone gives the lower bound ⌊(n−1)/7⌋ and the chain embedding is trivial (steps in d0, d1). The alternating family matters only for the "b = 2r is attained" refinement. |
| 2 | proof.md §1 / RESULT, definitions | Low (referee limitation) | I could not re-read Almalki–Kaemawichanurat (Mathematics 10 (2022) 67) offline to confirm the conventions. It doesn't matter: the bound is proved for formal gluings too, so including or excluding helicenes doesn't change the answer. The lower-bound witnesses are genuinely planar. |
| 3 | RESULT "Exhaustive check" | Info | My independent enumeration stops at n = 12. It does not reach their n = 15. Gap 2 first appears at 15, and I verified those 21 words directly but did not enumerate all of n = 14–15 myself. The infinite proof doesn't depend on the census. |
| 4 | Lean | Info | I did not rebuild Lean. My Python re-derivation of the finite certificate replaces it as an independent check of the same finite facts. |

No fake passes found. The census, the certificate and my independent computations agree everywhere I could compare them.

## Re-run

```
g++ -O2 -std=c++17 -o ref_bin ref.cpp && ./ref_bin 12 dumps      # enumeration (≈1 min)
g++ -O2 -std=c++17 -o wc_bin wordcheck.cpp && ./wc_bin < words.txt
python3 -m venv venv && venv/bin/pip install python-sat
venv/bin/python ref_dp.py binwords.txt                             # certificate re-derivation (1 s)
venv/bin/python sat_check.py < binwords.txt
```
Binaries and the venv were deleted after the run. Logs: `run12.log`, `mine12.txt`, `theirs12.txt`, `sat_bins.txt`, `cpp_bins.txt`.
