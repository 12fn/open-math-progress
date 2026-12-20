# Replaying and reviewing the evidence

Start with [RESULT.md](RESULT.md). All computations use integer grid cells. Only the optional comparison to Sicherman's drawing needs the network or Pillow.

| Claim | Primary check | Separate check |
|---|---|---|
| Tiling at 280 | `verify.py` on [panel.txt](panel.txt) | Lean permutation proof `YPanel.panel` |
| Valid parameter range | Area argument and Reid coloring in [proof.md](proof.md) | Lean `reduced` |
| Coverage | `verify_all.py` removes exactly the 418 surviving boards | `crosscheck.py` enumerates by notch side, Lean `explicit_cases` and `count_cases` |
| 318 long arms | `check.cpp` partial-prefix feasibility | `strip.cpp` reachable row sets |
| 15 short notches | `corners.py` integer bit sets | `search.cpp` incidence counts |
| 44 other individual cases | `check.cpp` ordered failure recursion | `zdd.cpp` family transfer |
| 29 larger cases | `rows.cpp` two-ended trie transfer | `zdd.cpp` one-way binary diagrams |
| 12 larger cases | `rows.cpp` two-ended trie transfer | `second.cpp` two-ended binary diagrams |
| Corrupt evidence | `mutation.py` | `mutation_cross.py` |

All entries in [cert/](cert/) are whitespace-separated decimal integers, with a leading method letter and final `NO`. Each row describes one reproducible computation. There is no reliance on timing, wall-clock cutoffs, absent output or an unverified SAT verdict. A row can be replayed on its own using the corresponding command from the project root.

| Format | Single replay |
|---|---|
| `D w W mode bits count NO` | `./run ./check w W mode bits` |
| `D w r 2 bits count NO` | `./run ./check w r 2 bits` |
| `M w W count NO` | `./run python -c 'import corners; print(corners.test(36,39))'` for the given example |
| `R w W d H counts… NO` | `./run ./rows w W d H` |
| `T w r counts… NO` | `./run ./strip w r w` |
| `C w W count NO` | `./run ./search w W 1000000 0 1` |
| `Z w W mode counts… NO` | `./run ./zdd w W mode` |
| `B w W d H top bottom NO` | `./run ./second w W d H` |

Here w is the arm width, W the outer side, r the required tip depth, d the top depth, H the gap height and bits the log base two of the cache size. For Z and D, mode 0 processes descending rows, mode 1 diagonals and D mode 2 an arm-tip rectangle. The small strip and direct-search probes report to standard error. For T the recorded values are column 3 for rows 1 to r. For C the count is column 6 and the verdict column 5. For the remaining native programs the certificate suffix is on standard output. The dispatchers perform the comparisons automatically.

The line `B 36 41 16 14 4408362940770 4290720087690 NO`, for example, means the second solver processed 16 rows from the top and 11 from the bottom of a side-41 L, leaving 14 in the middle. The counts are sizes of families of distinct occupancy patterns. Recomputing the join proves the negative verdict. The main solver uses a different cut for this board. The separate boundaries comparison reruns it with the B parameters.
