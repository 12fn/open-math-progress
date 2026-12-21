# Discovery and reproduction

The exact verification in [README.md](README.md) is independent of the search. The approach extends [the base search](base/NOTES.md). A search on the distinct columns uses at most 66 variables for any of the three trees.

## Finding the orders

[search.cpp](discovery/search.cpp) assigns weights, chooses one least pair per sum, and counts cubics all three of whose pairs survive, respecting repeated indices. For sorted indices this count is obtained from intersections of the upper triangular adjacency rows of the surviving pairs, squares included. Its excess over the number of distinct degree-three images was the search objective. The three image counts are 1,186 for comb, 1,223 for fork and 1,180 for split. Tie choices in this heuristic have no role in verification.

Starting from perturbed quadratic forms on the three integers `((a00+a01)/2, a00, a10)`, the annealer changes one weight at a time. The first coordinate is integral since each internal node has two children. The code packs the three coordinates in base 32. Even sums of three columns fit without carries. The bit masks have 128 bits to handle the 66-column case.

* Seed 12 reached zero excess for the comb.
* Seed 12 also worked for the fork. Its first exact certificate needed 111,112 outside products. Seed 14 gave a different order with a much smaller check.
* On the split tree the seed-12 run stopped at excess two. Starting further, cooler runs from this vector reached zero. [near.txt](discovery/near.txt) records that starting point.

[discover.py](discovery/discover.py) converts the winning pair choices to small positive integers by repeatedly adjusting weights at violated comparisons, then shifting by a constant. It computes supporting forms from incident lower facets of the lifted configuration and boundary normals in the original coordinates. With four free columns, it uses the normal of the lifted facet directly. With fewer free columns it combines incident normals. The comb uses a fixed boundary multiplier of 17. For the fork and split it tries several multipliers, estimating enumeration sizes by counting multisets with a dynamic program. The generator also tries several integer weight vectors preserving the same comparisons. All accepted conditions are checked again in [check.py](check.py) from scratch.

## Optional commands

To replay the search and compare each selected vector and each JSON certificate, run with GNU C++17 and Python from the project root.

```bash
systemd-run --user --scope -q -p MemoryMax=8G bash discovery/run.sh
```

The full replay passed here. Floating-point annealing trajectories and pseudorandom distributions may differ by platform. To skip the C++ search and regenerate the JSON comparison from just the stored vectors, run

```bash
systemd-run --user --scope -q -p MemoryMax=8G python3 -B discovery/discover.py --check
```

[expand.py](expand.py) renders all the linear and quadratic rules in the 512-variable ring. Use `python3 -B expand.py --check` for a comparison, or omit `--check` to regenerate the text files. The main command `python3 -B check.py --proof` already checks them.

The [Lean build](runlean.sh) checks the generated Lean files against JSON before compiling. The chart proofs and branching trees are split across modules to keep every compiled file under 5 MB. All sources are included. No installed proof search or external algebra system is required.
