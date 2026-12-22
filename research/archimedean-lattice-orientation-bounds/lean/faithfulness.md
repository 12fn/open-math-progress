# Scope of the Lean check

Use Lean 4.33.1 with the built Mathlib environment specified by FC. From the project root run `bash lean/run.sh lean/Blocks.lean`.

* `step` is the column transfer of proof §5 on an arbitrary finite support. Its entry at i sums the number of histories from j to i times the mass at j. `run` is iteration. `propagate` expresses positivity and homogeneity. `upper` and `lower` give the powered inequalities after clearing denominators, with a the denominator and b the numerator. Apply them with the exact extreme ratio in §5.
* `chains` enumerates the remaining chain of §4. Zero means minimum, and the Boolean records whether the previous face had that label. The other extreme has the same count by reversal. `binary` counts integers encoding d-bit words excluding the two constants. `small` checks both counts, the total for the primal block, and the arithmetic comparisons for the cluster sizes and last dual, by kernel reduction.
* The graph encoding, injection, tiling geometry, rank argument, numerical vectors and passage to limits are outside these Lean theorems. The larger computation is checked by separate integer code. This is a partial formalization.
