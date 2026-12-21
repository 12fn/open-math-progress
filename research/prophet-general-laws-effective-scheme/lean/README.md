# Scope of the Lean checks

Run from the parent directory with the supplied Mathlib build.

```sh
export FC="$HOME/lean/formal-conjectures"
systemd-run --user --scope -q -p MemoryMax=8G ./lean/check.sh
```

The script reads the installed toolchain and package paths, checks each source with Lean 4.33.1 and two jobs, and writes no build artifacts. All 16 printed declarations reported only `propext`, `Classical.choice` and `Quot.sound`. These are separate checks of [the proof](../proof.md). There is no end-to-end formalization of the infimum theorem.

## Bellman recursion, §2 and §3

[Terminal.lean](Terminal.lean) uses Bochner integrals for lists of integrable real functions on an arbitrary probability space. In `bell μ c xs j` the terminal continuation is $c$ whenever at least one slot remains. Use $c=0$ for the original problem. The recursion uses the marginal laws at each step. It has the online interpretation for independent offers by the conditioning argument of §1. The function `top` takes maxima pathwise, so it gives the prophet under the joint law. Both use the same skip-or-take decision and zero value at zero capacity.

* `first_positive` compares `grouped` on any list of blocks with `bell` on its flattened list. The operator `first` uses the current value on the positive event and recurses within the block on its complement. A miss for the whole block keeps the full continuation. Under independence, this integrates the first-positive law. The policy interpretation uses nonnegativity and the fact that one can ignore a zero. The formal comparison uses measurability and integrability, without a restriction on support.
* `compensate` proves the suffix identity (6) for any terminal continuation $c$ at least the original one-place value. `initial` sets $c$ equal to that value. The recursion `cap` retains an extra final capped zero for nonnegative offers. Dropping that zero before the independent terminal prize has no effect. A prize of mean $c$ at the end has exactly the continuation encoded here.
* `prophet` proves (5) without normalizing. Its proof uses the pointwise bound `loss` and the integrated telescoping identity `charge_mean`. No independence or finite-support hypotheses are needed for those comparisons of functionals.

## Length reduction, §2

[Shorten.lean](Shorten.lean) uses arbitrary probability spaces and finite index types.

* `lower_tail` uses independent measurable zero-one counts and their mean sum. It proves the bound $2^{-(m+1)}$ for fewer than $l+1$ survivors at mean $2(l+1+m)$. In particular the product calculation uses Mathlib's independence theorem. `cut_loss` converts the numerical tail and payoff bounds to the retained fraction.
* `one_loss` uses the contribution $C_i$ and its version $F_{ij}$ with a single earlier offer zeroed. The formal hypotheses include $C_i\le F_{ij}$, agreement when that offer vanishes, and independence of $F_{ij}$ from its zero indicator. `collision` sums these estimates over all designated earlier offers, then over the list. Its input bound on realized loss is the double sum of selected contributions times earlier-hit indicators. The ranking, feasibility and independence arguments establishing these inputs are in §2.
* `shorten_ratio` combines the two retention bounds with online monotonicity and feasibility. The threshold selection, construction of the blocks, adjacent-pair count and comparison with the prescribed $H$ are paper arguments.

## Threshold interpolation and grid, §§4–5

[Grid.lean](Grid.lean) uses zero-based marginals indexed by natural numbers. Only the first $k$ matter. Extend a row beyond its last free cumulative probability by ones. In (8) this has no effect on the first $k$ outputs.

* `endpoints` proves affine interpolation of a positive part between adjacent thresholds. `offline_endpoints` gives convexity for the maximum with a fixed competing value, the part of the top sum that depends on the rounded offer.
* `online` proves the accumulated sum error for any two lists of rows enjoying the coordinatewise inequalities of upward rounding. Lemma `path` applies to every prefix of the backwards computation. `label` proves the comparison of values under common-uniform sampling, given the two cumulative inequalities for the sampled labels. The finite row representation, actual construction of those samples and offline expectation comparison from pathwise order are in the paper.
* `grid_bound` proves the one-sided quotient estimate, `finite_bound` the terminal-prize error using (7), and `enclosure` the final arithmetic implication from the two infimum bounds and grid and prize errors. The compactness, attainment and infimum transfers, rational enumeration, and Python implementation are outside Lean.
