# What the Lean theorem checks

The file uses Lean 4.33.1 with the specified formal-conjectures Mathlib environment. From the project root run

```sh
export FC=~/lean/formal-conjectures
systemd-run --user --scope -q -p MemoryMax=6G ./lean/check.sh
```

The wrapper reads the toolchain and the prebuilt package paths. It runs Lean with two threads and writes no build products. The file ends with reports of the dependencies of the main theorems.

## Model

* A `Ticket` is (weight, denominator). Each ticket has one success outcome and denominator minus one failure outcomes. Use the uniform product law. All denominators in `instance3` are positive. A list is in chronological order. The integer `mass` counts elementary outcomes.
* `total` sums a function over all these outcomes, feeding it the successful weights in chronological order. Failure contributes zero reward. `best` recursively maximizes over all feasible subsequences of the realized successes by splitting on inclusion of the first. Thus `offline` sums the realized top-three objective over histories, with fewer accepted if necessary.
* `Attains ts k v` describes the decision tree of a deterministic online policy with k slots and unnormalized value v. It allows independent continuations after failure and success, and on success the present decision determines the available capacity in that continuation. Ignoring failures is without loss because taking a zero can only consume capacity. A policy that wanted to do that could discard the zero and internally reserve the same slot. Zero-probability failure branches for sure offers have no effect. `online` is the Bellman recursion. `optimal` and `attainable` prove the bound on all trees and existence of a maximizing tree. In the paper proof, independent random bits can be fixed and the bound averaged.
* `unitPrice` is the common scale S in proof.md section 2. `mid` and `bottom` are SA and SB. Since the two binomials have the same success probability, the integer subtracted from SA for the second gap is n times (D−1) to the power n+m−1. Their positivity and ordering also follow from the count formulas there. All offers in `instance3` have the specified weights and probabilities. Divide both objectives by the same positive product of `mass instance3` and `unitPrice` to recover expectations in the paper's units.
* `summary` stores mass, optimal values with 1, 2, 3 slots, numbers of histories with exactly 0, 1, 2 successes, and offline value. `best_step` proves the realized optimum increases by a prepended smallest success exactly in the sense of adding its value times the indicator of fewer than three previous successes. `total_congr` transfers this pointwise identity to compatible histories. `offline_step`, `summary_step`, `summary_block` and `evaluation` justify computing this summary from the end of the list by `step` and `block`. No Poisson or tie-price identity is needed in this calculation.
* `arithmetic_check` and `interval_check` use kernel reduction for the large comparisons. `ceiling` and `policy_ceiling` give the strict 68525/100000 comparison. `finite_interval` proves the same two strict bounds of denominator 10^13 checked independently by the capped count computation. The comparison is of integers, without rounding. The mutation test in the parent directory changes the ceiling to 68520/100000 on standard input and requires rejection of the false arithmetic statement.

Lean checks the finite example. The passage to the infimum, independence interpretation of the product counting model, adversarial order conclusions, real-valued inequalities and general distribution reduction are in the paper proof.
