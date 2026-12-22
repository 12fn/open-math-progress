# What the Lean files prove

They prove the first false stop of the small example in [§4 of the proof](../proof.md#4-a-small-example-checked-in-lean), and nothing else on this page. In particular they do not cover the headline example from the paper's Table 7.

The Lean target is the stationary optimization problem in §3 of [Poormoaied and Demirci](https://doi.org/10.1007/s00291-021-00636-x), specialized to the parameters of the counterexample. Run `bash lean/check.sh` or `bash verify.sh` from the main folder. This uses the prebuilt Mathlib dependencies of the formal-conjectures checkout selected by FC. The checkout is read only. Input modules are ordinary Lean files.

| Lean definition | Meaning in the article |
|---|---|
| `Policy`, `legal` | $`(s_1,S_1,s_2,S_2)=(s,S,t,T)`$ in (P), natural numbers including zero, with exactly the three order constraints. |
| `X`, `valid` | The Boolean is true in mode N, false in mode F. Stock is at most the larger target, and strictly above the regular threshold in N. |
| `demand` | Table 2 types 2, 3 and 7. Natural subtraction at zero gives a self event. The special reset applies only to on stock $`s+1`$. |
| `jump`, `switchTo` | Types 1, 4, 5 and 6. Off stock at or below $`s`$ recovers to $`S`$. From N, the stock argument $`y`$ is selected by `jump` before the switch. Stock above $`S`$ follows the same demand and mode rules, as required by the text for $`T>S`$. |
| `charge`, `rate` | Ten times cost per unit time. Holding contributes $`10i`$, unmet demand 500 at off zero, and order costs have multiplier 10 for demand and 1 for mode changes. These are (16), (18)–(21). A zero-unit emergency jump costs zero. See the proof for the other degenerate conventions. |
| `nextV` | $`10V(D)+V(A)`$, so subtracting $`11V`$ gives ten times the generator action. The formulation avoids signed subtraction. |
| `Mass`, `dot`, `stationary`, `cost` | Finite lists of integer masses, of positive total, supported on valid states. The balance identity is (1) of the paper tested on natural-valued functions, including all indicators. Normalization divides by total mass, with another factor 10 for cost. Repeated entries sum, missing states have zero mass. |
| `Feasible`, `Best` | A policy and stationary measure attaining a rational cost, then a feasible minimum over all such choices at fixed $`S`$. |
| `Stop`, `First`, `Global` | The two attained minima in (22) in the specified order, the least positive stopping index, and global optimality among all feasible policies. |
| `counterexample`, `conjecture_false` | The first index is five and fails global optimality, hence the stopping implication fails on this instance. |

## Scope of the formal proof

* `Inventory.lean` proves averaging, the constant extension, and the bound for every legal policy at a certified regular pair. `testRows` includes all actions through 24 at stocks through 24, a redundant extra column compared to Python. For off states the choice of target is immaterial.
* `Flow.lean` checks closure, mass, and indicator balances on listed states and proves the identity for all tests by additive decomposition. `Data.lean` and `Values.lean` contain closed terms and kernel checks. `Result.lean` assembles the proof. The generators play no logical role. `Mutations.lean` proves two altered inputs fail.
* The two final theorems have no hypotheses. Their model uses integer stationary occupations. The bridge to continuous time, uniqueness, rational representability of every stationary law, attainment outside the displayed range and alternate zero-order conventions are arguments in the [written proof](../proof.md). Lean does not formalize stochastic process theory or those bridges. No formal claim about the optimal value at 11 is made.
