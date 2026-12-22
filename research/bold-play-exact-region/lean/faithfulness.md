# What Lean checks

Run `bash verify.sh` from the page folder. [run.sh](run.sh) compiles in a temporary folder with the built Mathlib in `FC`. We used Lean 4.33.1. [Region.lean](Region.lean) is the necessity proof from the [earlier page](../../bold-play-under-inflation/README.md).

## Statement

[Criterion.lean](Criterion.lean) ends with `Global.criterion`. In mathematical notation it proves

```math
 \neg\operatorname{Improvement}(\alpha,r,w,B)
 \quad\longleftrightarrow\quad
 b\ge r\ \lor\ (1-w)^2 B((1-r)/r^2)\ge w(2w-1).
```

The existing `Region.Improvement` means a strict increase in expected bold value for some $`0<s<f<1`$. In the sufficient direction `Global.stakes` also covers endpoints, including zero stake and all-in, and winning children at or above the goal. Thus the Lean result gives the full deterministic one-step inequality. In the necessary direction the imported `Region.criterion` constructs an interior improvement.

The hypotheses are explicit inputs, with the following realizations in [proof.md](../proof.md).

* Two `Region.Model` structures use the same inflation, payout and split. One uses the given win probability and the other the fair probability. These include the parameter inequalities, the bound by one, the goal value and the two branch equations. Both functions are nonnegative on nonnegative fortunes and nondecreasing. Extend by zero on negative fortunes for the global monotonicity hypotheses. The equation $`p(1+r)=1`$ fixes the fair probability.
* `Global.ZeroGame p w H` describes the zero-inflation bold function via monotonicity, nonnegativity, the bound by the identity on the unit interval, the goal, the two branch equations and the classical Dubins–Savage inequality (7) on the ordered unit triangle. This last field is an external theorem used as a hypothesis. No assertion of optimality under positive inflation is assumed.

## Proof map

- [Bounds.lean](Bounds.lean) proves the lower estimates in the forms used and the unrestricted crossing lemma. The generic bound uses the loss multiplied by $`b`$ and a vanishing geometric remainder.
- [Addition.lean](Addition.lean) controls the two defects simultaneously. At iteration $`n`$ the bounds on addition and dilation are $`2k^n`$ and $`k^n`$ respectively for $`k=\max(w,1-w+1/2)<1`$. This replaces the paper's suprema by an induction.
- [Step.lean](Step.lean) proves the mixed comparison and reduces all pairs below the goal to it by geometric induction.
- [Criterion.lean](Criterion.lean) proves the composition identity, the transfer of overflow, fair-to-subfair transfer of the one-step test, and the equivalence using the necessity result.

Lean reported only `propext`, `Classical.choice`, and `Quot.sound` for `Global.criterion`. This is a statement about the checked implication under the inputs above. The probabilistic realization of the recursion, the external zero-inflation theorem, the conditional-expectation argument for arbitrary strategies, and the further results in §§7–12 have paper proofs or references only. The [other timing rule](../before-growth.md) is also outside Lean.
