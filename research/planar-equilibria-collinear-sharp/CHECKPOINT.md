# Checkpoint · 21 December 2026 · DONE

## Current state

The full [success rule](TARGET.md) is met for every $n\ge2$. The [result](README.md) and [paper proof](proof.md) are complete. [Sharp.arbitrary_line](lean/All.lean) proves the exact count and full-parameter neighborhood estimate. [Sharp.open_sharpness](lean/Sharpness.lean) proves open sharpness, with a noncollinear triple throughout the open set for $n\ge3$. Both include all sizes under one theorem. There is no genericity condition on the line data.

The clean command below exited successfully on Lean 4.33.1, compiling all 13 modules sequentially with no warnings. The reported dependencies of both final theorems were propext, Classical.choice and Quot.sound. See [verification notes](lean/README.md). The build leaves no generated objects.

~~~bash
FC="$HOME/lean/formal-conjectures" ./verify.sh
~~~

## What worked and what did not

* The proposed lift and Schur complement worked. The exact third derivative of the reduced force is nine times the variance of the reciprocals of the signed separations, with normalized positive weights. Distinct sites force strict positivity.
* Counting pairs by reflection alone would lose control as soon as the sites move off the line. The implicit function theorem applied directly to the singular two-component force would require an invertible Jacobian. Solving the first component alone gives a smooth scalar family, and three applications of Rolle bound it uniformly. Compactness then excludes extra roots.
* In Lean the first assembly still assumed local implicit graphs. The smooth inverse theorem for the map keeping the parameters and replacing the unknown by the force supplied those graphs. The final statements discharge the intermediate assumptions. The formal proof uses equality of two weighted sums for uniqueness and a continuous scalar identity to exclude collisions, as detailed in §7.
* The preliminary [prior-work search](PRIOR_WORK.md) found no prior settlement. OpenAlex returned HTTP 429, so the same-date citation list in [the supplied check](base/PRIOR_WORK.md) was used. Priority is unverified.

## Remaining work

No gap remains for this target. For reproduction, run the command above and inspect the two final statements and the definitions of physical, Good, ThroughOrigin and Spans. Optional further formalization could cover the paper-only neighborhood lower bound and the classification by the cubic discriminant in §6. The unrestricted linear conjecture is a separate problem. This argument relies on collinearity at the base and gives no estimate of how close that global conjecture is.
