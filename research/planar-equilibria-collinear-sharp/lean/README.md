# Formal verification

Run from the project root with the preinstalled Lean 4.33.1 toolchain and Mathlib build.

~~~bash
FC="$HOME/lean/formal-conjectures" ./verify.sh
~~~

The script checks all 13 files in dependency order in a fresh directory under this one. It uses the installed libraries directly, without fetching packages or writing to the library tree. The build runs in a systemd user scope with 8 GB memory and CPU affinity 0–3. It checks warnings and the printed axiom dependencies and removes the temporary objects when finished.

## Statements to inspect

The two final theorems cover the success rule in [TARGET.md](../TARGET.md).

* [Sharp.arbitrary_line](All.lean) takes $2\le n$, good data $p$ and a line through the origin. It proves the exact alternatives $n+1,n+3$ at $p$ and produces an open set containing $p$ on which all data are good and all counts are at most $n+3$.
* [Sharp.open_sharpness](Sharpness.lean) takes only $2\le n$. It produces a nonempty open set on which every configuration is good, has exactly $n+3$ roots and, if $3\le n$, has a triple of sites of nonzero signed triangle area.

The proof uses $\mathbb C$ as a real normed plane. In [Escape.lean](Escape.lean), Params is the product of a labeled site array and a real mass array. The set physical excludes every site and imposes the original vector equation with the norm cubed as denominator. In [Sharpness.lean](Sharpness.lean), Good means injective site array and strictly positive masses. Spans means some determinant of two differences of sites is nonzero. ThroughOrigin in [All.lean](All.lean) means one unit complex rotation makes every site real. A site at zero is allowed. The extended natural cardinality Set.encard counts distinct points and is infinite for an infinite set, so each upper bound also implies finiteness.

## Proof map

| Files | What is checked |
|---|---|
| [Axis](Axis.lean) | Strict increase within each gap, a signed polynomial for the intermediate value theorem at its endpoints, both exterior intervals, and the bijection with $n+1$ gap indices. |
| [Line](Line.lean), [Weights](Weights.lean) | The two-moment uniqueness argument in [§7](../proof.md#7-scope-of-the-formal-proof), exact count, disjointness of a pair and a singular axial zero, a sharp family for every size and strict weighted variance. |
| [Cubic](Cubic.lean) | Differentiation of the physical weights along the branch in $u$, elimination of its slope, and the third derivative of $yQ(y^2)$ at zero. |
| [Rolle](Rolle.lean), [Escape](Escape.lean) | The triple Rolle argument with parameters, and confinement of every nearby solution to any open cover of the base solutions. |
| [Neighborhood](Neighborhood.lean) | Identification with the physical plane and assembly of the upper bound from local chart data. The remaining files supply those data. |
| [Implicit](Implicit.lean), [Force](Force.lean) | Smooth implicit graph from the inverse function theorem, directional derivatives, the regular kernel test and continuation of simple roots. |
| [Branch](Branch.lean), [Uniform](Uniform.lean) | Both graphs at a triple zero, their agreement for the unperturbed parameters, partial derivative continuity, and the neighborhood bound for sorted sites on the real axis. |
| [Sharpness](Sharpness.lean), [All](All.lean) | Persistence of distinct simple roots, open sharpness and the signed-area test, transport by a permutation and rotation. |

The formal proof is independent of Weierstrass preparation. The paper adds a criterion on the entire lifted domain, a neighborhood lower bound, an analytic local length interpretation and a full parameter discriminant for the three counts. Those refinements are outside the two final Lean statements.
