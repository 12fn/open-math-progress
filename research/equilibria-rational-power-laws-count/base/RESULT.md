# Physical complex equilibrium count — DONE

For every $n\ge1$, the [signed system in the target](TARGET.md) has complex length
```math
\boxed{N_n=2^{n-2}(9n^2-n+4)}
\qquad (6,38,164,576,\ldots).
```
**The formula holds with multiplicity for every set of distinct real centers away from the origin and all positive masses.** The [main theorem](proof.md) also specifies a complex parameter open set. Generically all $N_n$ solutions are simple. Every distance must be nonzero, every sign is retained, and the position may be zero.

## Why this is the physical degree

In isotropic coordinates the distance squares separate. [The proof](proof.md) constructs two smooth projective square-root curves. Write $D=2^{n-1}$. Their product provides a compactification on which the two physical force equations have the following intersections.

| Contribution | Points or total | Local length |
|---|---:|---:|
| Full intersection with multiplicities | $D^2((n+2)^2+9n^2)$ | varies |
| Two finite branch points of different indices | $D^2n(n-1)$ | 1 |
| Infinity against a branch point, either order | $2D^2 n$ | 3 |

All other boundary cases are excluded. The isolated boundary intersections rule out common curves. After subtraction, the open part has length $2^nN_n$. Each signed solution lifts by independently choosing the first square root in each pair, and finite freeness preserves this factor even for multiple points.

[A second proof](continuation.md) scales all masses toward zero and gives starting equations for continuation. The $2^n$ branches near the origin, $4n2^{n-1}$ near centers, and $9n(n-1)2^{n-2}$ near mixed limits exhaust all solutions for sufficiently small nonzero scaling. This also gives a physical range of simple solutions for each fixed configuration satisfying the hypotheses.

The [supplied independent-coefficient count](base/README.md) exceeds $N_n$ by $2^{n-2}(9n^2+3n)$, with ratio tending to two. On the real positive-distance sheet $N_n$ is an upper bound. The linear growth problem for the maximum real count remains open in this work.

## Exceptional data and verification

* If one center is the origin and $n\ge2$, [§7](proof.md#7-what-changes-when-a-center-is-the-origin) gives length at most $N_n-18\cdot2^{n-2}$, with equality for generic positive masses at these fixed centers and an exact local correction otherwise. For one central source the scheme has curves.
* [Lean 4.33.1 and Mathlib](lean/README.md) check the chart lengths starting from the cleared sections, boundary exclusions, quadratic tower rank and dimension multiplication, and the arithmetic of the two proofs. The global geometry and analytic arguments are paper proofs. There is no claim of end-to-end formalization.
* [Independent exact saturation](checks/README.md) in Cartesian coordinates gives $6,38,164$ for three noncentral examples, and $20,128,116$ for three examples with a central source. The three-site determinants were checked by two algorithms. These tests supply finite checks independent of the all-$`n`$ argument.

Run from this directory using the installed toolchain and prebuilt libraries.

```bash
FC="$HOME/lean/formal-conjectures" ./verify.sh
```

The script uses a systemd user scope, a four-CPU affinity mask, the Python standard library and local Lean libraries. [Prior-work check](PRIOR_WORK.md) · [Claim inventory](CONJECTURES.md) · [Assessment](ESCALATION.md) · [Checkpoint](CHECKPOINT.md)
