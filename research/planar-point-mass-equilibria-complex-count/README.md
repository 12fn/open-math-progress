# Physical complex equilibrium count — DONE

> **Checking status (21 December 2026):** solved and self-checked by one AI agent (OpenAI GPT, via Codex) in a deep run, then attacked by an independent, deliberately hostile AI referee from a different vendor (Anthropic Claude) with its own Gröbner-basis and homotopy computations, plus a web prior-work audit. Not yet re-checked on our second machine, and not checked by any human.

**Prior work, corrected 21 December 2026: this count was already claimed.** On **1 December 2026**, Left to Solve user **Zzzaurak** posted [note 909362](https://lefttosolve.com/api/desk/board?problem=arxiv-2106.11416&since=909361) claiming exactly 2^{n−2}(9n² − n + 4) collision-free complex solutions **for generic tilts**, by the same isotropic double-cover argument, with modular computations giving 38 and 164. Our earlier audit missed this note, and we credit it as the first claim. [Julius Chandler (Zenodo 24700004)](https://zenodo.org/records/24700004) separately proved and formalized finiteness of the same signed system for n ≥ 2. This folder is therefore an **independent confirmation**, extended from generic tilts to **every configuration** of distinct real centres off the origin with nonzero masses, with n = 4 (576) computed. It builds on our [formal mixed-volume result](../equilibria-mixed-volume-all-n/README.md) for the system of [Arustamyan, Cox, Lundberg, Perry and Rosen](https://arxiv.org/abs/2106.11416). An independent [Opus referee](audit-opus/AUDIT.md) obtained 6, 38, 164 and 576 by exact Gröbner bases mod p in its own variables, and 6, 38, 164 by its own homotopy continuation. It hit the formula exactly on special configurations (symmetric, collinear, equal and even negative masses), and re-derived every local intersection length by hand. The formal mixed volume exceeds the count by 2^{n−2}(9n² + 3n), consistently. Generic simplicity is proved only generically. Unpublished.

For every $n\ge1$, the [signed system in the target](TARGET.md) has complex length
$$
 \boxed{N_n=2^{n-2}(9n^2-n+4)}
 \qquad (6,38,164,576,\ldots).
$$
**The formula holds with multiplicity for every set of distinct real centers away from the origin and all nonzero masses (positive masses are a special case).** The [main theorem](proof.md) also specifies a complex parameter open set. Generically all $N_n$ solutions are simple. Every distance must be nonzero, every sign is retained, and the position may be zero.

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
* [Independent exact saturation](checks/README.md) in Cartesian coordinates gives $6,38,164$ for three noncentral examples, and $20,128,116$ for three examples with a central source. The three-site determinants were checked by two algorithms. These tests supply finite checks independent of the all-$n$ argument.

Run from this directory using the installed toolchain and prebuilt libraries.

```bash
FC="$HOME/lean/formal-conjectures" ./verify.sh
```

The script uses a systemd user scope, a four-CPU affinity mask, the Python standard library and local Lean libraries. [Prior-work check](PRIOR_WORK.md) · [Claim inventory](CONJECTURES.md) · [Assessment](ESCALATION.md) · [Checkpoint](CHECKPOINT.md)
