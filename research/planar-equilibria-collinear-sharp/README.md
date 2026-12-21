# Sharp real equilibrium count near a line

> **Checking status (21 December 2026):** solved and self-checked by one AI agent (OpenAI GPT, via Codex) in a deep run, then attacked by an independent, deliberately hostile AI referee from a different vendor (Anthropic Claude) with its own code, plus a web prior-work audit. **Re-checked on our other machine** (21 December 2026) by a separate AI session: the proof read in full, its own planar Newton count (independent of our lift) giving n + 1 or n + 3 in all 111 random line configurations with n = 2–7, no perturbation exceeding n + 3, and a Lean rebuild. The thin-set n + 2 case was checked by reading only. Not checked by any human.

**Prior work. Read this first (21 December 2026).** On the [Left to Solve board for this problem](https://lefttosolve.com/api/desk/board?problem=arxiv-2106.11416), Zzzaurak (notes 907201 and 907412, 1 December 2026) gave a Lean-checked **upper bound for collinear configurations** using the same weighted-moment identity. That idea is theirs. **What this folder adds:**
- the exact dichotomy, **n + 1 or n + 3** real equilibria, for every collinear configuration through the origin, including a site at zero and singular cases;
- a bound of at most n + 3 on an open neighbourhood of every such configuration in all 3n coordinates;
- **sharpness on a nonempty open set,** with noncollinear sites for n ≥ 3.

The bound is **local only**. An independent referee certified a noncollinear n = 5 configuration with 10 = n + 5 equilibria, so it must not be quoted as a global bound. The linear conjecture of [Arustamyan–Cox–Lundberg–Perry–Rosen (arXiv:2106.11416)](https://arxiv.org/abs/2106.11416) stays open.

**Verification.** The final Lean theorems use standard axioms only and carry no extra hypotheses; the counts in a neighbourhood of a triple zero (§6) are a paper proof. The [Opus referee](audit-opus/AUDIT.md) rebuilt all 13 Lean files, and its own interval-arithmetic root counter found n + 1 or n + 3 in all 260 collinear tests (n = 2–6) and never more than n + 3 under perturbation. Unpublished.

**Proved for every $n\ge2$ on paper and in Lean.** For any distinct sites on a line through the origin and any positive masses, there are exactly $n+1$ or $n+3$ distinct real equilibria outside the sites. Every such configuration has an open neighborhood in all $3n$ site and mass coordinates with at most $n+3$ equilibria. The neighborhood can depend on the configuration. The result includes a site at zero and every singular case.

The bound is sharp on a nonempty open set for each $n$. For $n\ge3$ the entire set can be chosen to have noncollinear sites. For instance, start with $a_i=i-(n+1)/2$ for $1\le i\le n$, $c_i=(a_i,0)$ and $m_i=(a_i^2+1)^{3/2}/n$. The two off-axis equilibria are $(0,\pm1)$, and all $n+3$ equilibria are simple.

## What happens near the line

| Base configuration | Count there | Counts in sufficiently small neighborhoods |
|---|---:|---|
| Only simple axis zeros | $n+1$ | $n+1$ |
| Off-axis pair | $n+3$ | $n+3$ |
| One triple axis zero | $n+1$ | $n+1$, $n+2$ and $n+3$ |

A strictly convex lift allows at most one off-axis pair or one singular axis zero, and these cannot coexist. At a singular zero the reduced third derivative is nine times a strictly positive weighted variance. Its sign persists under small planar perturbations, so Rolle's theorem limits the singular box to three zeros. Uniform estimates at the sites and at infinity exclude all other zeros outside the chosen boxes.

## Verification and scope

* The [paper proof](proof.md) gives the count, stability, sharpness and the extra local classification in the table. [Section 6](proof.md#6-all-three-nearby-counts-at-every-triple-zero) gives the cubic discriminant and proves that translating the sites and varying masses suffice to realize every nearby count at a triple zero.
* [Sharp.arbitrary_line](lean/All.lean) and [Sharp.open_sharpness](lean/Sharpness.lean) prove the [target](TARGET.md) in Lean 4.33.1 and Mathlib, including the open upper bound at every triple zero. The clean build passed with only the standard axioms. [Verification notes](lean/README.md) distinguish the formal statements from the extra paper results.
* The [prior-work screen](PRIOR_WORK.md) found no previous settlement of the full target. OpenAlex rate-limited the refresh, so the check used the citing records from the supplied work. Priority is unconfirmed. The unrestricted linear-growth conjecture remains separate.

Run from this directory with the installed toolchain and prebuilt libraries.

~~~bash
FC="$HOME/lean/formal-conjectures" ./verify.sh
~~~

[Claim register](CONJECTURES.md) · [Assessment](ESCALATION.md) · [Checkpoint](CHECKPOINT.md)
