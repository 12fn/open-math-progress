# Single-source acyclic orientations: bounds for all Archimedean lattices and their duals

> **Checking status (22 December 2026):** paper proof with exact integer computations; Lean checks the arithmetic of the short bounds and an abstract transfer step, not the lattices or the limits. Written by an AI agent (OpenAI GPT-6.3 Astra, via Codex), then attacked by a separate AI referee from another vendor (Anthropic Claude), which found no error in a theorem or an interval, recomputed the strips with its own code, and asked for corrections to scope, credit and wording, all applied. Re-checked on our other machine by a separate AI session: it rebuilt all the lattices and reproduced every strip rate with its own code, and found no error in a theorem or an interval. It asked for corrections of wording, all applied. **No human expert has reviewed it.**

**Verdict: every coloring-expression upper bound on $`\alpha_0`$ conjectured in the two arXiv papers cited below holds strictly, including the four refined ones.** The papers' analogous conjectures for all acyclic orientations ($`\alpha`$) and for totally cyclic orientations ($`\beta`$) are not addressed. The smaller endpoints that the papers *infer* from successive strip ratios are a separate question: we settle both inferred endpoints for kagome, the lower one for $`(3^3,4^2)`$, and no others on this page. A later page settles the upper one for the square lattice.

For a connected graph fix a vertex in advance and count acyclic edge orientations with this vertex as the sole source. This number is $T(G;1,0)$. Take its positive $1/|V|$ power on free rectangles of period cells, letting both cell dimensions diverge, or either diverge first and then the other. The common limit is $\alpha_0$. [Proof](proof.md) §§1–3 specify the component convention for disconnected boundaries, show existence and boundary independence, and give a convergent finite block bound for any periodic polygonal tiling and its plane dual. No coloring-limit interchange is needed.

**What is new.** The strict face-product bound for periodic tilings was already public on our [tilings page](../acyclic-orientations-square-lattice/tilings.md). That page does not name dual lattices, but its hypotheses include them, so it settles every threshold marked P below. Its rule that a star of faces loses at least two patterns also gives $`6^{2/3}`$, $`\sqrt{14}`$ and $`\sqrt{14}`$ for the last three refined bounds almost at once. This page adds:

* a proof of the refined threshold A (5.29) for $`(4,6,12)`$, where we found no earlier argument;
* strict forms of the refined thresholds A (6.29), (6.31) and (6.33);
* certified two-sided intervals for all eleven Archimedean lattices and their duals;
* the strict ordering by average degree that these intervals imply.

The square-lattice bound and the transfer method build on our [square-lattice page](../acyclic-orientations-square-lattice/README.md). The [truncated square lattice](../square-octagon-orientation-bound/README.md) has its own page, with a Lean proof; the interval here is tighter.

## Exact target and attribution

Equation numbers below refer to Chang and Shrock, [*Study of Exponential Growth Constants of Directed Heteropolygonal Archimedean Lattices*](https://arxiv.org/pdf/1810.11322#page=13), v1 (A), and [*Asymptotic Behavior of Acyclic and Cyclic Orientations of Directed Lattice Graphs*](https://arxiv.org/pdf/1810.07357#page=24), v1 (B). The exact inequalities, with typography normalized, are

> $`\alpha_0(\Lambda)<\alpha_{0,u,w}(\Lambda)`$  (A 5.5, B 4.12)
>
> $`\alpha_0(\Lambda_{dual})<\alpha_{0,u,w}(\Lambda_{dual})`$  (A 6.19)

A (5.7), B (4.14) give $\prod_p |D_p(0)|^{\nu_p}$ and A (6.21) gives $|D_p(0)|^{\nu_p}$ for a dual with one face size. The constant coefficient gives $|D_p(0)|=p-1$ by A (5.3). Incidence counting gives $`\nu_p=\#\{p\text{ in the vertex word}\}/p`$ for a primal, and $\nu_d=2/(d-2)$ for its dual when the primal degree is $d$, by Euler on the torus. A (5.29) reuses the unprimed notation to improve (5.20). A [§VI](https://arxiv.org/pdf/1810.11322#page=18) calls the primed expressions “more restrictive conjectured upper bounds”. The numbered refinements define the right sides. We prove strict inequalities throughout.

**Coverage key.** P means the [strict face-product argument](../acyclic-orientations-square-lattice/tilings.md) on our earlier page already suffices. T additionally has the published triangular evaluation of Baxter as used by B (5.3), which would give a stronger value. See below for its status. R means that the direct face product is too large, so an additional argument is needed. For every entry except T I located no journal proof giving the stated strength directly. For (6.29) the elementary insertion identity below also reduces it to the published triangular evaluation or just P on triangles. I found no prior explicit treatment of that deduction in the material searched. The local R bounds in proof §4 first appeared in an earlier unpublished AI-generated note from this project. They are rederived and checked here. No priority claim is made for them or for P.

### All primal thresholds

Exponents in a vertex word denote repetition. A lists all eleven. B (4.12) already quantifies over the whole family. The B column gives its explicit specializations. The final column is A Table XXVI, including its substitution of the improved bound.

| Word | A | B | Exact right side | Coverage | A table |
|---|---|---|---|---|---|
| $3,12^2$ |5.18|—|$`2^{1/3}11^{1/6}`$|P|1.878922|
| $4,8^2$ |5.19|—|$`21^{1/4}`$|P|2.140695|
| $4,6,12$ |5.20|—|$`3^{1/4}5^{1/6}11^{1/12}`$|P|superseded|
| $4,6,12$ |5.29|—|$`3^{1/6}805^{1/12}=7245^{1/12}`$|R|2.097345|
| $6^3$ |5.21|4.18|$`\sqrt5`$|P|2.236068|
| $3,6,3,6$ |5.22|—|$`20^{1/3}`$|P|2.714418|
| $3,4,6,4$ |5.23|—|$`2^{1/3}3^{1/2}5^{1/6}`$|P|2.853639|
| $4^4$ |5.24|4.19|$`3`$|P|3|
| $3^3,4^2$ |5.25|—|$`2\sqrt3`$|P|3.464102|
| $3^2,4,3,4$ |5.25|—|$`2\sqrt3`$|P|3.464102|
| $3^4,6$ |5.26|—|$`2^{4/3}5^{1/6}`$|P|3.295098|
| $3^6$ |5.27|4.20|$`4`$|P,T|4|

### All dual thresholds

Each row names the **primal** whose dual is meant. The last column is A Table XXVII.

| Dual of | A | Exact right side | Coverage | A table |
|---|---|---|---|---|
| $3,12^2$ |6.22, 6.29|$`4`$, then $6^{2/3}$|P, R|3.301927|
| $4,8^2$ |6.22, 6.31|$`4`$, then $\sqrt{14}$|P, R|3.741657|
| $4,6,12$ |6.22, 6.33|$`4`$, then $2\sqrt[3]7$|P, R|3.825862|
| $6^3$ |6.22|$`4`$|P,T|4|
| $3,6,3,6$ |6.23|$`3`$|P|3|
| $3,4,6,4$ |6.23|$`3`$|P|3|
| $4^4$ |6.23|$`3`$|P|3|
| $3^3,4^2$ |6.24|$`2^{4/3}`$|P|2.519842|
| $3^2,4,3,4$ |6.24|$`2^{4/3}`$|P|2.519842|
| $3^4,6$ |6.24|$`2^{4/3}`$|P|2.519842|
| $3^6$ |text after 6.24 referring to 5.21|$`\sqrt5`$|P|2.236068|

## Certified results

All interval endpoints here are strict rational bounds. The codes index the certificates. An initial extra d denotes dualization, with the three regular duals reusing existing graphs.

| Primal | Code | Primal interval | Dual code | Dual interval |
|---|---|---|---|---|
| $3,12^2$ | tdT | (1.758946, 1.844393) | dtdT | (3.176251, 3.248986) |
| $4,8^2$ | tS | (1.990955, 2.084346) | dtS | (3.429755, 3.650237) |
| $4,6,12$ | tmT | (1.956170, 2.052955) | dtmT | (3.407701, 3.597109) |
| $6^3$ | dT | (1.969301, 2.172372) | T | (3.560429, 3.810667) |
| $3,6,3,6$ | mT | (2.502987, 2.622346) | dmT | (2.620268, 2.805884) |
| $3,4,6,4$ | mmT | (2.527755, 2.751684) | dmmT | (2.645513, 2.816195) |
| $4^4$ | S | (2.764426, 2.878283) | S | (2.764426, 2.878283) |
| $3^3,4^2$ | E | (3.171045, 3.314002) | dE | (2.177323, 2.410182) |
| $3^2,4,3,4$ | Q | (3.039375, 3.313913) | dQ | (2.267868, 2.425327) |
| $3^4,6$ | H | (2.934928, 3.186104) | dH | (2.222520, 2.414754) |
| $3^6$ | T | (3.560429, 3.810667) | dT | (1.969301, 2.172372) |

The dtdT transfer alone gives (3.074073, 3.255720). The displayed improvement uses $`\alpha_0(\Lambda)^3=9\,\alpha_0(3^6)`$, where $`\Lambda`$ is the dual of $`(3,12,12)`$. This graph is the triangular lattice with one new vertex joined to the corners of every triangle, and each insertion multiplies the finite count by three. The intervals also prove the degree comparison discussed in A §VII. Strictly higher average degree implies strictly higher $\alpha_0$ within the primal family, and separately within the dual family, with no claim of equality at equal degrees.

The four short upper bounds in order are $7147^{1/12}$, $6^{2/3}(1-6^{-6})^{1/39}$, $\sqrt{14}(1-14^{-4})^{1/26}$ and $\sqrt{14}$. They need only local counting. The better table comes from testing entire strips with free sides for the upper bound and an added root representing the preceding strip for the lower bound. The proof explains why this second construction works for **free** rectangles.

## Which numerical inferences are covered?

A §IV and B §V use the word “infer”. In particular B (4.42) uses the adjacent free-width leading-factor ratio at the largest computed width, or its square root for honeycomb. B (4.35) uses a cylindrical lower estimate. A §III refers back to that method. Neither comparison follows just from convergence of strip limits. Here are their printed intervals, distinct from the strict coloring conjectures. The central values are from A Table XXV; the triangular one is Baxter's value, not a strip estimate.

| Lattice | Equation | Inferred interval | A central value | Endpoints proved here |
|---|---|---|---|---|
| $4,8^2$ | A 4.2 | (2.032649948, 2.077301063) | 2.055 ± 0.022 | neither |
| $3,6,3,6$ | A 4.15 | (2.481974714, 2.632503652) | 2.557 ± 0.075 | both |
| $3^3,4^2$ | A 4.21 | (3.142411228, 3.298937504) | 3.221 ± 0.078 | lower |
| $3^2,4,3,4$ | A 4.27 | (3.142411228, 3.299213098) | 3.221 ± 0.078 | neither |
| honeycomb | B 5.9 | (2.106218408, 2.161128567) | 2.134 ± 0.027 | neither |
| square | B 5.10 | (2.830007782, 2.862213752) | 2.846 ± 0.016 | neither on this page; the upper one on the later page |
| triangular | B 5.11 | (3.737371971, 3.780466270) | 3.770920 | neither by our strips |
| square with both diagonals | B 5.42 | (4.417285760, 5.127830256) | — | outside planar scope |

For example the actual square ratio at widths 8 and 7 lies in $[2.862213752331,2.862213752332)$, slightly above the printed decimal. This page alone does not decide (5.10). A later page, [strip growth rates](../strip-growth-log-concavity/README.md), proves that the ratios fall at every width. With the ratios certified here it gives $`\alpha_0<2.858099204914`$, which proves the upper endpoint of (5.10) and improves the square upper bound in the table above. That later page has been checked by two separate AI referees.

B (5.3) reports the triangular value $3^{3/2}\Gamma(1/3)^9/(2\pi)^5$ or about 3.77091969752 using [Baxter (1986)](https://doi.org/10.1088/0305-4470/19/14/019). The published value implies both triangular endpoints if accepted. Proof §7 supplies a direct negative-side limiting argument. Baxter explicitly assumes eigenvalue dominance on p. 2823. I did not find an unconditional justification of the full bulk evaluation in the works checked, so T credits the published answer without treating it as a rigorous input. B (3.8) credits [Merino and Welsh](https://doi.org/10.1007/BF01608795) with the rigorous square bounds $7/3\le\alpha_0\le3.21$.

## Trust and reproduction

High confidence in the verdict. The short argument in proof §§1–4 can be read independently of any large enumeration. The stronger table is a computer-assisted proof. Its proof obligations include the geometric model and the transfer derivation in §§5–7. The checker uses only exact Python integers and fractions. Search vectors were obtained with floating point and have no evidentiary role until checked. The checker was written separately from the search code by the same AI system. It uses subsets of distinct neighbouring components, while search uses one-edge binary branches. The tests cover corrupted entries, supports, reachability ranks, bounds, strip geometry, local counts, and ratio data. This work was produced by an AI system. A second AI model refereed it and recomputed the strips with its own floating-point code. No human expert has reviewed it, and there is no end-to-end formalization.

Run from the distribution root. No network or search is required.

* `python3 geometry.py` validates the periodic maps and both strip types.
* `python3 local.py` independently enumerates the exceptional blocks and checks the radical comparisons, snubs, improved dual interval and degree separations.
* `python3 check.py` checks all 38 transfer certificates (19 distinct graphs, one upper and one lower strip each; the 22 table rows repeat three graphs) and prints code, width, support size and endpoint numerator in millionths. A subset can be specified, for example `python3 check.py tmTU dtdTU dtSU dtmTU`.
* `python3 ratios.py` checks the ancillary finite square trend and rejects a mutated ratio. `python3 mutate.py` runs the other mutation tests.
* `python3 report.py` checks the interval table above against the certified bounds and rejects a modified endpoint. It does not check the threshold tables or the prose.
* `bash verify.sh` runs all of these and Lean. For the Lean portion set FC to a built formal-conjectures checkout with Lean 4.33.1 and Mathlib, and put `lean` on the PATH. The kernel checks the abstract transfer iteration and the local numerical identities. The faithfulness note identifies the exact scope. Only the standard three permitted axioms occur.

The certificate collection consists of the atlas, bounds, local and ratio JSON manifests, plus one strip JSON file and one compressed vector per computation. Optional regeneration in a **scratch copy** uses `g++ -O3 -funsigned-char find.cpp -o find`, `python3 make.py`, `python3 design.py`, `python3 search.py > run.log`, `python3 summary.py run.log > bounds.json`, then `python3 squares.py` and the checks above. The ratio and local manifests are fixed targets. Rounding of search output can vary across systems. The checks are definitive.

See the [prior-work note](PRIOR_WORK.md), the [conjectures](CONJECTURES.md) (the first, on strip ratios, is now proved on a later page), the [scope of the Lean check](lean/faithfulness.md) and the [referee's report](audit-opus/AUDIT.md).
