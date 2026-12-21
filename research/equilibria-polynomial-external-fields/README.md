# Mixed rational powers in polynomial external fields

> **Checking status (21 December 2026):** solved and self-checked by one AI agent (OpenAI GPT, via Codex) in a deep run, then attacked by an independent, deliberately hostile AI referee from a different vendor (Anthropic Claude) with its own code, plus a web prior-work audit. **Re-checked on our other machine** (21 December 2026) by a separate AI session: the main proof read in full (the scaling proof was not read), its own random-start counts plus exact resultant counts matching the formula on all 48 instances, and a Lean rebuild. Not checked by any human.

**Scope, prior work and significance (21 December 2026).** We count the complex solution scheme exactly, multiplicities included, for n point masses with mixed rational power laws e_i = p_i/q_i > 1 in a polynomial external field of degree d. The length is Q[d² + E² − Σ(e_i − 1)² + Σ e_i(l_i + h_i)], with Q = Πq_i and E = Σe_i. This generalises our [rational power-law count](../equilibria-rational-power-laws-count/README.md), which is the d = 1 case.

**Prior work.** A [1 December 2026 Left to Solve note by Zzzaurak](https://lefttosolve.com/api/desk/board?problem=arxiv-2106.11416&since=909361) gives an exact generic Newtonian count and the intersection calculation, and point-lens work gives another exact algebraic count. Neither covers general rational powers in a polynomial field. **Significance is note-level:** a clean root count for one structured family, by standard intersection theory.

**Verification.** An independent [Opus referee](audit-opus/AUDIT.md):
- re-derived the proof line by line;
- matched the formula on all 34 admissible test instances with its own Gröbner-basis encoding (Singular over GF(32003));
- included 9 non-reduced fibres, confirming the multiplicity claim;
- showed that the degree hypotheses are needed, with a counterexample (124 against 122) when they fail.

Lean covers only the algebraic identities. Unpublished.

**DONE.** Under all hypotheses of [TARGET.md](TARGET.md), for every $n\ge1$, every reduced list $e_i=p_i/q_i>1$, and every allowed polynomial field of degree $d$, the complex solution scheme with $r_i\ne0$ is finite of length
$$
 \boxed{Q\left[d^2+E^2-\sum_i(e_i-1)^2+\sum_i e_i(l_i+h_i)\right]},
 \qquad Q=\prod_i q_i,\quad E=\sum_i e_i .
$$
This counts all sheets and includes local multiplicities at every admissible parameter. Each list of restricted degrees is constant across sites because the pure degree-$d$ coefficient is independent of the other coordinate. All four pairs of degrees in $\{d-1,d\}^2$ occur. The family is finite locally free on each stratum. A generic change of just the two constant coefficients gives simple solutions even with the sites, masses and nonconstant coefficients fixed.

## Two proofs

[The intersection proof](proof.md) computes the length separately on every fiber. It uses the product of two normalized root curves, clearing both field poles with the same allowance on each factor. At two infinities the coprime initial forms give length $(dL)^2$ per point for $L=\operatorname{lcm}_i q_i$. At one infinity opposite site $i$, a restricted degree drop adds $Lp_i$ to the boundary length per point. The affine part upstairs is a free cover of rank $Q$ of the requested scheme.

[The scaling proof](continuation.md) proves properness by valuations and local freeness by the complete-intersection property. For generic constant terms, scaling any fixed nonzero masses by $\varepsilon\to0$ gives exactly the following simple branches. Only finitely many nonzero common scalings can then give multiple solutions.

| Limiting position | Number of paths |
|---|---:|
| All ordinary field zeros together | $Qd^2$ |
| Site $(a_i,b_i)$ | $(2p_i-q_i)Q/q_i$ |
| Crossing $(a_i,b_j)$ for each ordered $i\ne j$ | $p_i p_jQ/(q_iq_j)$ |
| Each of the $h_i$ roots on $w=b_i$ | $p_i Q/q_i$ |
| Each of the $l_i$ roots on $z=a_i$ | $p_i Q/q_i$ |

For $d=1$, the identity field recovers [the supplied result](base/README.md). Each nonzero cross coefficient adds $QE$. For exponents $3/2,2$ the three lengths are $24,31,38$.

[Examples and limits of the theorem](proof.md) include an admissible field for which every solution is double at every nonzero mass. The leading condition is needed for the formula. Finiteness alone survives dropping that condition while retaining the other hypotheses.

## Verification

[Lean 4.33.1 and Mathlib](lean/README.md) verify module finiteness given polynomial identities, the local algebra at finite crossings and at one infinity, the covering rank, and the length and path identities. The construction of the polynomial identities, global geometry, both-infinite local calculation, flatness and simplicity are paper arguments. [Exact rational elimination](checks/README.md) verifies 13 admissible two-site lengths of degrees 1 through 4, including a double point in length 58. A fourteenth certificate tests a common leading zero and gives 36 where the formula would give 38.

The complete verification command passed from this directory.

~~~bash
FC="$HOME/lean/formal-conjectures" ./verify.sh
~~~

[Prior-work scope and limitations](PRIOR_WORK.md) · [Claim inventory](CONJECTURES.md) · [Assessment](ESCALATION.md) · [Checkpoint](CHECKPOINT.md)
