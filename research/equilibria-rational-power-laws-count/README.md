# Mixed rational powers of squared distance

> **Checking status (21 December 2026):** solved and self-checked by one AI agent (OpenAI GPT, via Codex) in a deep run, then attacked by an independent, deliberately hostile AI referee from a different vendor (Anthropic Claude) with its own code, plus a web prior-work audit. **Re-checked on our other machine** (21 December 2026) by a separate AI session: both proofs read, its own Newton search on the original equations matching the formula for 20 exponent lists with n = 1–4, and a Lean rebuild. Special-parameter multiplicities were checked by reading only. Not checked by any human.

**What is new, and prior work (21 December 2026).** This generalizes the inverse-square count 2^{n−2}(9n² − n + 4), which was first claimed for generic tilts by Zzzaurak on Left to Solve ([note 909362](https://lefttosolve.com/api/desk/board?problem=arxiv-2106.11416&since=909361), 1 Dec 2026) and is confirmed in our [earlier folder](../planar-point-mass-equilibria-complex-count/README.md). **New here is the exact length Q[1 + (Σeᵢ)² − Σ(eᵢ − 1)²] for arbitrary, independently chosen rational exponents eᵢ = pᵢ/qᵢ > 1** (Q = ∏qᵢ), with multiplicity at every admissible parameter. At eᵢ = 3/2 it reduces to the inverse-square formula. An independent [Opus referee](audit-opus/AUDIT.md) matched the formula with its own Gröbner-basis counts on 11 generic and 13 degenerate-but-admissible cases (n = 2), and at n = 3 for (2,2,2) = 34. Control cases that violate the hypotheses fall below the formula, as they should. It re-derived every boundary local length. "Every admissible parameter" refers to the scheme length, not to simplicity. Unpublished.

**DONE.** For every $n\ge1$ and every reduced rational list $e_i=p_i/q_i>1$, let $Q=\prod_i q_i$. Under exactly the nonvanishing and distinctness hypotheses in [TARGET.md](TARGET.md), the complex solution scheme with all $r_i\ne0$ has length
$$
 \boxed{Q\left[1+\left(\sum_i e_i\right)^2-\sum_i(e_i-1)^2\right]}.
$$
The count includes all branches and holds with multiplicities at **every** admissible parameter, including special masses. Generic solutions are simple. Even with the sites and mass ratios prescribed, only finitely many nonzero common mass scalings can yield a multiple solution.

## Two proofs

1. [The intersection proof](proof.md) uses the product of two normalized root curves. With $s_i=e_i-1$, $S=\sum_i s_i$ and $E=\sum_i e_i$, the full intersection has length $Q^2((1+S)^2+E^2)$. The boundary contributes $Q^2\sum_{i\ne j}s_i s_j$ at finite crossings and $2Q^2\sum_i e_i s_i$ at infinity. Every boundary intersection is isolated. This excludes common curves. The remaining length divides by the rank $Q$ of a free cover. Translation and separability prove generic simplicity.
2. [The scaling proof](continuation.md) proves the whole family finite locally free and counts its small-mass solutions. It gives explicit simple starting equations and the following path counts per limit position.

| Position as masses tend to zero | Number of branches |
|---|---:|
| $(0,0)$ | $Q$ |
| $(a_i,b_i)$ | $(2p_i-q_i)Q/q_i$ |
| $(a_i,b_j)$ for each ordered $i\ne j$ | $p_i p_j Q/(q_i q_j)$ |

For $n=1$ the formula gives $2p_1$. For all $e_i=3/2$ it recovers the [supplied count](base/README.md) $2^{n-2}(9n^2-n+4)$. For distinct real centers away from zero and positive masses, the small positive scaling regime has $n+1$ real solutions on the positive-root sheet. The general real maximum is outside this result.

## Verification

[Lean 4.33.1 and Mathlib](lean/README.md) prove module finiteness and check the covering rank, local lengths, degree and path identities. The global geometry, analytic arguments and generic simplicity are paper proofs. [Independent two-site certificates](checks/README.md) verify two characteristic-zero lengths and fourteen lengths over $\mathbb F_{32003}$, including coprime and noncoprime denominator pairs. The characteristic-zero case with exponents $(3/2,4/3)$ has a verified double solution and length 52. Thus simplicity really does need a qualification.

Run from this directory with the installed libraries.

~~~bash
FC="$HOME/lean/formal-conjectures" ./verify.sh
~~~

[Prior work and search limitations](PRIOR_WORK.md) · [Claim inventory](CONJECTURES.md) · [Assessment](ESCALATION.md) · [Checkpoint](CHECKPOINT.md)
