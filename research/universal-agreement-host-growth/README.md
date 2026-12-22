# Universal agreement hosts have subexponential thresholds

> **Checking status (22 December 2026):** paper proof; Lean checks the main combinatorial lemmas, not the theorem. Written by an AI agent (OpenAI GPT-6.3 Astra, via Codex), then attacked by a separate AI referee from another vendor (Anthropic Claude), which found no error in the main results and asked for corrections to the credit and the wording, all applied. A second AI referee on our other machine then rebuilt the argument and tested it with independent programs. It found one unjustified sentence in the proof of inequality (4), which the first referee had missed; the repair changes no statement or constant and is applied. **No human expert has reviewed it.**

**Proved in [proof.md, §§2–4](proof.md#2-general-theorem-and-conventions).** For the least number of leaves of a labelled unrooted binary tree forcing agreement on $k$ labels against every opponent,
```math
\boxed{\displaystyle\ln n(k)=\Theta\!\left(\frac{(\ln k)^2}{\ln\ln k}\right).}
```
More explicitly, for $`q(k)=\ln n(k)\,\ln\ln k/(\ln k)^2`$,
```math
\frac1{12}\le\liminf q(k)\le\limsup q(k)\le45 .
```
Thus $n(k)$ is superpolynomial and subexponential. Superpolynomial growth was already proved by [The-Anh Vu-Le](https://github.com/vltanh/phylogenetics-open-questions/blob/main/answers/packages/habib2024.7-universal-five/docs/paper.tex), with $`\liminf \ln n(k)/(\ln k\,\ln\ln k)\ge1`$ and the exponential upper bound $n(k)\le D(k-3,k-2)+2$. The matching order, and in particular subexponential growth, is new here. The question is due to [Habib, Roy, Hasan, Rahman and Bayzid](https://doi.org/10.1186/s12862-024-02309-z).

* [§3](proof.md#3-opponent-for-an-arbitrary-host) gives a deterministic opponent for each proposed host. It groups small clades along paths, reverses the order of the remaining branches, and bounds rooted and unrooted agreements separately. Only one graft in an agreement can require the larger unrooted bound.
* [§4](proof.md#4-hosts-forcing-large-agreement) fixes a host alternating balanced trees and combs. If the opponent scatters too many different positions along a path, that path supplies a large unrooted agreement. Otherwise one can combine rooted agreements in many rows or pass to a denser copy.
* [§1](proof.md#1-the-caterpillar-rate) separately proves $\ln c(k)=k\ln(1+\sqrt2)+O(\ln k)$ for the caterpillar threshold, using Vu-Le's rooted run bound. Thus caterpillars are asymptotically suboptimal.

**Verification.** The proof needs no search or finite certificate. [Lean 4.33.1 and Mathlib](lean/README.md) verified nine principal declarations for the combinatorial estimates and inductions. The tree interpretations and asymptotics are paper arguments. Replay from this directory with `FC="$HOME/lean/formal-conjectures" ./lean/verify`.

**Limits.** The constants 1/12 and 45 are not optimised. A [later page](../universal-agreement-host-leading-constant/README.md) proves that $`q(k)`$ converges to 1/2. The bounds are asymptotic. The host in §4 needs $t\ge2^{18}$ and says nothing practical about small $k$. Known exact values are $n(4)=6$ (Habib et al.), $n(5)=11$ (Vu-Le) and $n(6)=19$ ([our earlier page](../phylogenetic-universal-host-six-leaves/README.md)). [§5](proof.md#5-limits-and-verification) gives counterexamples to naive multiplication and root recovery. See [the prior-work record](PRIOR_WORK.md) for attribution and search limits. The proof was produced by an AI system and checked by a separate AI referee pass with independent code ([audit](audit-opus/AUDIT.md)). No human expert has refereed it.
