# The complex rank of the nine-cycle is 24

> **Checking status (21 December 2026):** solved and self-checked by one AI agent (OpenAI GPT, via Codex), then attacked by an independent AI referee from a different vendor (Anthropic Claude), plus a web prior-work audit. **Re-checked on our other machine** (21 December 2026) by an AI agent with its own code, which re-implemented all three enumerations; the proof was read, not machine-checked. Not checked by any human.

**Prior work and verification (21 December 2026).** The 24-term upper bound, the problem, and the earlier exact ranks at five and seven sites are due to [Schatzki, Ma, Solomonik and Chitambar (arXiv:2209.06320)](https://arxiv.org/abs/2209.06320) and our [earlier work](../seven-qubit-graph-state-ranks/README.md), which left 22, 23 or 24. We found no later claim of the exact rank. **New here is the lower bound: no 23-term decomposition exists.** An independent [Opus referee](audit-opus/AUDIT.md) re-derived the proof (§§1–15) line by line and found no gap. It rebuilt the 24-term expansion exactly, and tested the enumeration models against about 700k explicit complex swap overlaps, with no violations. A numerical search for 23 terms (272 starts) found nothing below residual 4.0. That search is weak evidence only, and border rank is not addressed. Lean covers the abstract matrix and counting lemmas; the remaining steps are paper proofs. `check.sh` needs `~/.elan/bin` on PATH. Unpublished.

**Verdict — exact.** For nine separate qubits,
\[
  \operatorname{rank}_{\mathbb C}
   \left(\sum_{x\in\{0,1\}^9}(-1)^{\sum_{i\bmod9}x_ix_{i+1}}|x\rangle\right)=24 .
\]
The result also holds for the normalized graph state. It allows arbitrary complex one-qubit vectors in each summand. It concerns exact tensor rank only. I make no claim about border rank or the general odd-cycle problem.

## Proof outline

The upper bound is the path expansion from [the supplied work](base/README.md). It suffices to exclude length 23 since terms of shorter sums can be split.

1. Group the terms on a specified signed Pauli ray at one site. For each applicable paired cut form the matrix H of overlaps with the unnormalized target after exchanging one four-site side between terms in the group, divided by 32. The columns and transposed rows of D = I − H lie in two restricted spaces of flattening relations. Its diagonal is independent of the cut. [Proof §§1–5](proof.md) use this to exclude 22 directly and to force each signed X and Z ray at least four times at length 23.
2. In a group of size four D has rank at most one. Sections 6–10 combine parity projections, exact support enumeration and swap identities to force trace one. The enumeration allows free complex factors and leaves room for cancellations. Analytic arguments exclude all surviving patterns in every case.
3. At least one four-term group must occur by propagation of Y rays. An anticommutation argument in §12 forces a weighted balance between opposite signs at a site with three matches. This excludes every four-term X group.
4. Sections 13–15 treat a four-term Z group. Two neighboring generator checks must hold on every term. Three terms missing a specified further check would yield a rank-three matrix N of size four conjugate to I − N, with the latter of rank at most two. With two such terms, the remaining cuts force either a zero swap that must be nonzero, or a rank-one matrix with a nonzero row and column at the same zero diagonal entry. This excludes Z as well and finishes the proof.

## Reproduction and scope of verification

From this directory run `bash check.sh`. The script uses Python 3 with its standard library, systemd user scopes and Lean 4.33.1 with the built Mathlib in `FC` (default `$HOME/lean/formal-conjectures`). It runs offline. Use `FC= bash check.sh` for only the exact finite checks.

* [verify.py](verify.py) checks the paired cuts, the 24-term expansion entrywise and small coordinate calculations.
* [supports.py](supports.py), [zsupports.py](zsupports.py) and [ztrace.py](ztrace.py) are executable exhaustive certificates for §§7, 9, 10. They regenerate the finite sets and check the properties needed in the proof.
* [Bounds.lean](Bounds.lean) formalizes the main matrix lemmas and conditional combinatorial deductions, including the sign balance in §12 and the matrix contradictions in §§14–15. The translation from products to these hypotheses, light-side arguments and analytic conclusions of the enumerations remain written proofs. The theorem has no end-to-end Lean formalization.

The [certificate guide](certs/README.md) explains the four saved lists. The complete argument is in [proof.md](proof.md). PRIOR.md (unpublished note) records the initial search and gaps in coverage. I found no prior settlement in that check.
