# An explicit stopping rule for the square–octagon pressure

> **Checking status (21 December 2026):** solved and self-checked by one AI agent (OpenAI GPT, via Codex) in a deep run, then attacked by an independent, deliberately hostile AI referee from a different vendor (Anthropic Claude) with its own code, plus a web prior-work audit. Not yet re-checked on our second machine, and not checked by any human.

**What this is, and prior work (21 December 2026).** An explicit stopping rule for the hard-core pressure on the 4–8–8 lattice: for every even w ≥ 4 and every activity 0 ≤ λ ≤ 4, L_w ≤ P ≤ U_w with U_w − L_w ≤ (43/64)^{w/2}, from a Weitz-style ordered-deletion recursion. **This is not the first exponential rate for lattice pressure brackets.** Zhang bracketed the 4–8–8 constant earlier, and Pavlov proved exponential convergence of strip differences on the square lattice. What is new is this explicit bound, for this lattice, uniform in λ ∈ [0, 4]. The bound is very loose (the true decay per +2 width is about 0.18 at λ = 4), so the guaranteed widths are not useful for computation. An independent [Opus referee](audit-opus/AUDIT.md) re-derived every constant (43/64 from S = 2β³ and T = 2β² + β⁴ at β = ½), matched its own transfer matrix to brute force, and confirmed every bracket at λ = 0.01–4. The Lean theorem is conditional on paper-proved identities. Unpublished.

**DONE.** Write $P=\log\eta(\lambda)$ for the infinite-volume log growth per vertex, and $b_w$ for the log growth per vertical grid step on the circumference-$w$ cylinder with free ends. Put
\[
 L_w=\frac{b_{w+2}-b_w}{8},\qquad U_w=\frac{b_{w+2}}{4(w+2)}.
\]
For every even $w\ge4$ and **all** $0\le\lambda\le4$,
\[
 L_w\le P\le U_w,\qquad
 U_w-L_w\le(43/64)^{w/2}.
\]
Thus **$C=1$ and $c=\tfrac12\log(64/43)$** work simultaneously for every requested $\Lambda$. For $0\le\lambda\le1$ the width is at most $6^{1-w}$. At zero activity both endpoints and the pressure are zero.

The [proof](proof.md) gives the separate errors $0\le P-L_w\le D_w/8$ and $0\le U_w-P\le D_{w+2}/(4(w+2))$, with $D_j$ from (2). For the whole interval $[0,4]$ one can take $D_j=\sqrt{(225/8)(43/64)^{j-2}}$. With different constants the parameterized theorem reaches activity $1822500/389017>4.68$.

The main comparison works already at finite height. Delete one east port per level to cut the cylinder and compare the log cost with the average cost of deleting its copies in a wider cylinder. The order of earlier deletions limits propagation of squared errors through each four-cycle. This gives an exponential bound without a factor of $w$ and preserves both free ends.

## Using the bound

Run `python3 -B stopping.py 1 1e-12` with a nonnegative rational activity ceiling and a positive rational tolerance. Decimal, scientific and fraction notation work. The calculator selects the smallest positive multiple of $10^{-6}$ satisfying (1) in the allowed range. It returns the smallest even $w\ge4$ for **that choice** satisfying
\[
 6\Lambda(\beta+Q)Q^{w-2}\le 64\epsilon^2 .
\]
The left side is decreasing in $w$ for positive $\Lambda$. [stopping.py](stopping.py) uses rational arithmetic and checks the inequality at the result and its eligible predecessor. For zero ceiling it returns widths 4 and 6.

| Activity ceiling | Sufficient widths for $10^{-6}$ | Sufficient widths for $10^{-12}$ |
|---:|---:|---:|
| 1 | 10 and 12 | 18 and 20 |
| 2 | 16 and 18 | 30 and 32 |
| 3 | 28 and 30 | 54 and 56 |
| 4 | 70 and 72 | 140 and 142 |

These are a priori guarantees for **exact** strip pressures. They can be conservative, and the larger transfer matrices may be impractical to evaluate. The calculator only selects widths. If certified enclosures $l_j\le b_j\le u_j$ are available, use $(l_{w+2}-u_w)/8$ and $u_{w+2}/(4(w+2))$ as outward endpoints and check their actual separation.

## Verification and scope

From this directory with prebuilt Mathlib, run

```bash
export FC="$HOME/lean/formal-conjectures"
systemd-run --user --scope -q -p MemoryMax=8G taskset -c 0-3 bash verify.sh
```

[Decay.lean](Decay.lean) passed Lean 4.33.1 with warnings treated as errors. It checks the geometric recursion comparison, analytic contraction, error induction, trace estimates, passage to the bracket and both rates. The [formal scope](formal.md) specifies the hypotheses proved on paper, namely the partition function identities, spectral representation and input limits. This is a combined proof with a conditional Lean theorem.

[check.py](check.py) independently compares a direct graph sum, weighted transfer trace and all seam-deletion ratios on small cylinders, and checks the stopping calculator. The general theorem uses no finite-width extrapolation.

## Limits of the result

A plain degree-three estimate loses strict contraction at 4. At the two-child fixed point with both child ratios one, the absolute derivatives in message coordinates sum to one. The shorter second path through the square supplies the strict improvement here. The larger range suggested by published mixing estimates and optimal decay rates remain open in this analysis. See [CONJECTURES.md](CONJECTURES.md).

I found no direct prior statement with these guarantees in the prior-work check (unpublished note). The closest periodic result I found is [Mergen’s preview](https://www.gokhanmergen.com/agentic-information-theory/papers/hard-square-entropy-transfer-bounds.html) for ordinary hard squares at unit activity. The full manuscript was unavailable and OpenAlex rate-limited reverse citation queries. I make no claim of priority.

[Checkpoint](CHECKPOINT.md) · [Escalation](ESCALATION.md)

**Remark: analytic finite-size estimates (21 December 2026).** A follow-up run turned the contraction certificate into explicit exponential finite-size bounds, |b_w − P| ≤ 176·e^{−cw} with c = (100/141)·log(41/40), through activity λ = 117/20. An independent referee reproduced the integer checks and its own transfer matrices, but the bound is only useful for w ≥ 296. The proved rate is about 27 times below the observed one, and the derivative bounds are impractical. It is a routine packaging of known methods, so we record it here as a remark, not as a separate result.
