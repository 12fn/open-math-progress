# Signed genome distance fluctuations

> **Checking status (21 December 2026):** solved and self-checked by one AI agent (OpenAI GPT, via Codex) in a deep run, then attacked by an independent, deliberately hostile AI referee from a different vendor (Anthropic Claude) with its own code, plus a web prior-work audit. **Re-checked on our other machine** (21 December 2026) by a separate AI session: the proof and appendix read in full, distances matching on every matching for n ≤ 6 across the break sizes tested, the appendix checked by exact chi-square up to n = 26, and a Lean rebuild. Not checked by any human.

**Scope, prior work and verification (21 December 2026).** For every fixed k ≥ 2, we derive the limiting law of the k-break distance between a uniformly random signed circular genome and a single reference circle, with any fixed chromosome count. The fluctuations have variance of order log n, with moment convergence. For k ≥ 3 the limits are minima of Gaussian combinations, and for k ≥ 5 they are provably non-Gaussian. **Honest significance:** that non-Gaussianity is tiny. At k = 5 the limit is 0.0025 in Kolmogorov distance from a normal, while finite-n corrections, of order 1/√log n, are much larger even at n = 10¹⁵. So in practice normal approximations are not where they fail.

**Prior work.** The signed DCJ (k = 2) law and its log-variance are known, as are finite signed 3- and 4-break distributions and a Gaussian limit for unsigned DCJ. Our k = 2 statement is therefore close to known results. The k ≥ 3 limits are what we found no prior statement of. This extends our [genome-rearrangement tables](../hultman-signed-polynomial-algorithm/README.md).

**Verification.** An independent [Opus referee](audit-opus/AUDIT.md):
- checked every link of the proof;
- verified the distance formula by exhaustive search for n ≤ 7, k = 2–5;
- matched literal random-genome simulations (n up to 10⁶) and exact Ewens sampling (to n = 10¹⁵) against the claimed limits.

Unpublished.

**Proved for every fixed \(k\ge2\)** with a single reference circle, unrestricted intermediates, and uniform input either unrestricted or given any fixed chromosome count \(h\ge1\). This includes \(h=1\). See the [paper proof](proof.md). With \(q=k-1,\ m=(\log n)/(2q)\) and independent standard normals, the laws are
\[
 \begin{aligned}
 (n-d_2-m)/\sqrt m &\Rightarrow Z_0,\\
 (n-qd_k-qm/2)/\sqrt m &\Rightarrow Z_1+\min_{y\in Y_q}\sum_{r=2}^{q-1}y_r Z_r\qquad(q>1).
 \end{aligned}
\]
Here \(Y_q\) is exactly the face in [TARGET.md](TARGET.md), with the empty sum zero. All nonnegative integer and positive absolute moments converge. The limiting law is Gaussian exactly for \(k=2,3,4\), with respective variances \(1,1,5/4\). At \(k=5\) it is already \(Z_1+\min(Z_3,(2Z_2+Z_3)/3)\).

* For every fixed \(h\) the total variation distance between the full conditional and unrestricted breakpoint types is asymptotic to **\(e^{-1/2}/(4n)\)**. The leading term comes from shared reference edges. A single switch gives the dimension bound needed for the limit law, and two disjoint switches give the sharper comparison in the appendix. Short-cycle factorial moments and long-cycle bounds give a joint Gaussian limit for all residues.
* For \(q>1\), the same face \(Y_q\) prices the fractional packing at **every** nonnegative supply. Nonnegative prices extended by \(y_0=0,y_1=1\) belong to it exactly when subadditive modulo \(q\) with \(y_r+y_{1-r}=1\). For integer cycle counts the resulting approximation to \(n-qd_k\) errs by at most \(2q-3\).
* From \(q=4\) onward, two feasible prices give Gaussian upper bounds with distinct variances, ruling out any Gaussian limit. The first correction to the mean of \(n-qd_k\) relative to \(qm/2\) is strictly negative of order \(\sqrt m\).

The proof uses no conjectures or finite-case extrapolation. The [prior-work search](PRIOR_WORK.md) found no such general result, with incomplete citing-list coverage.

## Verification

The [Lean 4.33.1 checks](lean/README.md) cover the linear independence argument given swap witnesses, the global price domination theorem, and the non-Gaussian obstruction for every \(q\ge4\) given the linear upper bounds. The probabilistic convergence, matching interpretation, construction of witnesses, spectral estimates, sharp comparison and distance reduction are proved on paper.

Two independent rational calculations agree on [all 119 vertices](certificates/vertices.tsv) for \(2\le q\le13\). The [209 full type comparisons](certificates/types.tsv) cover \(2\le n\le20,\ 1\le h\le n\), including the projection and residual checks of the appendix for \(n\ge4\). The [certificate notes](certificates/README.md) give the methods and scope. All checks passed together. To replay from the project directory with the existing Mathlib installation, run

```sh
export FC="$HOME/lean/formal-conjectures"
systemd-run --user --scope -q -p MemoryMax=8G taskset -c 0-3 bash check.sh
```

See [CONJECTURES.md](CONJECTURES.md) for evidence and limitations.

**Note on convergence speed.** For chromosome counts h = 2 and 3, the asymptotic in (16) sets in very slowly: 8n²·χ² is only 0.24 and 0.04 at n = 26, against 1.10 for h = 1. Convergence there is logarithmic.
