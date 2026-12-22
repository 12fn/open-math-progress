# Chang–Chen (6.1) for every dimension

> **Checking status (20 December 2026):** solved and self-checked by one AI agent (OpenAI GPT, via Codex), then attacked by an independent AI referee from a different vendor (Anthropic Claude) that wrote its own code, plus a web prior-work audit. Re-checked on our other machine (a separate AI session, 2026-12-20: own rows N = 3..20 matching the certificate, own propagation and interval-enclosure spot checks, Lean rebuild; the N ≥ 20 analytic chain was not independently re-derived there); not checked by any human.

**Prior work and verification (20 December 2026).** This extends our [dimensions 2–11 result](../sierpinski-dimer-monomer-bounds/README.md) (a copy is in `base/` for the verifier). Chang and Chen already state the non-strict bounds for d = 2–4. We found no proof or claim of (6.1) for all dimensions. An independent [Opus referee](audit-opus/AUDIT.md) re-derived §§2–6 line by line and found no error. It recomputed the stage-one rows by brute force and a Gaussian expansion for N ≤ 6 and by a separate dynamic program for N ≤ 13, and they agree with the certificate. A second-machine check reproduced all rows N = 3..19. It also checked that the finite range meets the asymptotic boxes at N = 20 with no gap, and it ran `./verify`. **Trust boundary:** the analytic estimates (§§2–6) are a paper proof. Lean checks only the final algebra, and nothing mechanically links the C++ interval output to the Lean hypotheses. The tightest interval box clears its threshold by a thin margin (0.941 against 0.95). Unpublished.

**Verdict — proved, with both inequalities strict.** This is a computer-assisted mathematical proof for the ordinary unit-weight gasket, for every integer $d\ge2$ and every integer $m\ge1$.

Let $N=d+1$. Let $v_m(k)$ count matchings with a **specified** set of $k$ outer corners covered and all the other outer corners uncovered. Let $M_m$ count all matchings and put
```math
f_m=v_m(0),\qquad
\alpha_m=\frac{v_m(1)}{v_m(0)},\qquad
\gamma_m=\frac{v_m(N)}{v_m(N-1)} .
```
The growth constant $z=\lim_{m\to\infty}(\log M_m)/|V(SG_d(m))|$ exists. In the notation of [Chang and Chen, Conjecture VI.1, (6.1)](https://arxiv.org/pdf/cond-mat/0702071#page=22), the result is
```math
L_m=\frac{2\log f_m+N\log(1+2\gamma_m)}{N^{m+1}}
<z<
U_m=\frac{2\log f_m+N\log(1+2\alpha_m)}{N^{m+1}} .
```
Moreover $`L_m<L_{m+1}<z<U_{m+1}<U_m`$ and
```math
0<U_m-L_m\le\frac{4}{dN^m}(1/4)^{2^{m-1}} .
```
Every row $v_m$ for $m\ge1$ is positive and strictly log-concave.

## What closes the dimension gap

The [base proof](base/proof.md) gives a dimension-free induction once the first positive stage satisfies strict log-concavity and a bound on the spread of its ratios. The [new proof](proof.md) establishes both hypotheses. In fact, with $b_k=v_1(k)$, for $N\ge7$ we prove
```math
0<1-\frac{b_k b_{k+2}}{b_{k+1}^2}<N^{-2}\qquad(0\le k\le N-2).
```
This controls the total drop by summing the successive drops. For $3\le N\le6$ we check the required spread directly.

* **For $`N\ge20`$**, rescale the Gaussian moment formula for the first gluing. The common junction of two unmarked corners contributes a negative square. The competing positive square is controlled by an orthogonal expansion in independent centred variables. A separate estimate bounds the combined error from all sign patterns. The parameter $`a=1/(1+2c)`$ with $`c(1+2c)=N-1+\delta`$ lies in $(0,0.151]$. We choose $`\delta=-1/4`$ or $17/20$ according to whether at most half the other corners are marked or more than half are marked. The [interval computation](uniform.cpp) proves the scalar estimates over 298 closed boxes covering its whole required range, down to zero. It gives the stronger upper bound $`19/(20N^2)`$ in this range.
* **For $`3\le N\le19`$**, [exact clique elimination](enumerate.cpp) gives every coefficient and [integer comparisons](check.py) check every required sign and spread inequality. The [row certificate](certificate.json) uses dimension $`d`$ as key. The [interval certificate](bands.txt) is described in §6 of the proof.

A separate [asymptotic sketch](asymptotic.md), not used by the theorem, indicates that $N^2(1-b_k b_{k+2}/b_{k+1}^2)$ tends to $1/3$ uniformly in $k$. The explicit inequalities above use the interval proof, which supplies a finite cutoff.

## Verification and limits

Run `./verify` here. This recompiles and runs both computations, compares the certificates, rebuilds the relevant base modules outside `base/` and checks the new Lean files. It uses Bash, a user systemd session, taskset, Python 3.9+, g++ with C++20 and 128-bit integer support, and Lean 4.33.1 with built Mathlib at `FC=${FC:-$HOME/lean/formal-conjectures}`. No download is part of verification. Additional commands and the exact formalization boundary are in [CHECKS.md](CHECKS.md).

The proof uses ordinary mathematics, integer enumeration and rigorous interval enclosures. Lean checks the scalar norm argument, two product and edge estimates, deductions from local bounds, tabulated integer inequalities and the all-stage recursion. The graph and Gaussian representations, integral estimates, correspondence with the programs, and execution of the C++ computations remain outside the Lean kernel. No conjectural mathematical input remains. The result concerns the ordinary gasket and the specified ratios. It makes no claim for stage zero, unequal weights or other gluing rules.

The [prior-work review](PRIOR_WORK.md) found no earlier settlement of both finite-stage signs in general dimension. OpenAlex rate-limited the fresh reverse-list request, so the review uses the base screening of the 27 cited-by records, the unchanged count and independent citation sources. No priority claim is made.

