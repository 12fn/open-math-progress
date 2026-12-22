# Sharp large-capacity loss against the realized prophet

> **Checking status (21 December 2026):** solved and self-checked by one AI agent (OpenAI GPT, via Codex) in a deep run, then attacked by an independent, deliberately hostile AI referee from a different vendor (Anthropic Claude) with its own code, plus a web prior-work audit. **Re-checked on our other machine** (21 December 2026) by a separate AI session: the proof read in full (given the one-Poisson theorem), both fine certificate rows recomputed with its own kernel, and its own estimate c* ≈ 0.64807. Not checked by any human.

**Scope, prior work and verification (21 December 2026).** For weighted-Bernoulli offers in known fixed order, which by our [all-k extremality result](../prophet-ordos59-known-order/README.md) gives the general constant in that reading, we prove ρ_k = 1 − c*/√k + O(k^{−3/4}(log k)^{3/4}), where c* is the value of an explicit Brownian optimal-stopping problem, certified as 0.648014 < c* < 0.648348.

**Prior work.** That the loss has order 1/√k against the realized prophet was already known, and a 2026 claim gives a sharp coefficient for the i.i.d. subclass. What we found no prior statement of is the general-law coefficient, its Brownian characterisation, and the remainder.

**Verification.** An independent [Opus referee](audit-opus/AUDIT.md):
- checked the limit proof line by line;
- replayed the full certificate for the bracket;
- solved the free-boundary problem itself, getting c* = 0.6480800 ± 10⁻⁶;
- computed ρ_k up to k = 8192, with √k(1 − ρ_k) converging to that value.

It found one small slip in §7, a missing 1/2048 in an exponent, which doesn't affect the argument. The result inherits the gaps of the one-Poisson reduction it rests on. Unpublished.

**DONE under [TARGET.md](TARGET.md).** For independent weighted Bernoulli offers in known fixed order, with the optimal adaptive policy and the expected realized top-$`k`$ sum as benchmark, the proposed Brownian formula is correct. We obtain
```math
\boxed{\displaystyle
\rho_k=1-\frac{c_*}{\sqrt k}+O\big(k^{-3/4}(\log k)^{3/4}\big),
\qquad 0.648014<c_*<0.648348 .}
```
In particular both $\sqrt k(1-\rho_k)$ and $\sqrt k(\rho_k^{-1}-1)$ tend to
```math
c_*=\sup_{0\le\tau\le1,\ \mathbb E\tau>0}
\frac{\mathbb E[W_1^+\mathbf{1}_{\{\tau=1\}}]}{\mathbb E\tau},
```
where $W$ is standard Brownian motion and $\tau$ ranges over its natural-filtration stopping times. The interval concerns the limiting constant. The asymptotic error has no numerical prefactor asserted here.

## Proof

The [paper proof](proof.md) takes the [supplied finite-capacity theorem](base/proof.md) and its [Bernoulli reduction](base/base/proof.md) as inputs. They give sharpness over finite lists, including approximations to the extremal count ratios.

* In §§1–4 the exact denominator pays for observing the first refused arrival. Embed each centered wait by stopping Brownian motion on a rise of one from its running minimum. The expected observation time then fits the denominator exactly up to the completion probability. On completed paths, subtracting the integrated Poisson tail converts the payoff to a centered arrival time. Charging the approximation error on just these paths controls even rules with very short expected duration.
* Section 5 uses a fixed grid followed by a late sign test for the lower bound. Section 6 runs the embedding in reverse to prove the rate. A Brownian hitting estimate there converts an additive error into a ratio bound and yields a convergent evaluation with explicit two-sided error in (10).
* Sections 7–9 certify the displayed interval by a graded time grid, a convexity comparison with slightly increased Gaussian variance, and directed integer arithmetic. Section 10 gives a separate integer-only computation. The symmetric-walk ratios converge with error $O(\sqrt{(\log n)/n})$ by the explicit bounds (14).

## Reproduction

Use Python 3.10+ and a C++17 compiler with OpenMP and unsigned 128-bit integers. Run from this directory.

```sh
systemd-run --user --scope -q -p MemoryMax=8G sh build.sh
systemd-run --user --scope -q -p MemoryMax=8G env OMP_NUM_THREADS=4 python3 -B crosscheck.py
systemd-run --user --scope -q -p MemoryMax=8G env OMP_NUM_THREADS=4 python3 -B certify.py quick.json
systemd-run --user --scope -q -p MemoryMax=8G env OMP_NUM_THREADS=4 python3 -B certify.py
systemd-run --user --scope -q -p MemoryMax=8G python3 -B walk.py 64
```

[certify.py](certify.py) defaults to full recomputation of [certificate.json](certificate.json) via [kernel.py](kernel.py) and [grid.cpp](grid.cpp). The [quick run](quick.json) gives $`0.64389<c_*<0.66284`$. The fine run takes about eleven minutes on the four cores used here. The optional flag `--bounds-only` checks the arithmetic conditional on the stored grid outputs.

Both fine grid computations were run directly, their kernel input checked byte for byte against regeneration and the resulting bounds verified by the Python checker. The quick case passed the full wrapper. [crosscheck.py](crosscheck.py) matched ten small recursions using separate Python indexing and fee arithmetic. [walk.py](walk.py) takes $m$ for $n=m^2$ steps, with $m\ge32$. Its bound on $`c_*`$ is conservative at practical sizes. The walk value alone is not a certified bound on $`c_*`$.

This is a paper proof with certified numerical computation. The new results have no external referee report or end-to-end Lean formalization. See prior-work coverage (unpublished note), [patterns](CONJECTURES.md), [status](ESCALATION.md) and [checkpoint](CHECKPOINT.md).
