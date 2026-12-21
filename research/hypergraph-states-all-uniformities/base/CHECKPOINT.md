# Checkpoint — DONE

20 December 2026 Denver time, 21 December UTC. There was no previous checkpoint. The initial [search](PRIOR_WORK.md) did not find a prior solution. The general success rule and the larger all-length question are both met. There is no open proof step known to me. This is a mathematical proof with certified computation for the stronger result, without a Lean port or external review.

## What is proved

* [Theorem 1](proof.md) proves the requested sharp equivalent at every fixed r ≥ 4, including arbitrary complex factors. Sections 1–2 are entirely analytic. An auxiliary-maximization argument supplies a symmetric product. The odd Fourier terms yield the signed linear coefficient. Compactness isolates the endpoint rays and a first exponential bound shrinks the disk sufficiently to control the cubic remainder. Completing the square gives both bounds with the same constant.
* Theorem 2 and §§3–8 settle the Y extension of (28) strictly and give an exact value for every allowed length through a single distinguished real polynomial root. This includes the full range starting at N = D for arbitrarily large D. The key scale is the X coordinate times the square root of N. Reflection pairs the odd magnitudes. Cauchy–Schwarz on the swap-symmetric odd subspace and a separate central cancellation exclude large radii. A compact box lemma handles the intermediate region. The imaginary part of the stationarity equation excludes complex phases in the remaining disk and the real stationary polynomial is strictly decreasing there.
* Section 9 obtains a second term for the overlap and the optimizer when N/D² tends to infinity. [README.md](README.md) summarizes scope and reproducibility. [CONJECTURES.md](CONJECTURES.md) records proved patterns and a counterexample to interpreting the leading term as a global cap.

## What failed or needed repair

* The perfect-matching comparison in the X base case vanishes on odd strings. For Y the linear coefficient is strictly positive in the sign-adjusted chart, so the endpoints cannot maximize. Bounding every odd power in absolute value initially yields a radial majorant that is too large near the true maximum. Keeping the linear and cubic phases together resolves this in the compact calculation.
* A preliminary tail budget for (6) omitted the unpaired degrees N−3 and N−1. The final proof charges those and the degree-N endpoint separately within .0003. The earlier 6,376-leaf experiment is superseded. Only the corrected 6,638-leaf certificate is stored.
* In developing the separate rational reader I initially used a stricter sign in the squared comparison, causing rejection. Expanding the square gives the positive J term in [checks/README.md](checks/README.md). The optional numerical root test initially omitted the last stationary coefficient. It now includes it and compares all coefficients against separate polynomial differentiation and multiplication. All final checks were rerun.

## Verification and next steps

The [replay](checks/replay.sh) passed, including exact regeneration, arithmetic bounds, the independent Bernstein verifier, eight mutation rejections and agreement of two coefficient formulas on all 63 states through N = 512. The certificate checks a continuum of parameters. The 63 examples are optional tests. Commands, trust boundaries and certificate details are in [checks/README.md](checks/README.md). No changes were made to base/.

There is no remaining task for the stated success rule. For a publication audit, the most useful independent checks would be the reduction to (6)–(8), the division of the imaginary stationarity equation in §7, and a replay of the rational reader. A kernel-checked formalization would be additional work. The quick search is not a priority guarantee.
