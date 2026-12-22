# Scope of the Lean proof

The namespace is `AK`. Run `bash verify.sh` from the page folder. The Lean step uses the toolchain specified in the formal-conjectures checkout named by `FC` and its built Mathlib. The files were tested with Lean 4.33.1. The script rebuilds in a temporary directory and checks the seven axiom lists against `propext`, `Classical.choice` and `Quot.sound`.

| Paper or proof notation | Lean |
|---|---|
| Normalized $`P,Q`$ of proof §1 | `Law.p`, `Law.q` in Local.lean. The two `HasDerivAt` fields certify their derivatives. |
| Eq. (1.2) | `P` with the printed decimal strings encoded by integer division in the reals |
| Eqs. (2.5)–(2.11) | `E` with $`b_i/2`$ and $`c_i`$ entered directly |
| Eq. (1.3), $`x_j`$ | `X m j` |
| $`x_j^{1/6}`$ | `t m j`, with sixth power proved in `tpow` |
| $`f(t)=t\Phi (t^6)`$ and true scaled primitive | `Law.f`, `exactF` (the actual interval integral of `weight`) |
| $`N,R,H`$ | `Law.n`, `Law.r`, `Law.H` with the derivative of $`N`$ passed to the last one. `dnLaw` produces the derivative proof used in `rd`. |
| $`U`$, percentage in scaled variables | `ratio`, `err` in Mean.lean |
| Eq. (2.12) relative to the exact integral, extended to §4 | `error L m lens source` in Distance.lean, evaluated at lens zero for luminosity |

The reduction from physical distances to the dimensionless definition is on paper in proof §2. In particular for $`m=1`$ the error definition uses the exact value zero directly. For $`m<1`$ both endpoints are scaled, and the lower argument of the ratio is the source. The normalization cancels the common factor 2. No unspecified function serving as a numerical oracle enters the formalization.

`exactMono` proves the derivative sign consequence for the exact coefficients by polynomial normalization. `middle` applies Cauchy's mean value theorem to the two primitives. `sandwich`, `adjacent` and `shift` compare successive secants and allow both endpoints to move. `over` proves overestimation. `exact_bounds` proves the strict inequalities of proof §3. `sharp` proves the punctured limit of the absolute error as one scaled endpoint tends to the other, for either law. The quotient is invariant under reversing both differences.

`exact_redshift`, `exact_lens` and `exact_density` give strict inequalities in physical parameters. `printed_reverse` proves reversal within the window $`1\le x\le 11/10`$. `printed_redshift` and `printed_density` specialize it to the explicit short-interval witnesses in proof §3. The Lean checks use algebra and calculus. The small natural-number nonzero goals use ordinary decide. There is no large finite enumeration in Lean.

The lens tolerances, both rounding repairs, the numerical enclosures at $`m=0.3`$, other coefficient choices, extrema and rounding classifications, the all-orders extension and the rounded density shape theorem are covered by the paper proof and where applicable the separate rational verifier. They are outside the formal statement. The seven axiom reports at the end of Distance.lean are the audit for the formal results.

The five-digit construction and the historical comparisons are also outside Lean.
