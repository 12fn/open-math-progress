# What the kernel checks

Run **bash check.sh** here with Lean 4.33.1 and Mathlib already built in the specified formal-conjectures environment. The script reads packages from FC, defaulting to `$HOME/lean/formal-conjectures`. **python3 mutate.py** builds a temporary copy with the second root row increased by one unit. The convolution check must fail. The checked theorem is **FreeTreeSign.sign_limit**. Its reported axioms are propext, Classical.choice and Quot.sound. The closed tests use decide +kernel.

This is a **conditional formalization** for the unrestricted unlabelled sign question. It does not formalize tree enumeration or the analytic theorem. It provides an independent, smaller sign certificate using just part of the numerator. It does not assert the narrow two-sided intervals of the main Python checker.

| Lean name | Interpretation in the paper |
|---|---|
| root, score | Square root of a ratio and the edge score \(f(i,j)=ABC_{ij}-ABS_{ij}\) on positive degrees. Natural subtraction in the numerator agrees there. |
| D, rad, w | Integer scale \(10^7\), scaled floor root, lower weight for \(1-f\) on the retained degrees. D here is a scale and differs from the derivative notation of §5. |
| sum1, total, all1 | Positive indices 1 through the argument inclusive. Integer sum, real sum and Boolean conjunction. |
| P k, R k i | \(P(\rho^k)\) and \(R_i(\rho^k)\) of §5. Only positive indices matter. |
| Critical | Nonnegativity, \(R_1(\rho^k)\ge x_0^k\) with **Lean** \(x_0=0.33832\) a lower bound from §9, \(P(\rho)=1\), the first four series terms as a lower bound, and the unrestricted multiset row recurrence of §6. The coefficients through order four are 1, 1, 2, 4 from the multiset product. |
| p, r | Proposed integer lower rows for P and R scaled by D. Values beyond exponent 7 are zero. Row r is needed only up to degree 10. The literal data are the certificate. |
| testP, testR, testW, testH | The initial lower bounds, convolution subsolutions, weight rounding and integer weighted sum comparison. The kernel checks the data directly, with no file or generator trusted. |
| P_lower, R_lower, radineq, wbound | Real inequalities following from those comparisons and the hypotheses. The degree induction in R_lower accounts for vanishing entries beyond exponent 7. |
| localMass, H_lower | \(H_{1-f}(\rho)\) restricted to \(2\le i\le10,\ 1\le j\le10\), all \(1\le h<i\). The lower subsolution drops \(h>7\). The result is strictly greater than 1.218. |
| hQ, hQ', hN in negative | \(0<Q\le1.218\) by §9, and \(\text{localMass}\le (1-\mu)Q\) by (6)–(7), nonnegative omitted terms and \(N_1=Q\). Here \(\mu=\mu_f\). |
| m n, z n i | Sample count and normalized score of sample \(i\) at order \(n\). Take \(m(n)=T_n\), and list each isomorphism class once. At zero use a single dummy observation. |
| freq, mse, concentration | Exact strict negative proportion and empirical mean squared distance to \(\mu\). The hypothesis that the latter goes to zero follows from the variance and mean in §4 by dividing variance and squared bias by \(n^2\). |
| freq_bounds, sign_limit | Each nonnegative observation contributes at least \(\mu^2\) error when \(\mu<0\). Squeezing gives the desired limit. |

The cases and bounds in the Critical structure, the Q and numerator comparisons and the convergence hypothesis are supplied by the paper, not asserted as new principles in Lean.
