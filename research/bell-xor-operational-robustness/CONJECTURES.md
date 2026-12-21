# Patterns and evidence

All claims needed for [the target](TARGET.md) have proofs. No open conjecture is used.

| Pattern | Status and evidence |
|---|---|
| At fixed $n$ there are only finitely many exponents for real A/B games. The level sets are effectively semialgebraic. | **Proved.** [Proof §2](proof.md#2-angular-rate-and-its-computation) gives one elimination with the game coefficients free, a finite list of monomial slopes and a test for each. |
| The radius has an asymptotic equivalent $c_f t^{\alpha_f}$, with positive rational exponent and algebraic $c_f$ for algebraic input. | **Proved.** The power follows by cancellation of two comparable terms. Semialgebraicity rules out oscillation of the rescaled radius, and elimination isolates its limit. |
| The square-root case and the singular cases are separated. | **Proved.** The optimized phase splits off a strictly positive loss curvature. A singular full Hessian gives a physical direction of at least fourth-order contact, hence $\alpha_f\le1/4$. See §2. |
| The worst operational error has the same order as the radius. Qubit strategies witness that order against arbitrary isometries. | **Proved.** [Proof §§3–4](proof.md#3-uniform-extraction-in-arbitrary-finite-dimension) uses a uniform gap on mixed bit strings, a common coherent junk state, concavity and an invariant inner product. |
| For 383 the largest small-loss Euclidean chord occurs at equal signed lifts, and $D_{383}/r_{383}\to1/4$. | **Proved.** [Proof §5](proof.md#5-orbit-383-in-the-original-physical-settings) separates the quartic and transverse terms and uses a local fourth-party unitary. [Exact checks](check_rates.py) verify both charts and the relative action phases. |
| The 14 other exact four-party Werner–Wolf orbits have exponent $1/2$. The metric and radius are invariant under original orbit symmetries. | **Proved.** [Proof §6](proof.md#6-application-to-the-remaining-exact-orbits-and-verification) uses the [inherited geometry](base/proof.md), replayed rank certificates and reversible local relabelings. |

**Scope limits.** We do not infer that every singular game has exponent $1/4$, or that $D_f/r_f$ converges for every game. The general comparison is two-sided up to constants. The leading operational constant was computed specifically for 383 in the stated normalization.
