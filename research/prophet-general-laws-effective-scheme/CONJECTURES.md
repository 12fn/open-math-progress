# Patterns and evidence

## Proved in this session

* **Uniform shortening.** Low-value removal followed by grouping the first positives gives an additive $`3\epsilon/8`$ at length $`1+\lfloor16(k+m)/\epsilon\rfloor`$, where $`m`$ is the least integer with $`2^{-m}\le\epsilon/8`$. [§2](proof.md#2-a-uniform-reduction-of-length) proves it for arbitrary laws. All 60 exact shortening tests passed.
* **One terminal prize and threshold support.** At every fixed horizon a single limiting prize and rows with at most $`k`$ values give an exact compact formula. The earlier online values at the start are preserved for every capacity. See (5)–(9), the [integral formalization](lean/Terminal.lean) and the 336 tests of capping and projection.
* **Nonattainment.** The infimum is one when $`h\le k`$, equals $`k/(k+1)`$ at $`h=k+1`$, and is unattained by finite lists at every $`h>k`$ and in the unrestricted problem. The strict argument is in [§4](proof.md#attainment-and-boundary-cases). The tests check strictness of (5) when more than $`k`$ positions can pay.
* **Monotonicity under coordinatewise increases of cumulative probabilities.** All row prices and the limiting prophet benchmark increase weakly. [§5](proof.md#5-a-terminating-algorithm-with-rational-witnesses) and [Grid.lean](lean/Grid.lean) give the one-sided approximation. Eight small grids were checked against direct history calculations.
* **Equality with weighted Bernoulli infima for $`k\le3`$.** [§4](proof.md#comparison-with-the-special-cases) recovers this from the row formula and the splitting argument of [the supplied three-choice proof](base/base/proof.md). Independent finite checks covered 1,065 arrays. The comparison allows the length to grow.

## Open beyond the target

**Could equality with the weighted Bernoulli infima hold for all capacities?** The evidence here is the exact low-capacity comparison. The present proof does not provide evidence of equality or strict separation at four or higher. The [base conjectures](base/CONJECTURES.md) about Poisson counts concern the weighted Bernoulli problem. They are not inputs.

## Failed reductions

* **General independent price splitting is false as a preservation rule.** A reachable continuation at four places gives marginal $3/8$ after splitting instead of $1/4$. See §4 and the exact negative control in [verify.py](verify.py). A different reduction could still prove equality of the infima.
* **Block maxima are unsuitable for the online inequality.** For a sure 1 followed by a fair trial at 2, one slot earns 1 online, while a single offer equal to the maximum earns $3/2$. Only the first positive is passed through.
* **Discarding all cutoff ties can destroy the benchmark.** A constant list at the threshold gives zero afterwards. Independent thinning fixes the expected count.
