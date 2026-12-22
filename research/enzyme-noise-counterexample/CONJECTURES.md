# Open questions

## What if the mean law needs no tuning?

**Answered.** With a fixed reset and independently variable positive rate constants, a Michaelis–Menten mean for every choice of rates still does not force quadratic scaled randomness. A [four-state example and two graph tests](../robust-michaelis-menten-networks/README.md) settle this version. In that example the enzyme can bind and unbind repeatedly within a cycle. If every cycle has exactly one irreversible capture, as in the main example here, the answer is the opposite: a Michaelis–Menten mean for every choice of rates does force the quadratic form ([Section 6](../robust-michaelis-menten-networks/proof.md#6-more-concentration-powers-and-higher-moments)). So the tuning in this page's main example cannot be avoided.

## Which other curves are possible?

[Theorem 3](further-results.md#3-all-possible-numerators-with-equal-branch-means) describes all scaled curves for equal branch means, one common capture rate and no unbinding. With an exact Michaelis–Menten mean and fixed start law, what is the full class if capture rates differ between states, or if a bound enzyme can return to a free state before releasing product? The [reversible example](further-results.md#1-reversible-binding-and-internal-steps) shows that a quadratic need not suffice.

The full class of curves for the second question remains open here.
