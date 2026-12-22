# Open questions

## What if the mean law needs no tuning?

Fix a finite reaction graph, a single reset state after every product and a single substrate species. Each capture rate is an independent positive constant times $`x`$. All other rates are independent positive constants. Assume eventual release from every reachable state.

Suppose that **for every choice of those constants** the mean is $`A+B/x`$ for some positive $`A,B`$ depending on the constants. Must $`(1+Ax/B)^2 r`$ then be quadratic in $`x`$ for every such choice? The [main construction](proof.md) needs equal branch means. The [four-state substitutions](parallel.md) either use stationary weights tied to the rates or tune the rates for a specified start. They do not settle this version.

## Which other curves are possible?

[Theorem 3](further-results.md#3-all-possible-numerators-with-equal-branch-means) describes all scaled curves for equal branch means, one common capture rate and no unbinding. With an exact Michaelis–Menten mean and fixed start law, what is the full class if capture rates differ between states, or if a bound enzyme can return to a free state before releasing product? The [reversible example](further-results.md#1-reversible-binding-and-internal-steps) shows that a quadratic need not suffice.

These are questions. No numerical conjecture is needed for the counterexample.
