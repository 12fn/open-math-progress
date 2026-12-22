# Open questions and numerical patterns

The two main questions of this page are settled by [proof.md](proof.md). What follows is not proved.

## Numerical patterns

1. **Is 28 the smallest number of ring points with three ranges?** With 28 points, $`v=1`$ and $`g=0.734`$ there are exactly three separate ranges of stable heights ([additions.md](additions.md), section 2). A high-precision scan over all indivisible stars with at most 27 points found none with three ranges. The root finding in that scan is not certified, so this is evidence and not a proof.

2. **Stars with an odd number of points and a centre bar without force, exactly at the critical height.** For even $`n`$ the star moves if $`v/n`$ is below $`0.244849\ldots`$ and is rigid if it is above. For odd $`n\le61`$ interval arithmetic gives a definite answer for each star, with the change between $`12/49`$ and $`13/53`$. We expect a similar rule for all odd $`n`$, and we have no proof. We also cannot exclude an odd star at which the fourth-order term vanishes.

## Open questions

3. **Stars with a centre member under force, at the heights where $`P(K)=0`$.** Where $`P(K)<0`$ such a star has a finite motion, and where $`P(K)>0`$ it is locally rigid ([additions.md](additions.md), section 3). At most four heights remain for each star and offset: the ends of the gaps and isolated excluded heights. There the second-order form has a zero direction, and terms of higher order decide. We do not know the answer.

4. **A centre cable or centre strut without force.** The rigidity at the critical height in [additions.md](additions.md) is proved for a bar between the centres. A member that resists only one direction is not covered.

5. **More than two members between the rings at each point.** The force pattern is then in general no longer unique up to one factor, and the argument used here does not apply.

6. **How much tension a real star can carry.** The results hold for a small enough prestress. How large it may be, close to an end of a stable range, depends on the stiffness of the members and is not treated here.
