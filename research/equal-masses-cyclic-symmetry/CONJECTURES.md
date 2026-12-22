# How few rings suffice?

A ring is one orbit of size $`k`$. In the questions below all bodies have unit mass. A body at the center, when allowed, counts separately.

## Three rings

**Conjecture.** Every Newtonian configuration of three rings has a mirror line, with or without a central body.

[Theorem 5](few-rings.md) proves this for sufficiently large $`k`$ and also excludes four rings there. The proof gives no explicit cutoff. The finite searches found no counterexample with three rings. They were incomplete and filtered out equal radii. At orders around 20 and above some angular forces are exponentially small, so a floating-point solution can look mirror-free when it is not. Such candidates need high precision before they count. [Four rings work](certificates.md) at orders 5 and 6 without a body at the center.

## Growth of the minimum

**Does the least number of rings for exact $`C_k`$ tend to infinity with $`k`$?** Consider first the case with no central body. The question also makes sense if one unit central body is allowed.

For any fixed number of rings, [Sections 1–2](few-rings.md#2-groups-on-the-logarithmic-radial-scale) show that rings with bounded differences in $`k\log r`$ become equally spaced in phase within each such group. The argument forcing the different groups to share a mirror works up to four rings. For larger numbers, several interactions of comparable size may compete. We cannot rule out a bounded number of rings.

The [counting argument](proof.md#8-multiplicity-and-a-lower-bound-on-rings) gives many shapes at large ring counts for fixed order. It does not give an exact count or the smallest possible size.

## Equal vortices

**At order 2, do all sufficiently large ring counts work for the logarithmic potential?** There is a [certified example](certificates.md) with seven rings. In the [analytic construction](vortices.md) the radial eigenvalue at frequency two is 1 instead of growing proportionally to the inner polygon size. The inverse estimate for higher orders therefore fails here.
