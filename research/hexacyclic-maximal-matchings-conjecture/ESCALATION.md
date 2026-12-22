# DONE

The minimum in Conjecture 3.1 fails at five hexagons. The graph-level
counterexample is kernel-checked. The all-length proof establishes the
linear maximum, the exact correction to the helical minimum, all equality
cases in the word model and both second distinct values. I see no
remaining case of the stated problem. The full all-length argument is
a paper proof with verified finite tables.

The single most useful step was writing the orientation changes as
insertions of the perimeter swap matrix. It lets one remove two switches
even when separated by arbitrarily many identical hexagons. For a harder
follow-up, determine whether the two-run words occupy the entire block
of lowest ranks immediately above the minimum, as in
[CONJECTURES.md](CONJECTURES.md). Compare the highest of these traces to
the lowest four-switch trace and to the lowest trace containing A.

## EXTENSION

**MEDIUM for a one-to-two-day attack.** Determine the maximal connected
range of positive matching weights containing $x=1$ on which Theorem 1,
including its equality classes and the length-five exception, holds
simultaneously at every length for $Z(F_w,x)$. More broadly, classify
the extremizers as the weight varies. The connected range is my preferred
target for this budget. A phase diagram on the whole positive axis would
be a larger project.

There is concrete evidence in both directions. Section 7 proves that
the range contains an open neighborhood of 1. The two checked histograms
give
```math
Z(F_{BBBCC},x)-Z(F_{BBBBB},x)=x^7(9-30x+8x^2).
```
Thus the range with these exact equality classes lies strictly between
the roots $(15\pm\sqrt{153})/8$. A different word may force a much
earlier transition. These are outer bounds, with no endpoint prediction.

1. Weight the local edge choices of `check/bounds.py` by their sizes.
   Compute the exact short-word polynomials, factoring out the lowest
   common power, then isolate the closest crossings on each side of 1.
2. Compute the seven families of comparison polynomials. Certify signs
   on rational subintervals by Bernstein coefficients or exact root
   isolation. A failed entrywise comparison need not be a crossing of
   traces. Retain the precise flanks causing each failure.
3. Extend only failing flanks and use the matrix-unit decomposition for
   long homogeneous intervals. Test periodic products for an asymptotic
   obstruction if the required flank lengths keep increasing. A matching
   endpoint witness and uniform sign certificates would settle the
   connected-range problem.

The finite method gives a starting interval without a new structural
idea. Closing a gap between sufficient entrywise conditions and a sharp
trace boundary is the main uncertainty.
