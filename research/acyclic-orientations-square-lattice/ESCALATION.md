# DONE

The strict square-grid conjecture is fully settled. The elementary proof
already gives a uniform gap in finite free rectangles and Lean checks it
through the limits. The larger computation improves the numerical bound.

The most useful idea is to record forward counts on faces. Restricting to
a smaller rectangle can introduce many sources, yet the face record still
has a representative with a single prescribed source there. This lets us
divide a long strip's growth exponent by its number of faces across.

The natural harder question is whether the upper endpoint in Chang and
Shrock (5.10) can be justified. I would first try to bound the number of
ways to extend a strip's face record by one column, averaged over the
records admissible on a wider strip. The present proof simply multiplies
the separate strip counts. It loses all compatibility across their shared
edge lines. I have no proof that the adjacent-width ratios used in the
paper bound this extension cost, or that the stated decimal is valid.
