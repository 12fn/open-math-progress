# Patterns and evidence

## Proved

* For arbitrary STS and orderings the six distance sums at the first
  excluded length are $-12(t-1),-2(t-1),-18t,-8t-4,-6t-6,-14t-16$
  in order of increasing admissible residue modulo 18. Section 1
  derives them. Lean proves strict negativity without sampling.
* The supplied starter pattern attains the bound at every $18t+7$,
  $t\ge2$. Section 2 and `Cyclic.exact_progression` prove it.
* A permutation of coordinates with bounded changes gives the
  residue-dependent lower bounds in [README.md](README.md).
  The other exact progressions are $18t+3$ and, for odd $t$,
  $18t+13$, always with $t\ge2$. Section 3 and Lean prove these.
* The liminf and limsup both equal $5/18$. This holds even when
  restricting the lower-bound constructions to systems invariant
  under translating the natural ordering. The lower witnesses in
  the paper are all of that form.
* The endpoint position pairs have four affine templates with two
  single pairs per template for $s\ge4$. The appendix and
  `Cyclic.endpoints` verify them for all parameters. They implement
  the classical existence result. No novelty in Skolem sequences
  is claimed.

## Open here

Exact values in the unmatched rows of the finite table remain open
in this work. Searching a restricted set of cyclic constructions gives
no evidence of impossibility for arbitrary systems, so no conjecture
of equality or strictness is asserted there. No conjecture is used
in the proofs.
