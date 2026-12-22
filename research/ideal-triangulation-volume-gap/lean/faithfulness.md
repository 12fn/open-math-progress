# Scope of the Lean proofs

**The volume gap theorem is not proved in Lean.** Lean covers two arithmetic parts only, described below. Neither file defines a knot, a triangulation or a hyperbolic manifold.

The files compile with Lean 4.33.1 and the built Mathlib dependencies of the formal-conjectures repository. `run.sh` first checks that the generated input agrees with `knots.tsv`, then runs both files and prints the axioms used. The kernel does the finite arithmetic with `decide +kernel`. The only axioms are `propext`, `Classical.choice` and `Quot.sound`.

## Gap.lean

This is a conditional proof of the 5δ/2 gap, the weaker of the two gaps in the paper proof. Quantities in this file are unscaled.

* `Model` states nonnegative signed deficits on m tetrahedra with sum mv − V, together with the hypotheses for a positive straightening if every deficit is less than v.
* `Positive` indexes tetrahedra and edges by Fin m. The k entries count incidences. X sums deviations in units of π/15. P sums positive deviations once per opposite pair. The field s gives the tangent slope. Total, angles and rigid encode the incidence total, the one-turn lower bound and the consequence of degree six.
* `incidences`, `charge` and `positiveGap` prove the multiplicity bounds, the charging inequality and the 5δ/2 counting argument in §1. `minimum` applies the 5δ/2 gap under a known upper bound. `Encloses` uses floors at scale 10¹². `instances` contains four specialisations, to 11n_167, 12n_24, 12a_225 and 11a_264, with a volume and upper bound hypothesis for each.

Straightening, the tangent bounds, the angle sums, the degree total and rigidity are assumed as fields of `Model` and `Positive`.

## Bounds.lean

Unlike Gap.lean, this file measures both v and V in units of 10⁻¹². A Row contains the predecessor p of the claimed lower bound, the integer z at the left endpoint of the open volume interval, and the upper bound u. The input check `link.py` reconstructs the 63 blocks of 44 ordered rows of `knots.tsv`, including the knot names in comments, and compares the entire generated part.

`test` checks integer inequalities that exclude all sizes through p. Either p times the upper endpoint for v is at most z, or p times the lower endpoint is at least z+1 and p times the upper endpoint is at most z+78,000,000,000. In the second case a competitor of size p has strictly positive deficit below 0.078. Smaller sizes are ruled out by the ordinary volume bound. `valid` takes the volume intervals, the upper bound and the 0.078 gap as **hypotheses**. It concludes the two bounds, and equality if the endpoints agree. `sound` and `batch` justify this for the generated kernel checks. For uniformity every row uses the 0.078 hypothesis. The separate weaker tests behind the method labels are proved on paper and checked in Python.

The straightening and rigidity arguments, the construction of the knot exteriors, the moves, the interval arithmetic, the finite search and the 0.078 theorem as a geometric statement are all outside Lean. So is the Python check of the input.
