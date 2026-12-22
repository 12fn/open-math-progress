# Lean 4.33.1 with Mathlib

Run at the project root with the prebuilt Mathlib environment. Set `FC` to the directory of that environment if your installation uses a different location from the runner default.

~~~sh
sh lean/run.sh
~~~

The wrapper uses the [supplied runner](../base/base/lean/run.sh) with a version check. [The run log](../certificates/lean.log) lists only propext, Classical.choice and Quot.sound.

* [Projection.lean](Projection.lean) checks the finite linear algebra argument of [§6](../proof.md#6-a-shorter-scalar-recurrence-via-rational-functions). The theorem Projection.boxProjection takes a coefficient array over a characteristic-zero field and a representation of the required derivative coefficients by linear functionals on a box of numerator coefficients. With the specified size it derives dependence, isolates a minimum multi-index by falling-factorial vanishing, proves the surviving coefficient polynomials are nontrivial, and concludes the recurrence at every nonnegative index. The construction of that representation from a rational series and its degree bound are on paper.
* [Lift.lean](Lift.lean) checks the factor $`2^j j!`$ identities and triangular exactness. IntegerLift.recover applies to an additive group of coefficient vectors. Given a solution to the layer equations, a map acting as an adjugate on the constant term and division inverting determinant multiplication on its image, each computed numerator equals the determinant times the true layer. It follows that the computed layers equal the true ones. This does not construct the numeric inverse or prove by itself that a polynomial recurrence holds.

The signed matching interpretation, rational series, finite compilation, quantitative rank argument, complexity analysis and program correctness are outside these formal statements. The [base Lean notes](../base/lean/README.md) describe earlier conditional checks for the matching algebra.
