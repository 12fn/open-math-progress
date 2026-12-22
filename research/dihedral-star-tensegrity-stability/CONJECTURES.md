# Open questions

We put forward no conjecture. For the star without a member between the centres, the test of prestress stability is settled at every height by [proof.md](proof.md). These questions stay open as far as we know.

1. **At the critical height.** At $`h=h_*>0`$ the tension does not resist one kind of motion. Is the star still rigid there, because of effects of higher order? **Answered since:** it is not rigid. It has a finite motion there, see the [later page](../tensegrity-star-height-ranges/README.md).

2. **The star with a member between the centres.** The referee's criterion in [audit-opus/EXTENSION.md](audit-opus/EXTENSION.md), which has since been derived again, says that for a fixed distance of the centres from their rings a tall enough star is prestress stable. It does not say that there is a single critical height, and numerically there is not always one. Take $`n=4`$, $`v=1`$, radius 1, and both centres 0.21 inside their rings, so that the height must exceed 0.42. A floating-point computation with the full structure finds it stable at heights 0.422 and 0.44, unstable at 0.46, 0.5 and 0.6, and stable again at 0.61, 0.7 and 2. **Answered since:** at most three ranges, and at most two with inward offsets. The [later page](../tensegrity-star-height-ranges/README.md) gives the exact test.

3. **More than two members between the rings at each point.** If each ring point has several struts or cables to the other ring, the tensions are in general no longer fixed up to one factor. The argument for failure below the critical height then breaks down, because another choice of tensions might work. What is the exact condition there?

4. **How much tension a real star can carry.** Above $`h_*`$ a small enough tension gives a positive tangent stiffness for elastic members. How large may it be when the star is only slightly taller than $`h_*`$?
