# DONE

**Update.** The order-13 question below has since been settled: 58 is attained ([square-alignment-mark-13](../square-alignment-mark-13/README.md)).

All five improvements are certified. Three primary optima are also certified over all marks. A separate construction reaches the correct order of the positive second term even with transpose symmetry.

The natural harder question is whether a single grid reaches 58 at order 13 or 95 at order 17. The numerical width is as small as possible for an unresolved integer optimum, but I would not infer an easy final step. The verified mixtures rule out every upper proof that only bounds one fixed weighted average over the whole set of marks.

My best lead is conditional bounds at 13. Any extremizer at 58 must have both horizontal and vertical unit distances exactly 58, by the calculation in [the proof](proof.md#necessary-unit-shift-values-at-the-open-endpoints). These are the total counts of horizontal and vertical runs of ones. Branch on how these counts are distributed among the outer rows and columns, starting with the four border strings. Fixing local pixels permits different quadratic certificates in different cases, which a mixture across cases cannot rule out. A complete verification would require a checkable covering of the cases, plus a witness or a conditional exclusion for every necessary branch. I have no such exhaustion or reliable estimate of its cost.
