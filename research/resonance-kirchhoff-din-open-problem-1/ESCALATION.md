# DONE

The three-arm question has a closed scalar formula and an all-length proof. The pair-sum version passed Lean. The six-state extension covers general cell trees. The large-size maximum and the four-ring disproof of the proposed minimum are separate results. The status here refers to the three-arm question. The onset of the maximum theorem and the true minimizing family remain undetermined.

**Single best lead.** Each trivalent cell contributes a cost governed by the product of three incident matching ratios. The leading cubic sum in the suppressed cell tree forces one dominant junction for maximizers. Its sharp stability and the lower-order estimates are in [maximum.md](maximum.md).

**Natural harder follow-up.** Determine the exact maximum at every size, including all ties. Try replacing the compactness step in §3 with explicit stability bounds, then compare finite differences in (3) using the scaled conductances in §5. The eventual theorem alone gives no justified cutoff for a finite search.

## EXTENSION

**General question.** Determine the asymptotically sharp *minimum and maximum* of the Pauling-weighted Kirchhoff index at fixed number of hexagons over all catacondensed benzenoids, and characterize the asymptotically extremizing structures. The corresponding problem on abstract cell trees should be distinguished from that on the planar lattice. The maximum side is substantially resolved here. The minimum side is the greater opportunity.

**Rating — MEDIUM for a 1–2 day attack.** The question now has a linear arithmetic cost evaluator and rigorous structural bounds on one side. The lower extreme is hard because compact branching shortens routes while it can suppress individual bond probabilities. I would expect useful bounds or a structural exclusion in that time. A sharp constant and classification on both domains are less certain.

**Evidence.** The exact four-ring values in [proof.md §4](proof.md) refute the straight-chain minimum and distinguish two different turn patterns with the same matching count. The eventual maximum has order $h^5$ from a central bottleneck. The 53 positive star triples and 70 balancing comparisons in [CONJECTURES.md](CONJECTURES.md) supply evidence on that restricted shape. I have no large-size minimizing conjecture.

**First steps.**

1. Generate cell trees with labeled fusion positions, separately filtering for nonoverlap in the hexagonal lattice. Use [general.py](general.py) for exact screening and [check.py](check.py)'s independent graph method on small extremizers.
2. Lower-bound the pair energy by squared net loads across disjoint cuts of bounded total conductance along the cell path. Sum those loads using component sizes. Compare against the tree distance sum and sharpen at very small Pauling probabilities.
3. Construct candidate compact trees with frequent turns to bound incoming matching ratios. Check the embedding cost explicitly. Use the voltage or flow argument of [maximum.md](maximum.md) to control the upper bound, then compare it to the cut bound before attempting a classification.
