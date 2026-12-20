# DONE

The requested value is settled. My confidence is high because the upper bound and a matching packing have a complete proof, an exact arithmetic replay and a Lean proof for the vertex formulation. No further optimization run is needed.

**Best lead for reuse.** Normalize an affine separator by the three triangle vertex levels, then interpolate regular polygons between adjacent reference orientations. A piecewise affine comparison function can make the two individual cost bounds meet at the same separator. The weights in §6 of [proof.md](proof.md) let different vertices contribute to the same bound without solving for the switching angle.

**Harder follow-up.** Determine the exact maximum \(s_1+s_2+s_3\) for three independently sized regular pentagons in the same triangle with pairwise disjoint interiors. The new issue is that each piece has to satisfy two pairwise separation constraints with one common translation. A natural first step would be to retain the three nonnegative translation margins of each pentagon in a joint linear program at fixed directions.
