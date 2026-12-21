# Assessment

**DONE.** The printed conjecture is false, with exact graph certificates, a small Lean refutation and an infinite obstruction in [proof.md](proof.md). Even requiring distinct, consecutive slopes and a nonintegral total leaves the example $(4,8)+(1,3)$. The conclusion is stronger than a disagreement about the domain of an earlier formula.

**Best lead.** Separate the eccentricity of a vertex on a pentagon from the diameter. At $(3,6)$ the former is exactly 42 but the latter is 43. A construction following just one pair of pentagons can therefore miss the answer even when it gets the best possible pentagon-based distance.

The natural harder follow-up is to determine exactly which slopes and scales admit a diametral pair with an endpoint on a pentagon. The computations suggest a transition at $j=3i$. The evidence is still shallow in $i$. No unrestricted classification follows from the counterexamples.

## EXTENSION

**Question.** Find the exact diameter of every icosahedral Goldberg fullerene in terms of its indices, including the rounding effects and the location of the extremal pairs. Such a formula would decide which individual index decompositions are additive. Even a uniform proof of $D(i,j)=6j+2i-1$ in the entire cone $j\ge3i>0$ would settle a useful restricted version.

**LOW for a complete answer in one or two days on this machine.** The cone alone looks more accessible. All 46 certified cases fit the pentagon formula in [CONJECTURES.md](CONJECTURES.md), and all sampled cases with $j\ge3i$ attain that value globally. In the middle range the excess changes with scale. At $j=2i$ it runs through $0,0,1,2,2$ for $i=1,\ldots,5$. I see no reliable exact formula for that excess yet. The obstacle is proving uniform bounds on routes over the seams.

First steps for a longer attack

1. Use the same cell keys and save the positions of all farthest targets of each root orbit. Extend the survey near $3i$ and $2i$, with a streaming checker for the larger rows. Identify the coarse faces and local coordinates of all competing maxima.
2. Start with a pentagon source. Develop the belt and both caps into planar charts. Construct candidate upper bounds from specified routes in the honeycomb and match them with integer labels changing by at most one per edge. Check agreement or the one-step inequality at every cut. A matching lower label avoids any assumption that one development contains a shortest path.
3. In the large-slope cone, try to cover the possible source and target coordinates by finitely many regions with explicit paths of length at most $6j+2i-1$. Record the congruences of triangle centroids. Verify that each route stays inside its charts. Only after this step attempt to bound the excess near slope 2, where the interior extremizers matter.
