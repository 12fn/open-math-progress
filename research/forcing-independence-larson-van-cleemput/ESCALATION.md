# DONE

Conjecture 7.1 is fully settled. A direct proof and a Lean proof refute it. They also give the sharp order bound at each independence number for unrestricted graphs. The only outstanding uncertainty for the requested result is bibliographic priority.

**Best lead.** Take a minimal independent set S contained in no maximum set. Each x in S has at least four neighbors private to x within S. To force four, minimize the number of neighbors of x in a maximum set extending S minus x, then exchange each such neighbor separately. This yields the stronger bound n ≥ 2α + 3|S| − 2.

**Harder follow-up.** For each k ≥ 4, determine the minimum order of a *connected* counterexample with independence number k, taking infinity if none exists. The disjoint edges used to attain the unrestricted threshold break connectivity. The place to start is equality in the private-neighbor count. At n = 2k + 4 it forces |S| = 2 and leaves no uncounted vertices in the four groups in §2 of [proof.md](proof.md).
