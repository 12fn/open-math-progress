# Earlier work

Checked 22 December 2026.

## What was already known

* **The question.** Fowler, Pickup, Todorova, Borg and Sciriha ([J. Chem. Phys. 140, 054115, 2014](https://doi.org/10.1063/1.4863559)) developed the conduction criteria and described odd ipso omni-insulators as rare or nonexistent, with the question open. Their Table V covers chemical graphs through 16 vertices and has none of odd order. They also note that a smallest odd example has no pendant edge.
* **The conjecture we refute.** Gutman, Furtula, Farrugia and Sciriha ([Croat. Chem. Acta 89, 2016](https://doi.org/10.5562/cca2997)) conjecture that there are no NSSD molecular graphs with an odd number of vertices. They give 15 odd examples on 11 vertices whose degrees exceed three. Those were the starting point for our smaller graphs.
* **The question we answer.** Birkinshaw, Fowler, Goedgebeur and Jooken ([MATCH 93, 2025](https://doi.org/10.46793/match.93-2.379b), [arXiv:2409.13518](https://arxiv.org/abs/2409.13518)), Question 1. They also give odd examples outside the chemical class, including [House of Graphs 35457](https://houseofgraphs.org/graphs/35457) on 15 vertices. Their tables through 22 vertices count a different property, conduction-isomorphism.
* **Subdividing an edge.** Pavankumar Raickwade, *Graph operations preserving property (P)*, [arXiv:2612.24884](https://arxiv.org/abs/2612.24884), Theorem 3.1 (first posted 15 December 2026). It puts two new vertices on an edge. Its property (P) asks only for some real symmetric matrix with the given graph, so edges may carry any nonzero weights. The construction in its proof, applied twice with edge weights allowed, gives our four-vertex subdivision step: one application changes the sign of the edge, the second restores it. For unweighted graphs a single application does not preserve the property in general. On our 49-vertex graph it fails at each of the 61 edges. Transformation 4 of the 2016 paper is another special case of subdivision.
* **The unrestricted question.** connoranderson's [Lean proof](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-471969.lean) for [MathOverflow 471969](https://mathoverflow.net/questions/471969) certifies the 15-vertex example. Its maximum degree is six.
* **A neighbouring class.** [Abreu](https://zenodo.org/records/24184092) (13 November 2026) treats d-omni-conductors. The constructions there have even order.

## What we believe is new

The odd chemical examples, the four ranges of orders in the README, the exclusion of orders 17, 19 and 21, the bound of at least 14 vertices of degree three, and the factor 32 in the determinant. The factor 32 is a short consequence of standard facts about integer matrices.

## Where we looked

Citing papers through Semantic Scholar, then DataCite, Zenodo, OEIS, MathOverflow, GitHub, and several public boards of AI-produced mathematics. The citing papers were not all read in full, and we could not open the MathOverflow page itself.
