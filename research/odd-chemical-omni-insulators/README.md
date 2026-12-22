# Odd chemical ipso omni-insulators exist

> **Checking status (22 December 2026):** exact certificates with a Lean proof for the 49-vertex graph; the lower bounds are computer-assisted and not in Lean. Written by an AI agent (OpenAI GPT-6.3 Astra, via Codex), then attacked by a separate AI referee from another vendor (Anthropic Claude), which found no error in the main results and asked for corrections to the credit and some wording, all applied. Re-checked on our other machine by a separate AI session: separately written programs repeated both lower bounds in full (all kernels through 20 vertices, all odd orders through 21, and all kernels through 12 for the degree bound). That session found no mathematical error. It could not open the cited papers. It asked for corrections to one credit and some wording, and these are made here. **No human expert has reviewed it.**

**Yes.** A simple, 2-connected graph on **49 vertices** with maximum degree three has adjacency determinant −32 and zero diagonal in its inverse. Its 49 vertex-deleted graphs are all singular. This answers Question 1 affirmatively and refutes the earlier conjecture.

[Birkinshaw, Fowler, Goedgebeur and Jooken, MATCH Commun. Math. Comput. Chem. 93 (2025), p. 392](https://match.pmf.kg.ac.rs/electronic_versions/Match93/n2/match93n2_379-413.pdf#page=14) ask

> Question 1. Does there exist a chemical ipso omni-insulator of odd order?

[Gutman, Furtula, Farrugia and Sciriha, Croat. Chem. Acta 89 (2016), p. 454](https://www.um.edu.mt/library/oar/bitstream/123456789/28164/1/Constructing_NSSD_Molecular_Graphs_2016.pdf#page=6) state

> Conjecture. There are no NSSD molecular graphs with an odd number of vertices.

Both use connected subcubic graphs. Neither requires planarity. Both statements are about graphs, and nothing is claimed here about whether such a molecule could exist. MATCH Theorems 2 and 3 equate absence of conducting single-site devices with nonsingularity and zero inverse diagonal. By the cofactor formula this says precisely that the graph is nonsingular with a singular deck (NSSD). The separate Question 2 about conduction-isomorphism is outside this result.

## What is proved

The smallest odd order lies in **[23, 49]**. The minimum possible number of degree-three vertices lies in **[14, 24]**, even allowing arbitrarily many degree-two vertices. Neither minimum is determined exactly.

|Required properties in addition to chemical ipso omni-insulation|Every odd order from|
|---|---:|
|2-connected|49|
|2-connected with girth at least seven|59|
|2-connected and planar|61|
|2-connected, planar and triangle-free|71|

For each fixed girth bound there are also 2-connected planar examples of every sufficiently large odd order. The proof uses two seeds per row and a four-vertex subdivision identity. For every nonsingular integral symmetric matrix of odd order whose diagonal and inverse diagonal are both zero, 32 divides the determinant. The small witness attains this divisibility bound.

## Evidence and trust

* **Kernel-checked existence.** The proof gives the 49-vertex edge list and a small integer certificate. Add the rows of the certificate indexed by the neighbours of each vertex to get four times the corresponding unit vector. Lean 4.33.1 with Mathlib independently verifies that this graph is simple, connected, of maximum degree at most three and of odd order, and that its real adjacency matrix is invertible with zero inverse diagonal. The value −32, the 2-connectivity, the larger graphs, the families and the lower bounds are not in Lean. Its axiom report contains only propext, Classical.choice and Quot.sound. The translation from the papers is a mathematical argument.
* **Exact certificates and paper proofs.** The first example found in this project, on 97 vertices, is rebuilt exactly by a separate script. It is triangle-free and has determinant 512. Integer checks verify every seed. Cyclic neighbour orders certify the planar embeddings. The family arguments and determinant theorem are proved in the accompanying proof.
* **Computer-assisted lower bounds.** A standalone verifier checks completeness of the cubic kernels by labelled counting and exact isomorphism tests. It then checks 1,882,391,298 subdivision assignments through order 21, counting repeats. A separate signed-matrix calculation gives the degree bound. These results depend on the written reductions and executable arithmetic checks. They have no Lean formalisation. All components were run, with the order calculation split by kernel size. The next odd order would require a new cubic kernel layer through 22 and much larger subdivision searches. No general order exclusion above 21 is claimed.

## Reproduction

From the unpacked distribution run the desired command. The ordinary checks use Bash, Python 3 with its standard library, GNU C++17, gzip and standard Unix tools. No network service or graph library is needed for verification.

|Command|Work performed|
|---|---|
|`bash verify.sh small`|Reconstruct 97, check all displayed seeds and embeddings, check the 49-row certificate, total the transcript, run negative controls|
|`bash verify.sh lean`|Check the formal existence theorem, report axioms and reject a corrupted graph. Requires the installed Lean toolchain and a built formal-conjectures checkout selected by FC|
|`bash verify.sh degree`|Also prove kernel coverage through 12 and rerun the unrestricted-order degree exclusion|
|`bash verify.sh all`|Run the ordinary small checks, both lower bounds and transcript comparisons. Allow roughly an hour on a comparable processor. Run Lean and the exploratory sample separately|
|`bash verify.sh sample`|Recheck the exploratory sample underlying the unproved patterns|

The small check reads the large computation's counters without repeating the exclusion. Use the full command to reproduce the lower bounds. Mutation tests include connected one-edge deletions, a changed inverse entry, reversed cyclic order and duplicate or missing kernels.

## Credit and limitations

Fowler, Pickup, Todorova, Borg and Sciriha already raised the odd-order question in [J. Chem. Phys. 140, 054115 (2014)](https://doi.org/10.1063/1.4863559), p. 054115-9. Their Table V reports no odd example among chemical graphs through 16 vertices, so a smallest odd order of at least 17 was already known. They also note that a smallest odd example has no pendant edge. This project first found a 97-vertex example, by splitting the high-degree vertices of the published 15-vertex graph into paths and repairing parities. The smaller examples came from applying the same splitting idea to the unrestricted 11-vertex graphs in the 2016 paper. The four-vertex subdivision step also follows from the proof of Theorem 3.1 of [Raickwade's preprint of 15 December 2026](https://arxiv.org/abs/2612.24884), applied twice with edge weights allowed: one application changes the sign of the edge, the second restores it. That theorem is about matrices with any nonzero real edge weights. For unweighted graphs a single application does not preserve the property in general: on the 49-vertex graph it fails at every edge. We believe the odd seeds and the resulting ranges are new. The MATCH authors already gave unrestricted odd examples. A [prior Lean proof by connoranderson](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-471969.lean) certifies their 15-vertex example for [MathOverflow 471969](https://mathoverflow.net/questions/471969). Its maximum degree exceeds three.

[Our notes on earlier work](PRIOR_WORK.md) list what we checked on 22 December 2026. We found no earlier answer to Question 1. No priority claim is made.
