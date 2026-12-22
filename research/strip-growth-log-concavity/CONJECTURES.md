# Patterns and evidence

All strip patterns that the evidence supported and that this work used are now theorems or have explicit counterexamples. No new conjecture is needed for the result.

| Pattern | Status and evidence |
|---|---|
| The one-source ratios decrease to the growth rate per vertex | **Proved.** Chang and Shrock's [Table V](https://arxiv.org/abs/1810.07357) and our earlier [certified ratios](../archimedean-lattice-orientation-bounds/proof.md) through width 10 gave the initial evidence. See [the direct proof](one-source.md) and [proof.md](proof.md) §§1–4. |
| The finite one-source inequality holds before taking length limits | **Proved.** Equality for lengths 1 and 2, strict for every longer length. The perimeter cycles give a quantitative gap. |
| The logarithm has nonpositive higher subset coefficients for the wired graph, with a negative contribution from every negative-weight connected piece | **Proved** under the hypotheses of [proof.md](proof.md) Theorem 2. The packing identity was also tested on 1120 subset and parameter combinations, including nonplanar and parallel-edge examples. |
| On the square strip the sign throughout $`x\ge1,y\ge0`$ is determined by $`1-(x-1)(y-1)`$ | **Proved** by Theorem 1. This includes forests, connected spanning subgraphs, all acyclic orientations and trees. Strict reversal at $`(3,2)`$ refutes a positive sign at all points. |
| Finite rectangular mixed differences give a second improvement to the adjacent-ratio upper bound | **Proved** in [proof.md](proof.md) §5. The improvement is strict at $`n\ge2`$ and checked numerically for $`n=9`$ at the one-source point. |
| Arbitrary missing edges obey log-submodularity of $`N`$ under addition | **Refuted.** The two diagonals of $`C_4`$ give $`16<18`$. |
| The ratio $`R`$ in Chang and Shrock's (4.46) itself decreases with the width | **Open.** They observed it for widths 2 to 7. The referee's [data](audit-opus/rates10.log) agree through width 9. We have no proof. |

One-source log-concavity on arbitrary products $`P_w\square H`$ and the sign outside the proved parameter range are possible research questions. We have no general assertion for either. Other boundary conditions are not treated here.
