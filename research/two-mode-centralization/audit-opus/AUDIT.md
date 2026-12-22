SOUND WITH FIXES

*This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here.*

*Notes in square brackets were added later. The draft files RESULT.md and EXTENSION.md are now merged into [README.md](../README.md) and [proof.md](../proof.md), with the same numbers for Theorems 1 to 3 and Propositions 4 and 5.*

# Referee report: eigenvector centralization at part sizes (3,7)

The counterexample is correct. $`H`$ is the tree defined in the paper, and $`T`$ beats it, 4.17652190 to 4.12527510, for the unit Euclidean Perron vector summed over all ten vertices. The mathematics in proof.md and the Lean needs no change. The required fixes concern how the conjecture is read, a missing earlier source, statements that are now out of date, and internal wording.

## What I checked

* **Definition of H.** Definition 2 joins the root to all of $`P_1`$ and gives each $`P_1`$ vertex degree $`1+\lfloor(n_0-1)/n_1\rfloor`$ or $`1+\lceil(n_0-1)/n_1\rceil`$. At (3,7) this is exactly the graph used, up to isomorphism. There is no restriction on $`n_0`$ against $`n_1`$.
* **Quotation and links.** The quotation is accurate. Both page links are right.
* **Numbers.** A separate eigensolver and separate exact interval code reproduce all twelve table entries. I checked the arithmetic of proof.md by hand and found no error.
* **Author's checks.** `verify.sh` passes, and every corrupted certificate is rejected. It needs Lean on PATH.
* **Lean.** The statement is faithful. It fixes the root and quantifies over connected graphs on ten vertices with parts 3 and 7, so what it refutes follows from the conjecture. There is no `sorry`, `admit`, added axiom or `native_decide`. The four theorems use only `propext`, `Classical.choice` and `Quot.sound`. The theorem `largest` compares with real eigenvalues only. That is enough for a symmetric matrix, and the paper proof covers the rest.
* **Pronouns.** No guessed pronouns found.

## Could the conjecture be true under another reading?

| Reading | Result at (3,7) | Is the general conjecture false? |
|---|---|---|
| Unit Euclidean, maximum or sum, over all vertices or the first part | $`T`$ wins in all six | yes |
| Each part scaled separately (Euclidean, maximum or sum) | $`T`$ wins | yes |
| Unit vector multiplied by $`\sqrt\lambda`$ | **$`H`$ wins**, 6.78470 to 6.60275 | yes, by a different graph (Proposition 4 of EXTENSION.md) |
| Unit vector multiplied by $`\lambda`$ | **$`H`$ wins**, 11.15856 to 10.43842 | yes, same proposition |
| Disconnected graphs allowed, vector zero off one component | false trivially | yes, for every $`n_0\ge2`$ |

The intended reading is well supported. [Borgatti and Everett (1997)](https://www.bebr.ufl.edu/sites/default/files/Borgatti%20and%20Everett%20-%201997%20-%20Network%20analysis%20of%202-mode%20data.pdf), pp. 256–257, use eigenvectors of unit Euclidean norm and maximize over connected bipartite graphs. The conjecture's own authors use connected graphs in their eccentricity paper.

## Smallest failure

I enumerated every connected bipartite graph at small sizes, with the root on either side, in double precision.

* In the Euclidean all-vertex score, $`H`$ is optimal at every size with at most ten vertices except (3,7). There $`T`$ is the true maximizer. **The author's example is the unique smallest one.** [This is numerical evidence, as stated above the list.]
* In the maximum and sum scores over all vertices, nine vertices suffice, at (2,7) and (3,6).
* For scores over the first part, the smallest failure is again (3,7).

The winners at larger sizes are listed in EXTENSION.md.

## Required fixes

The report gave exact replacement texts for each point. [They are left out here. All are applied, some with the later corrections of the second referee.]

**1. RESULT.md, normalization and connectedness.** Say that the display in the source states neither a normalization nor connectedness, that both choices follow Borgatti and Everett (1997), and that the version with disconnected graphs fails trivially.

**2. RESULT.md, limits.** Say that the ten-vertex example depends on the scale, that $`H`$ wins at (3,7) after multiplying by $`\sqrt\lambda`$ or $`\lambda`$, and what is numerical and what is proved about other sizes.

**3. RESULT.md, credit.** Name Borgatti and Everett (1997) as the origin of the idea, say that the 2004 paper could not be read, and replace internal wording about where the example came from.

**4. RESULT.md, reproduction.** State the software needed in place of internal wording.

**5. PRIOR_WORK.md, attribution.** Add Borgatti and Everett (1997) as the earliest source found and replace internal wording.

**6. CONJECTURES.md.** List the three floating-point patterns.

**7. lean/faithfulness.md.** Remove one internal word about the Lean installation.

**8. and 9.** [Two instructions about working files that are not published here.]

## Extension

EXTENSION.md has full proofs of the following.

1. **Theorem 1.** An explicit tree beats $`H`$ for every $`n_1\ge n_0+2`$, $`n_0\ge2`$, outside a short exact list. For $`n_0\ge3`$ and $`n_1\ge8`$ it wins in all six conventions.
2. **Theorem 2.** For fixed $`n_0`$, $`H`$ falls short of the true maximum by about $`(1-n_0^{-1/2})\sqrt{n_1/2}`$, which is unbounded.
3. **Theorem 3.** The 1997 single-score conjecture is false for the $`P_0`$ side at every $`n_0\ge3`$, $`n_1\ge\max(9,n_0+2)`$.
4. **Proposition 4.** Failure for $`n_1=2`$ and every even $`n_0\ge90`$, also after multiplying by any power $`\lambda^\alpha`$, $`\alpha\ge0`$.
5. **Proposition 5.** The version with disconnected graphs is trivially false.

The hand proofs cover large sizes. Exact rational arithmetic covers the rest. The optimality of $`H`$ at small sizes and the minimality claims are numerical.

## Not checked

* The 2004 Everett–Sinclair–Dankelmann paper. The publisher returned HTTP 403.
* The novelty of the extension, including Theorem 3. Two web searches found nothing, but a proper prior-work check is needed before publication.
* The individual index and repository searches reported in PRIOR_WORK.md.
* The extension has no Lean proof. Its finite cases rest on my own exact Python code.
* The exhaustive searches use double precision, not certified arithmetic. The smallest gap at ten or fewer vertices was 0.003, far above rounding error.
* For $`n_0\ge n_1-1`$ there is no general proof, only Proposition 4 and nine certified pairs.
