# Prior work and credit

The question is how many decoupled molecules have a given generic binding polynomial over the complex numbers. Counts here identify permutations of sites within each ligand type. This distinction matters when comparing a count of solutions with a table of mixed volumes.

## Which counts were already known?

Yue Ren, Johannes W. R. Martini and Jacinta Torres, [*Decoupled molecules with binding polynomials of bidegree (n, 2)*](https://doi.org/10.1007/s00285-018-1295-x), *Journal of Mathematical Biology* 78 (2019), also [arXiv:1711.06865](https://arxiv.org/abs/1711.06865), give the model and the question. Their [Section 5](https://arxiv.org/pdf/1711.06865#page=12) fixes one ordering of each list of site constants. Their [Figure 8](https://arxiv.org/pdf/1711.06865#page=14) concerns the equations in the interactions with those orders fixed.

| Sites | Ren, Martini and Torres | Relation to the count here |
|---|---|---|
| (1,3) | [Theorem 2.6](https://arxiv.org/pdf/1711.06865#page=5), exchanging ligands | Proved, 6 |
| (2,3) | [Theorem 4.4](https://arxiv.org/pdf/1711.06865#page=11), exchanging ligands | Proved, 72. See the remark below. |
| (3,3) | Section 5.3, quotient dimension by Gröbner basis in Singular | Computed, 1,944 counting multiplicities |
| (4,3) | Section 5.4 and Question 6.1 | Conjectured, 162,432. The numerical run found 156,966. |
| (5,3) | Figure 8, mixed volume 24,624,000 | Agrees with the count |
| (6,3) | Figure 8, mixed volume 1,349,713,408 | Our count is 5,682,700,800 |

**Scope of the question.** [Question 6.1](https://arxiv.org/pdf/1711.06865#page=15) asks for the general number of solutions. The authors assume equality with mixed volume in asking about a possible pattern. Their explicit conjecture concerns only (4,3). The difference of 5,466 in the numerical run did not establish a loss. The formula here gives the conjectured value. For the large rectangles in [Part II](strict-loss.md) the assumption of equality fails.

**About width two.** Theorem 4.4 is the published proof for $`(n,2)`$, and the theorem is correct. Two steps of the printed proof need a small change, a sign in Proposition 4.3 and an argument that solutions cannot run off to infinity. [A short note](width-two.md) supplies both. The proof for $`(n,3)`$ here includes (2,3) directly and uses neither step. Paul Breiding and Sascha Timme also found all 72 solutions numerically in the (3,2) example in [version 1, Section 2.3](https://arxiv.org/pdf/1711.10911v1#page=5) of their paper on HomotopyContinuation.jl.

## Matching sites and reducing the equations

Johannes W. R. Martini, Martin Schlather and G. Matthias Ullmann already used permutations to assign products in [*On the interaction of different types of ligands binding to the same molecule*, Part II](https://doi.org/10.1007/s10910-012-0108-5), Remarks 1(e) and 2. Section 4 gives a fixed-point procedure for (3,3). [Martini's dissertation](https://madoc.bib.uni-mannheim.de/36161/1/diss.pdf#page=73), Section 4.7, Proposition 61 and Example 62, treats individual solutions. A different inverse problem, minimizing interaction for one ligand type, is studied by [Nidhi Kaihnsa, Yue Ren, Mohab Safey El Din and Johannes W. R. Martini](https://doi.org/10.1007/s00285-020-01540-8).

Our [earlier four-by-three page](../four-by-three-binding-sites/README.md) fixes row and column products and pairs complementary rectangles. It proves that the reduced mixed volume 1,128 is attained at (4,3) by checking faces with exact arithmetic. The referee for that page gave the factorization of the original mixed volume and reported a gfan calculation for (6,3). [Part I](proof.md) uses the same reduction, then varies the margins while keeping the paired coefficient ratios fixed. This replaces the size-specific face calculation with the three-list argument.

## Comparing the (6,3) entries

The [preprint, Figure 8](https://arxiv.org/pdf/1711.06865#page=14), [Computeralgebra-Rundbrief 62, Figure 6](https://fachgruppe-computeralgebra.de/data/CA-Rundbrief/car62.pdf#page=11) and [journal, Figure 8](https://link.springer.com/article/10.1007/s00285-018-1295-x#Fig8) give the same entry. The [authors' computational notes](https://mathrepo.mis.mpg.de/ligands/singularScript.html#computing-mixed-volumes-in-gfan) describe the gfan calculation.

The determinant formula gives 1,315,440 simple roots for each of 4,320 assignments. Bernstein's bound alone puts the original mixed volume at least at their product, **5,682,700,800**. The [factorization in Section 7](proof.md#7-the-original-and-reduced-mixed-volumes) gives equality. Both [integer elimination](checks/check.py) and [direct expansion](checks/independent.py) reproduce that number without gfan. We do not know what accounts for the difference from the printed entry.

## When mixed volume is attained

The root bound and the face criterion are due to D. N. Bernshtein, [*The number of roots of a system of equations*](https://doi.org/10.1007/BF01075595), Theorems A and B(a) in the [1975 original](https://www.mathnet.ru/eng/faa2258). Section 5.2 of the binding paper already discusses the criterion and the computational obstacle to using it.

Several related papers study families of equations whose coefficients depend on common parameters.

* [Paul Alexander Helminck and Yue Ren](https://arxiv.org/abs/2206.07838) treat generic root counts and flatness. [Isaac Holt and Yue Ren](https://arxiv.org/abs/2311.18018) treat tropical transversality. [Paul Alexander Helminck, Oskar Henriksson and Yue Ren](https://arxiv.org/abs/2409.13288) develop a tropical approach to solving parameter-dependent systems.
* [Elisenda Feliu and coauthors](https://arxiv.org/abs/2605.07645) study bounds for vertical systems, where parameters scale monomials shared across equations. [Carles Checa, Theorem A](https://arxiv.org/pdf/2608.27019#page=3) relates attainment of the maximum for such a family to zeros on a toric boundary. [Carles Checa and Nidhi Kaihnsa, Theorem A](https://arxiv.org/pdf/2610.14803#page=2) give a criterion for generic consistency.
* [Christopher Borger and coauthors](https://arxiv.org/abs/2105.10714) lower mixed volumes by lifting polynomial systems. The comparison in Part II keeps the full reduced supports fixed and constructs cancellations for the specific binding coefficients.

## Why the determinant sum resembles other counts

Take independent uniform permutation matrices $`P,Q`$. Left multiplication of $`I+P+Q`$ by a third independent uniform permutation matrix preserves the absolute determinant and makes the three summands independent uniform permutation matrices. Thus the reduced volume is $`(n!)^2/3`$ times the **mean absolute determinant** in that model.

* [Hoi H. Nguyen and Melanie Matchett Wood](https://arxiv.org/abs/1806.10068), Theorems 1.3 and 4.3, study limiting cokernel probabilities and nonsingularity. The sum here weights each nonsingular pair by the order of the full cokernel at fixed $`n`$.
* [Adam W. Marcus, Nikhil Srivastava and Daniel A. Spielman](https://arxiv.org/pdf/1505.08010#page=19), Corollary 4.13, compute an expected characteristic polynomial for the associated bipartite matrix. At zero it yields the mean **squared** determinant up to sign. [Simon Coste, Gaultier Lambert and Yizhe Zhu](https://arxiv.org/abs/2204.00524) study characteristic-polynomial limits and second moments.
* [Ratsiri Sanguanwong and Kijti Rodtes](https://arxiv.org/pdf/1906.03429#page=6), Corollary 3.4, treat two weighted permutation matrices, covering individual terms when two summands coincide. [Robert W. Donley Jr. and Won Geun Kim](https://arxiv.org/abs/2202.06318) count decompositions using Latin rectangles. Here summands can overlap, and different ordered decompositions of the same matrix count separately.
* Related sequences count [three-row Latin rectangles](https://oeis.org/A000186) or [matrices](https://oeis.org/A001500) with [line sums three](https://oeis.org/A232215). The [MathOverflow question on many summands](https://mathoverflow.net/questions/251576/) concerns a limit with matrix size fixed.

## Limits of the comparison

The literature check of 22 December 2026 included the paper and its citation trail, author lists, preprints, dissertations, sequence searches, repositories and public problem lists. Some citation and code searches were rate-limited. No general width-three formula or strict-loss example for this binding model surfaced in that search. Different terminology, unindexed work and recent deposits can be missed.
