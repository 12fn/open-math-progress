# Prior work and credit

This is a short version of a search made on 22 December 2026 by AI agents. No human expert has checked it. **Two searches are still missing: Stack Exchange (with MathOverflow) and the general web.** GitHub had only two short code searches. We do not claim to be first.

## The question and the designs

* **R. A. Bailey, Peter J. Cameron, L. H. Soicher and E. R. Williams**, [*Substitutes for the Non-existent Square Lattice Designs for 36 Varieties*](https://doi.org/10.1007/s13253-020-00388-1), *Journal of Agricultural, Biological and Environmental Statistics* 25(4) (2020), 487–499 ([arXiv:1912.08087](https://arxiv.org/abs/1912.08087)). The designs, their A-value, the conjecture that they are A-optimal, and the earlier ceiling 0.854931 (from the CycDesigN software) are all in section 7 or before it.
* **R. A. Bailey and Peter J. Cameron**, [*Laplacian eigenvalues and optimality*](https://doi.org/10.1017/9781009465939.004), in *Groups and Graphs, Designs and Dynamics*, Cambridge University Press (2024), 176–265. Conjecture 3.4.1 is the wider form, for A-, D- and E-optimality among all block designs of this size. We read the authors' copy in the St Andrews repository, not the printed book.
* **A. D. Forbes and C. G. Rutherford**, [*A Construction for Regular-Graph Designs*](https://doi.org/10.1002/jcd.21997), *Journal of Combinatorial Designs* 33(11) (2025), 409–417 ([arXiv:2409.10159](https://arxiv.org/abs/2409.10159)), also construct a Sylvester design. They do not treat optimality of these designs.

## What is standard, and what we add

**The bounding method is not new.** The ceiling is a moment bound of a standard type. In floating point, the best bound from the traces of the powers 0 to 3, for an excess graph without triangles, is 0.8549312. This rounds to the CycDesigN figure 0.854931, which suggests, but does not prove, that CycDesigN uses a bound of this kind. Ours uses the powers 0 to 5, which is the next step.

**The new part, as far as we found,** is the reduction to excess graphs of girth 5 and the lower limit of 117 pentagons. The clean-block theorem and Theorem E were not found elsewhere either. For Theorem E there was no separate search.

**The general graph statement (Theorem C) is not claimed as new.** It is a short consequence of the linear programming method of [H. Nozaki, *Linear programming bounds for regular graphs*](https://arxiv.org/abs/1407.4562), and of [H. Cohn and A. Kumar, *Universally optimal distribution of points on spheres*](https://doi.org/10.1090/S0894-0347-06-00546-7), *J. Amer. Math. Soc.* 20 (2007), 99–148. We have not found it stated. Nozaki's Remark 5 names the Cohn–Kumar theorem as the extension of the corresponding result for points on spheres.

**Uniqueness of the Sylvester graph is known** (Brouwer, Cohen and Neumaier, [*Distance-Regular Graphs*](https://doi.org/10.1007/978-3-642-74341-2), Springer 1989). We use it only to say which designs reach the best value.

## Older work found by title only

We have **not read** these papers. They concern bounds of this kind, short circuits in designs, and regular-graph designs. Anyone who wants to judge how new the method is should start here.

* R. G. Jarrett, [*Bounds for the efficiency factor of block designs*](https://doi.org/10.1093/biomet/64.1.67), *Biometrika* 64 (1977), 67–72, and [*A review of bounds for the efficiency factor of block designs*](https://doi.org/10.1111/j.1467-842X.1989.tb00505.x), *Australian Journal of Statistics* 31 (1989), 118–129.
* E. R. Williams and H. D. Patterson, [*Upper bounds for efficiency factors in block designs*](https://doi.org/10.1111/j.1467-842X.1977.tb01086.x), *Australian Journal of Statistics* 19 (1977), 194–201.
* L. Paterson, [*Circuits and efficiency in incomplete block designs*](https://doi.org/10.1093/biomet/70.1.215), *Biometrika* 70 (1983), 215–225.
* L. J. Paterson and P. Wild, [*Triangles and efficiency factors*](https://doi.org/10.1093/biomet/73.2.289), *Biometrika* 73 (1986), 289–299.
* T. Tjur, [*A new upper bound for the efficiency factor of a block design*](https://doi.org/10.1111/j.1467-842X.1990.tb01016.x), *Australian Journal of Statistics* 32 (1990), 231–237.
* C.-S. Cheng, [*Maximizing the total number of spanning trees in a graph: Two related problems in graph theory and optimum design theory*](https://doi.org/10.1016/S0095-8956%2881%2980028-7), *Journal of Combinatorial Theory, Series B* 31 (1981), 240–248.
* M. Jacroux, [*On the E-optimality of regular graph designs*](https://doi.org/10.1111/j.2517-6161.1980.tb01120.x), *Journal of the Royal Statistical Society, Series B* 42 (1980), 205–209.

## Related recent work

* E. R. Williams and R. A. Bailey, [*Extended Semi-Latin Squares for Use in Field and Glasshouse Trials*](https://doi.org/10.1007/s13253-026-00729-6) (2026, [arXiv:2505.12569](https://arxiv.org/abs/2505.12569)), derive upper bounds for other row and column designs. They do not affect the case of eight replicates here.
* Bhav Jain, [*Two questions of Bailey and Cameron on optimal block designs of block size two have negative answers*](https://doi.org/10.5281/zenodo.24942938) (Zenodo, 7 December 2026; abstract read), shows for blocks of size two that comparing counts of closed walks in order of length can pick the wrong design. For this reason we bound all remainder terms explicitly.

## Limits of the search

* arXiv, Crossref, DataCite, OpenCitations, Semantic Scholar and several public trackers of solved problems were searched. No proof, counterexample or lower ceiling was found. arXiv lists only version 1 of the source paper.
* **One citing work is unidentified.** OpenAlex counts four works that cite the 2020 paper. Three are known: the 2024 chapter, Forbes and Rutherford, and a [guest editorial](https://doi.org/10.1007/s13253-020-00417-z). The daily quota ran out before the fourth could be named.
* GitHub: two short code searches for the name of the designs, which found nothing related.
* Not searched: MathOverflow and other Stack Exchange sites, the general web, and MathDB (which refused access).
