# Prior work and credit

This is a short version of a search made on 22 December 2026 by AI agents.

**Two papers could not be read, and they may already contain part of our results.**

* Matthew Hudelson, Victor Klee and David Larman, *Largest j-simplices in d-cubes: Some relatives of the Hadamard maximum determinant problem*, *Linear Algebra and its Applications* 241–243 (1996), 519–598, [doi:10.1016/0024-3795(95)00541-2](https://doi.org/10.1016/0024-3795%2895%2900541-2). The publisher refused access. **Its tables may already contain the cases of seven objects with 10, 11 and 12 weighings.** If they list a determinant above 8192, 16384 or 32768 there, then those anomalies were known in substance since 1996.
* Michael G. Neubauer, William Watkins and Joel Zeitlin, *Notes on D-optimal designs*, *Linear Algebra and its Applications* 280 (1998), 109–127, [doi:10.1016/S0024-3795(98)10015-0](https://doi.org/10.1016/S0024-3795%2898%2910015-0). The 2003 paper below cites its Theorem 5.2 for the remainders $`r=0,1,2,n-1`$. **If that theorem holds for all $`t`$, there are no anomalies at these remainders.** Then the case of eleven objects with $`t=1`$, $`r=2`$, which we call undecided, is settled, and some of our exclusions are not new.

We do not claim to be first.

## What was already known

* **The formula for $`n=4p-1`$ objects.** Bernardo M. Ábrego, Silvia Fernández-Merchant, Michael G. Neubauer and William Watkins, *D-optimal weighing designs for n ≡ −1 (mod 4) objects and a large number of weighings*, *Linear Algebra and its Applications* 374 (2003), 175–218, [doi:10.1016/S0024-3795(03)00614-1](https://doi.org/10.1016/S0024-3795%2803%2900614-1), [manuscript](https://www.csun.edu/~ba70714/publications/Doptimal.pdf). It shows that for each $`n`$ and $`r`$ the largest determinant is a polynomial in $`t`$ once $`t`$ is large. So $`T(n)`$ is finite. Our upper bound for $`T(n)`$ adapts arguments from this paper.
* **The link to graphs, the first anomaly and the suspicion.** The same four authors, *Trace-minimal graphs and D-optimal weighing designs*, *Linear Algebra and its Applications* 412 (2006), 161–221, [doi:10.1016/j.laa.2005.06.027](https://doi.org/10.1016/j.laa.2005.06.027), [manuscript](https://www.csun.edu/~ba70714/publications/tracemin.pdf). This is a different paper from the one of 2003. On p. 4 of the manuscript it reports a plan for 7 objects and 18 weighings with determinant 684,375, where the formula gives 663,552. So $`T(7)\ge2`$ is theirs. It continues: "We suspect that there are anomalies for all n ≥ 7, but the matter has not been investigated."
* **Seven objects.** Hudelson, Klee and Larman conjectured the formula (1996). Michael Neubauer and William Watkins, *D-optimal Designs for Seven Objects and a Large Number of Weighings*, *Linear and Multilinear Algebra* 50 (2002), 61–74, [doi:10.1080/03081080290011700](https://doi.org/10.1080/03081080290011700), proved it for all $`t\ge15`$, as the 2006 paper reports. So $`T(7)\le14`$ was known.
* **General plans.** The 2003 paper quotes from Hudelson, Klee and Larman (Theorem 7.1) plans with determinant $`4p^{n+1}(t+1)^rt^{n-r}`$ for every $`n=4p-1`$. In the cases we compared, $`n=11`$ and $`n=15`$ with $`t\le29`$, this never exceeds the formula.
* **Truncated Hadamard plans.** Deleting a row and some columns of a normalized Hadamard matrix is a classical construction. The plans in our Theorem 1 are of this kind.

## The six formulas

* The 2006 paper settles the remainders $`n-10`$ and $`n-11`$ for $`n=19,23,27`$ and gives the pair $`(31,21)`$. For the general case it names the graph classes that are needed, $`G(2p,p-3)`$ and $`B(4p,2p-3)`$. The formulas in terms of graphs, the rule for complements and the use of lists of cubic graphs are all theirs.
* The numbers of cubic graphs without short cycles were known: [Meringer's table](https://mathe2.uni-bayreuth.de/markus/reggraphs.html#GIRTH8) and, for bipartite graphs, [OEIS A260813](https://oeis.org/A260813). The graphs themselves are at the [House of Graphs](https://houseofgraphs.org/meta-directory/cubic). For order 34 the best cubic graph follows directly from the known count of one.
* That dense triangle-free graphs are bipartite is a classical theorem of Andrásfai, Erdős and Sós.
* We found no earlier evaluation of the six pairs.

## What is new here, as far as we found

| Part | Known before | Added here |
|---|---|---|
| Anomaly in every dimension $`n=4p-1\ge7`$ | $`n=7`$, 18 weighings, and the suspicion | A proof, with $`n<m<2n`$ |
| Size of $`T(n)`$ | finite for each $`n`$ | unbounded, a linear lower bound along a sequence, and an explicit upper bound |
| Seven objects | $`2\le T(7)\le14`$ | $`T(7)=2`$ and the full list, subject to the 1996 tables |
| Eleven objects | nothing found | $`T(11)=3`$ and the full list for $`t=2`$ |
| Remainders $`n-10`$ and $`n-11`$ | $`n=19,23,27`$ and $`(31,21)`$ | six more pairs |

## Limits of the search

The search covered the manuscripts of the 2003 and 2006 papers, the works that cite the main papers (mostly by title), arXiv, Crossref, DataCite, Zenodo, OEIS and some public collections of claimed solutions. Not covered: theses at the authors' university, the journal versions, code repositories, the two papers named at the top, and handbook chapters on D-optimal matrices. No separate search was made for the [further cases](further-cases.md).
