# Prior work and credit

This is a short version of a search made on 23 December 2026 by AI agents. No human expert has checked it.

## What was already known

**Ravi Kumar and Sergei Vassilvitskii**, [Generalized distances between rankings](https://doi.org/10.1145/1772690.1772749), *Proceedings of the 19th International Conference on World Wide Web* (WWW 2010), 571–580 ([open copy](https://theory.stanford.edu/~sergei/papers/www10-metrics.pdf), definitions and theorem on PDF page 6), are the source of the question.

* They define $`K`$ and $`R`$ in equations (8) and (9), and in (10) they average the footrule over a permutation and its inverse. Equations (11) and (12) are the versions with all weights, called $`K^*`$ and $`F'^*`$ there.
* **They state the constant 3.** Lemma 13 reads "For all σ and metrics D, K_D(σ) ≤ 3F_D(σ)." Theorem 17 states $`\frac13F^*\le K^*\le3F^*`$. So 2.53 is not the first constant for this comparison. The printed proof of Lemma 13 charges pairs in opposite order to the distances from an item to the items in the ranks it crosses. This bounds $`K`$ by three times the sum of those distances, a different quantity from the prefix formula in equation (9).
* They conjecture $`K^*\le F^*`$. Our [earlier page](../generalized-kendall-footrule/README.md) shows that this is false for the prefix formula. The examples behind the lower bound 3/2 are from that page.

**Persi Diaconis and R. L. Graham**, [Spearman's Footrule as a Measure of Disarray](https://doi.org/10.1111/j.2517-6161.1977.tb01624.x), *Journal of the Royal Statistical Society, Series B* 39 (1977), 262–268, proved the comparison without distances. The case "largest distance at most twice the smallest" is a few lines from their inequality.

**Matrices.** The ranking inequalities for ultrametrics and resistances rest on known kinds of matrices:

* The formula for the inverse of a resistance matrix is due to R. B. Bapat, *Resistance matrix of a weighted graph*, *MATCH Communications in Mathematical and in Computer Chemistry* 50 (2004), 73 ff. Fiedler's identity for such matrices is behind it.
* The condition $`\tau_i\ge0`$ is nonnegative resistance curvature in the sense of Karel Devriendt and Renaud Lambiotte, [Discrete curvature on graphs from the effective resistance](https://doi.org/10.1088/2632-072X/ac730d), *Journal of Physics: Complexity* 3 (2022), 025008. Their appendix restates Bapat's formula. See also Karel Devriendt, Andrea Ottolini and Stefan Steinerberger, [Graph curvature via resistance distance](https://doi.org/10.1016/j.dam.2024.01.012), *Discrete Applied Mathematics* 348 (2024), 68–78.
* That inverses of ultrametric matrices have a fixed sign pattern was proved by Servet Martínez, Gérard Michon and Jaime San Martín, [SIAM J. Matrix Anal. Appl. 15 (1994), 98–106](https://doi.org/10.1137/S0895479891217011), and by Reinhard Nabben and Richard S. Varga, [the same volume, 107–113](https://doi.org/10.1137/S0895479892228237). There is a book by Claude Dellacherie, Servet Martínez and Jaime San Martín, [*Inverse M-Matrices and Ultrametric Matrices*](https://doi.org/10.1007/978-3-319-10298-6) (2014).

## Related work on other quantities

* Farzad Farnoud, Lili Su, Gregory J. Puleo and Olgica Milenkovic, [Computing Similarity Distances Between Rankings](https://arxiv.org/abs/1307.4339), is the closest result in form. Lemma 1 there compares the cheapest sequence of swaps, with costs from a tree metric, to a displacement. Both quantities differ from ours: the displacement adds up the distance from each item to the item in its place. It builds on Farzad Farnoud and Olgica Milenkovic, [Sorting of Permutations by Cost-Constrained Transpositions](https://doi.org/10.1109/TIT.2011.2171532), *IEEE Transactions on Information Theory* 58 (2012), 3–23.
* Ali Dasdan, [A Weighted Generalization of the Graham-Diaconis Inequality for Ranked List Similarity](https://arxiv.org/abs/1804.05420) (2018), has weights for items and none for pairs.
* Jianwen Chen, Yiping Li and Ling Feng, [On the Equivalence of Weighted Metrics for Distance Measures between Two Rankings](https://doi.org/10.12733/JICS20104417), *Journal of Information and Computational Science* 11 (2014), 4477–4485. **We could not read this paper**, not even its abstract. By its title it is close to our subject. Their [preprint from 2012](https://arxiv.org/abs/1207.2541) has weights for positions and different distances.

## Limits of the search

* **Not opened:** Chen, Li and Feng (2014), Bapat (2004), the two SIAM papers of 1994, the book of 2014, and the curvature paper of 2024. They are cited from their bibliographic records or through other papers.
* Searched: 342 works listed by Semantic Scholar as citing the 2010 paper, by title and, where available, abstract. Works citing Diaconis and Graham, by title. Crossref, DataCite, Europe PMC, recent arXiv lists, and several trackers of solved problems. No bound for $`K/R`$ below 3 was found, and no statement of the special cases.
* On GitHub a few searches by topic and title were made on 23 December 2026. They found bibliographies, copies of the paper's text and unrelated code. Repositories with new AI-generated mathematics were not read for this question.
* Not searched: OpenAlex, zbMATH, OEIS, MathOverflow and the general web. One tracker (MathDB) refused access.
* The search for the star inequality had few words to look for, so its empty result says little. No search was made for the constant 2.52.
* Recent work and work in other vocabularies can have been missed. **We do not claim to be first.**
