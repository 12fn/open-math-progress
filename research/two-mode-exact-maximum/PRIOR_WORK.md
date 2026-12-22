# Prior work and credit

Checked 22 December 2026. We found no earlier solution of any of the cases on this page: a fixed root side with a large opposite side, both sides growing, two or three vertices on the root side, or the eight sizes at which the balanced tree wins. Not finding one is not proof that none exists, and we make no priority claim. The [earlier page](../two-mode-centralization/PRIOR_WORK.md) has a longer history of the conjecture.

## Where the question comes from

* **1997.** Stephen P. Borgatti and Martin G. Everett, [*Network analysis of 2-mode data*](https://doi.org/10.1016/S0378-8733%2896%2900301-2), *Social Networks* 19 (1997), 243–269. The setting is theirs: connected two-mode networks with fixed part sizes and eigenvectors of unit Euclidean length. Their conjecture (p. 257) is about the largest single score of a vertex. They say that their results for eigenvector centralization are not presented.
* **2004.** Martin G. Everett, Philip Sinclair and Peter Dankelmann, [*Some centrality results new and old*](https://doi.org/10.1080/00222500490516671), *Journal of Mathematical Sociology* 28 (2004), 215–227. Later papers credit them with the suggestion that the balanced tree is extremal for eigenvector centralization. We could not read the paper and rely on those accounts.
* **2016.** Matjaž Krnc, Jean-Sébastien Sereni, Riste Škrekovski and Zelealem B. Yilma, [*Closeness centralization measure for two-mode data of prescribed sizes*](https://doi.org/10.1017/nws.2016.14), *Network Science* 4 (2016), 474–490. They prove the corresponding statement for closeness. Conjecture 3.1 on p. 489, which is Conjecture 7 on p. 16 of [the preprint](https://arxiv.org/abs/1608.04093), says that the balanced tree is also best for eigenvalue centrality. It fixes the part that contains the root. It leaves the normalization of the eigenvector unspecified, and the class it displays is not explicitly restricted to connected graphs. Both choices matter. Multiplying the scores by a factor that depends on the graph can change which graph wins.

The conjecture predicts the balanced tree for all sizes, so it includes the eight sizes at which that tree does win. We found no proof for those sizes and no list of the exceptions.

## Closest known results

* **The balanced tree with two vertices on the root side.** Britta Ruhnau, [*Eigenvector-centrality — a node-centrality?*](https://doi.org/10.1016/S0378-8733%2800%2900031-9), *Social Networks* 22 (2000), 357–365. Counterexample 2 gives the eigenvalue and the eigenvector of a star with one edge subdivided. This is the balanced tree for part sizes $`(2,n)`$. The paper compares it on eleven vertices with the ordinary star, with the largest score scaled to 1. The two graphs have part sizes (2,9) and (1,10), so this is not a comparison at fixed part sizes, and the paper does not look for the best degrees.
* **A star with a long path.** Péter Csikvári and Viktor Harangi, [*The least balanced graphs and trees*](https://arxiv.org/abs/2502.13939), minimize the sum of the entries of the unit eigenvector among connected graphs and among trees with a given number of vertices. Their best tree is a star on five vertices extended by a path. This looks like the shape in our Theorem 2. Their quantity has no root term, so there the size of the star does not grow, while in our problem the degree of the root grows like $`(2N)^{2/5}`$.
* **The ratio of the largest to the smallest entry.** Michael Tait and Josh Tobin, [*Characterizing graphs of maximum principal ratio*](https://arxiv.org/abs/1511.06378), and Lele Liu and Changxiang He, [*Revisiting the maximum principal ratio of graphs*](https://arxiv.org/abs/2106.10967), study this ratio, for which a complete graph with a long path attached is extremal. Gregory J. Clark, [*Comparing eigenvector and degree dispersion with the principal ratio of a graph*](https://arxiv.org/abs/2202.00325), compares it with measures of spread.
* **Where the largest entry sits.** Ferenc Bencs, Maarten van Dijk and Krystal Guo, [*Sustainable trees*](https://arxiv.org/abs/2610.17078), find the largest entry of the eigenvector for trees with a vertex of degree at least half the number of vertices, and study moves of edges. In our Theorem 2 the degree of the root is much smaller than that.
* **Other measures of irregularity.** Lu Zheng and Bo Zhou, [*On spectral irregularity of graphs*](https://doi.org/10.1007/s00010-024-01106-9), *Aequationes mathematicae* 98 (2024), 1161–1176, study the maximum degree minus the largest eigenvalue. Majid Saberi and Samin Aref, [*Evaluating global measures of network centralization*](https://arxiv.org/abs/2511.21849), compare measures of centralization, among them the spread of eigenvector scores around their mean.

## Papers that cite the 2016 paper

We found three, which agrees with the count in OpenAlex.

* The same four authors, [*Eccentricity of networks with structural constraints*](https://doi.org/10.7151/dmgt.2180), *Discussiones Mathematicae Graph Theory* 40 (2020), 1141 ff. It mentions the eigenvector question and then studies eccentricity.
* Meiqun Cheng, Hongying Lin and Bo Zhou, [*Minimum status of series-reduced trees with given parameters*](https://doi.org/10.1007/s00574-021-00278-1), *Bulletin of the Brazilian Mathematical Society* 53, 701–720, on sums of distances. We saw only the abstract.
* Jose Mari E. Ortega and Rolito G. Eballe, [*Harmonic centralization of some graph families*](https://doi.org/10.17654/0974165822023), *Advances and Applications in Discrete Mathematics* 31 (2022), 13–33, on reciprocal distances.

## A remark on software for ordinary networks

This concerns networks with one kind of vertex, where only the total number of vertices is fixed. The library [graph-tool](https://graph-tool.skewed.de/static/docs/stable/autosummary/graph_tool.centrality.centralization.html) divides the centralization by the largest value possible for that number of vertices. Its documentation says that the star attains this largest value for all the measures it lists, eigenvector centrality with unit Euclidean length among them, and the [code](https://graph-tool.skewed.de/static/docs/stable/_modules/graph_tool/centrality.html#centralization) computes the divisor from the star.

For eigenvector centrality the star is not the maximum, even among connected networks. On 20 vertices the star has

```math
C=\frac{19-\sqrt{19}}{\sqrt2}=10.352822 .
```

Subdivide one edge of a star so that the total is again 20 vertices. This tree has centralization $`10.370892`$, which is larger. We computed this with [picture.py](checks/picture.py). We do not claim that this tree is the best one on 20 vertices. If isolated vertices are allowed, a single edge does better still, as the packages sna and igraph have long documented. See the [earlier page](../two-mode-centralization/PRIOR_WORK.md).

## How this work came about

The problem was to find the true maximum after our earlier page had shown that the balanced tree fails. An AI agent (OpenAI GPT-6.3 Astra, via Codex) wrote Theorems 1 to 3, the small table and their programs. An AI referee (Anthropic Claude) read the proofs, recomputed the examples with its own programs, and wrote the proof for three vertices on the root side. Another Claude session checked that proof and wrote the program with exact signs and interval bounds for its finite part. It also wrote this page.

## Limits of the search

* **Citations.** OpenAlex refused its list of citing papers, so we took the three papers from Semantic Scholar and confirmed in OpenAlex that each of them cites the 2016 paper.
* **Indexes.** We searched arXiv, Zenodo, DataCite, Crossref, OEIS and MathOverflow, and the publication pages of the four authors, for the conjecture and for terms such as eigenvector centralization, principal eigenvector, star, broom, comet, kite and long path. Some Crossref, Semantic Scholar and MathOverflow queries were refused or worked only at times.
* **Collections of AI-generated mathematics.** We searched, among others, [Is it solved?](https://isitsolved.com/), [Left to Solve](https://lefttosolve.com/), [trureturing](https://www.trureturing.org/), [sniper](https://github.com/FlareZ123/sniper), [armchair-mathematics](https://github.com/incrediblecrab/armchair-mathematics) and [open-math-results](https://github.com/kolinhuang0427/open-math-results). Nothing matched. The collection [MathDB](https://mathdb.com/) could be searched only through a web index, and GitHub refused its global code search.
* **Not read.** The full texts of the 2004 paper and of Cheng, Lin and Zhou.
* Unpublished, unindexed or very recent work could be missing.
