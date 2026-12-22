# Prior work and credit

Checked 22 December 2026. We found no earlier answer to either question. Not finding one is not proof that none exists, and we make no priority claim.

## Theorem 1: distance scores in directed graphs

Paolo Boldi, Flavio Furia and Chiara Prezioso, *Properties and expressivity of linear geometric centralities*, [arXiv:2506.19670](https://arxiv.org/abs/2506.19670) (v2 of 24 November 2025 is the latest) and [*Theoretical Computer Science* 1060 (2026)](https://doi.org/10.1016/j.tcs.2025.115640).

* The paper defines the scores and rank monotonicity (Definition 11). It shows that weights must be nonnegative and nonincreasing, with $`a_1>a_2`$ (Lemma 1 and Proposition 3), and that these conditions with convexity are sufficient (Proposition 4).
* The text after Proposition 4 first says that the conditions are sufficient "but not necessary" and then says "We conjecture that they are also necessary". With the question in §9, this shows that necessity was the authors' own open conjecture. Version 1 has the same passage.
* As a clue they point to the undirected case, where convexity is equivalent to a property called *basin dominance*, which implies rank monotonicity. They add: "But also in that case we were unable to prove that convexity is necessary for rank monotonicity."

What was known about necessity:

* **Undirected graphs, basin dominance.** Theorems 5.3 and 5.4 of Paolo Boldi, Davide D'Ascenzo, Flavio Furia and Sebastiano Vigna, [*Score and rank semi-monotonicity for closeness, betweenness, and distance–decay centralities*](https://doi.org/10.1007/s13278-024-01285-y), *Social Network Analysis and Mining* 14 (2024), show that convexity is equivalent to basin dominance, and that the strict form also needs a positive first second difference. The proof already uses many leaves to make a negative second difference dominate. A footnote there also notes the exception caused by loops.
* **Undirected graphs, gains in score.** Masakazu Sengoku and Hiroshi Tamura, [*A Characterization of Closeness Centrality Indices in Graphs and Its Applications*](https://www.jstage.jst.go.jp/article/transfun/E109.A/12/E109.A_2025EAP1231/_article), *IEICE Transactions on Fundamentals* E109-A, no. 12 (December 2026), Theorem 1, find the same conditions by comparing how much two nodes gain from a new edge. Their equation (A·39) is the same expression as our final lead, with their number of leaves in place of $`N`$. Earlier, [Kishi (1981)](https://doi.org/10.1007/3-540-10704-5_5) attributes such a characterization for undirected graphs to Kajitani and Maruyama (1976). We did not read the 1976 paper.
* **Directed graphs, the first second difference.** [Boldi, Luongo and Vigna](https://doi.org/10.1017/nws.2017.21), *Network Science* 5 (2017), Figure 3, give a strongly connected graph with two tied nodes whose distances from one source fall from 2 to 1 and from 3 to 2. They use it for closeness. With general weights it gives $`a_1-2a_2+a_3>0`$.

These results compare gains. A gain that is too small does not by itself change a rank, because the two nodes may start far apart. What a question about ranks needs in addition is a graph where the two rivals are tied before the new arc, for a second difference at any distance. We found no earlier version of that step, and none for strongly connected graphs with the exact list of conditions.

## Theorem 2: eigenvector centrality

Paolo Boldi, Flavio Furia and Sebastiano Vigna, *Monotonicity in undirected networks*, [arXiv:2207.06218](https://arxiv.org/abs/2207.06218) and [*Network Science* 11 (2023)](https://doi.org/10.1017/nws.2022.42).

* Section 8 defines the graphs (Figure 6), proves top reversals for them (Theorem 5), lists bottom reversals (Table 2) and conjectures a real star size of order $`k^2`$.
* We read the 48 pairs of Table 2 from both versions. They are the same.
* The [authors' notebook](https://github.com/vigna/monotonicity/blob/main/eigenvector-bottom.ipynb), also in their [2022 archive](https://zenodo.org/records/7128799), contains all pairs of the table and five more, for $`k=77,78,80,82,84`$. Of these five, (78, 5391) and (84, 6282) are top reversals. The pair for $`k=66`$ is listed twice.
* We found no posted correction, no general description of the star sizes and no infinite family in the repository or its issue list.

## Related work on other questions

* Boldi, Furia and Vigna, [*Spectral rank monotonicity on undirected networks*](https://arxiv.org/abs/2202.01044), is the earlier paper on this subject.
* Boldi, D'Ascenzo, Furia and Vigna, [*Semi-monotonicity for spectral centrality measures*](https://arxiv.org/abs/2609.24683), gives a guarantee for at least one of the two ends of a new edge. That agrees with the reversals here, where only one end suffers.
* Boldi, Prezioso, Furia and Stewart, [*Recognizing distance-count matrices*](https://doi.org/10.1371/journal.pone.0352427), asks which tables of distance counts come from graphs.
* A [Zenodo deposit](https://zenodo.org/records/25518103) by Davidsen and Sreedevi, with [Lean files](https://github.com/sorend/qgc-rank-monotonicity), studies rank monotonicity for ordered weighted averages. It appeared on 22 December 2026, the day of our check. Its sufficient conditions include the linear scores considered here, and it has particular counterexamples. We found no general converse there for the scores of Theorem 1.
* The star sizes 40, 53, 67, 83, 101 also occur in [A022777](https://oeis.org/A022777) of the OEIS, which goes on with 121. Our list has no size for $`k=13`$ and goes on with 142.

## How this work came about

An earlier literature search for this project suggested several of the ideas: how to eliminate all but one unknown from the seven equations, the sizes for even $`m`$, the three table rows, and a tie between mirror images. The AI referee found that the necessity statement was the authors' explicit conjecture and suggested the likely cause of the three rows.

## Limits of the search

* For the paper on linear geometric centralities we used arXiv versions 1 and 2. A separate AI literature check read the published version and found no answer to the question there. [Kishi and Takeuchi (1983)](https://doi.org/10.1002/ecja.4400660506) was available to us only as an abstract.
* Lists of citing papers were incomplete. OpenAlex refused its lists, and Semantic Scholar gave no usable list for the paper on undirected networks. We checked eight citing papers one by one, by abstract and relevant passages.
* We searched DataCite, Zenodo, OEIS, MathOverflow and several public collections of AI-produced mathematics. Some DataCite requests failed.
* Work that is not indexed, or that uses other names, would be missed.
