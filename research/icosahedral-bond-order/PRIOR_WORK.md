# Prior work and credit

Searched up to 23 December 2026. We found no earlier proof or refutation of the conjecture for $`E`$, but the search had large gaps (see the end). **We do not claim to be first.**

## The question

* **2022.** John Çamkıran, Fabian Parsch and Glenn D. Hibbard, *A local orientational order parameter for systems of interacting particles*, [J. Chem. Phys. 156, 091101](https://doi.org/10.1063/5.0079985), [arXiv:2107.02117](https://arxiv.org/abs/2107.02117). They introduce the coefficient $`\log_2(\nu/m)`$, where $`\nu`$ is the number of pairs and $`m`$ the number of different angles. The abstract states the "conjecture that it is maximized by the icosahedral geometry under the constraint of equal sphere packing". The paper also notes that the dodecahedral geometry has a larger coefficient, about 5.248, and does not satisfy the constraint.
* **2023 and 2024.** The coefficient is studied further in [Eur. Phys. J. B 96, 72](https://doi.org/10.1140/epjb/s10051-023-00528-9) ([arXiv:2207.12171](https://arxiv.org/abs/2207.12171)) by the same authors, and in [Mater. Horiz. 11, 5464](https://doi.org/10.1039/d4mh00332b) ([arXiv:2403.13719](https://arxiv.org/abs/2403.13719)) by Hibbard and Çamkıran. The icosahedron has the largest coefficient among the 22 geometries tabulated in the second one.
* **2026.** The same three authors, *A statistical theory of structure in many-particle systems with local interactions*, [arXiv:2602.10779](https://arxiv.org/abs/2602.10779). They define the parameter $`E`$ (equation (15)). Proposition 12 settles the conjecture for the coefficient for at most 12 bonds of equal length. Tables I and II list 20 geometries, with the icosahedron largest in $`E`$. On page 15 they conjecture that it is the maximum. This last statement is the one proved here.

## Results used or checked again

| Fact | Source |
|---|---|
| At most 6 points in space have two or fewer distances | [Croft (1962)](https://doi.org/10.1112/plms/s3-12.1.400). The 2026 paper cites this too. |
| Exactly six such sets of 6 points | Einhorn and Schoenberg (1966), [part I](https://doi.org/10.1016/s1385-7258%2866%2950054-3) and [part II](https://doi.org/10.1016/s1385-7258%2866%2950055-5), restated by [Szöllősi](https://arxiv.org/abs/1806.07861), Proposition 5 |
| The icosahedron is the only 12-point set with exactly three distances | Shinohara, [arXiv:1309.2047](https://arxiv.org/abs/1309.2047): Theorem 1.1(ii) on the sphere, quoted from the author's PhD thesis, and Theorem 1.2 in all of space, a preprint, using computer calculations. It settles a conjecture of Einhorn and Schoenberg. Obtained independently by computer by Szöllősi and Östergård, [arXiv:1804.06040](https://arxiv.org/abs/1804.06040), Theorem 4.5. |
| Bound for equal distances among many points | [Guth and Katz (2015)](https://doi.org/10.4007/annals.2015.181.1.2). For the sphere [Rudnev and Selig (2016)](https://doi.org/10.1137/16m1059412), [arXiv:1412.2909](https://arxiv.org/abs/1412.2909), who credit the observation to T. Tao. |

The first two facts are proved or computed again on our page only for points on a sphere, and only as a check. The last two are used without a new proof.

## Neighbouring questions

* **Equal angles on a sphere.** Our bounds for 5 to 13 points use the standard count of common neighbours. They may be implied by known small values, and we do not claim them as new. Related: [Erdős, Hickerson and Pach (1989)](https://doi.org/10.2307/2325175) on repeated distances on the sphere, and [Clapham, Flockhart and Sheehan (1989)](https://doi.org/10.1002/jgt.3190130107) on graphs without 4-cycles.
* **Points on a circle.** Regular polygons are characterised by few distances in work of [Altman (1963)](https://doi.org/10.2307/2312883) and [Fishburn (1995)](https://doi.org/10.1016/0925-7721%2894%2900020-v), summarised in [arXiv:2505.04283](https://arxiv.org/abs/2505.04283). Our equality case largely follows from these.
* **Sums of squares.** Replace $`n\log_2 n`$ by $`n^2`$ and ask about points in convex position in the plane. That is the [Erdős–Fishburn](https://doi.org/10.1016/0166-218x%2894%2900047-h) conjecture (Erdős Problem 94). [Lefmann and Thiele (1995)](https://doi.org/10.1007/bf01299744) proved the right order of growth. A [partial result](https://doi.org/10.5281/zenodo.24767540) of 3 December 2026 says that the full conjecture is open. Our circle statement does not settle it.

## Limits of the search

* Searched: arXiv pages and papers named above, DataCite, Crossref, Europe PMC, Semantic Scholar and OpenCitations (in part), Hexagon titles, Hugging Face, and the page addresses of two trackers of solved problems. The papers listed as citing the authors' work were judged by title or abstract.
* **Not searched:** the general web, OpenAlex, MathOverflow, OEIS, zbMATH, and the collections of AI-generated mathematics on GitHub. One code search on GitHub for the topic found only older code by the authors and paper feeds.
* **Known only through other papers:** Croft, Einhorn and Schoenberg, Altman, Fishburn, and Shinohara's thesis.
* The standard handbook on such problems (Brass, Moser and Pach) was not available to us.
