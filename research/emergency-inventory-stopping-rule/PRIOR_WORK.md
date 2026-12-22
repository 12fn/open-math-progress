# Prior work and credit

Checked 22 December 2026. **We found no earlier refutation, proof or correction of Conjecture 1, and no replacement for the stopping rule in this model.** Not finding one is not proof that none exists, and we do not claim to be first. That inventory costs can have several local minima was known.

## The source

Saeed Poormoaied and Ece Zeliha Demirci, [*Analysis of an inventory system with emergency ordering option at the time of supply disruption*](https://doi.org/10.1007/s00291-021-00636-x), *OR Spectrum* 43(4) (2021), 1007–1045. The text is [free at PubMed Central](https://pmc.ncbi.nlm.nih.gov/articles/PMC8175466/).

These things are theirs:

* **The model,** with one emergency order at the moment the supplier fails, and the formulas for its cost.
* **Conjecture 1** (§3.4, p. 1020) and the convexity conjecture just before it, and its repetition for exponential lead times (§4, p. 1024).
* **The numerical study.** We compared the rows we quote with exact calculations, and the referee compared all 280 costs of Tables 5 to 8 in floating point. They agree to the two printed decimals. The optimum in our headline row is printed in their Table 7.

They describe an enumeration up to a cap that is raised until it no longer binds. That is not the bare stopping rule.

## Closest earlier results

| Work | What it shows | How this differs |
|---|---|---|
| Arts, Basten and van Houtum (2016), §5, Fig. 3 and Prop. 3 | With expediting optimized, the cost as a function of the stock of repairable parts need not have a single valley. They give a bound that stops the enumeration safely. | A fixed pool of parts that are repaired. Expediting speeds up repairs. We found no way to carry the bound over. |
| Czerniak, Daskin, Lavieri, Sweet, Erley and Tupps (2021), §3.3.1, and Czerniak's dissertation (2023), §2.3.3.1, pp. 12–13 | Several valleys seen in simulations **with supply disruptions**: 5.7% of the column and 3.9% of the row comparisons violate a single valley. Their search looks beyond worse neighbours. | Daily review, perishable drugs, positive lead time. One of $`s`$ and $`S`$ is held fixed on each curve. No emergency order at the failure. |
| Schmitt and Snyder (2012), §4.2 of the accepted version | The cost with an unreliable and a reliable supplier is not always convex, though "for most instances, it is quasiconvex". They use a global solver. | Other decisions: a stock level and a reserved quantity. |
| Bakal, Bayındır and Emer (2017) | Ordering targets chosen at the start of an outage, the closest match for the time of the extra order. | Constant demand, no random customers. |
| Poormoaied (2022), Model 2, Conjecture 1 | The same idea of stopping at the first change of sign, for another model. | Profit from two complementary products under periodic review. We say nothing about that conjecture. |

Full references:

* Joachim Arts, Rob Basten and Geert-Jan van Houtum, [*Repairable stocking and expediting in a fluctuating demand environment: optimal policy and heuristics*](https://doi.org/10.1287/opre.2016.1498), *Operations Research* 64(6) (2016), 1285–1301.
* Lauren L. Czerniak, Mark S. Daskin, Mariel S. Lavieri, Burgunda V. Sweet, Jennifer Erley and Matthew A. Tupps, [*Improving simulation optimization run time when solving for periodic review inventory policies in a pharmacy*](https://doi.org/10.1109/WSC52266.2021.9715525), 2021 Winter Simulation Conference, 1–12.
* Lauren L. Czerniak, [*Improving operational decision-making in hospital pharmacies in the presence of disruptions*](https://doi.org/10.7302/22271), dissertation, University of Michigan, 2023. It cites the source paper in another chapter.
* Amanda J. Schmitt and Lawrence V. Snyder, [*Infinite-horizon models for inventory control under yield uncertainty and disruptions*](https://doi.org/10.1016/j.cor.2010.08.004), *Computers & Operations Research* 39(4) (2012), 850–862.
* İsmail Serdar Bakal, Z. Pelin Bayındır and Deniz Esin Emer, [*Value of disruption information in an EOQ environment*](https://doi.org/10.1016/j.ejor.2017.04.045), *European Journal of Operational Research* 263(2) (2017), 446–460.
* Saeed Poormoaied, [*Inventory decision in a periodic review inventory model with two complementary products*](https://doi.org/10.1007/s10479-021-03949-w), *Annals of Operations Research* 315(2) (2022), 1937–1970.

The method, a bounded number attached to each state and checked against every action, is standard for such control problems.

## Limits of the search

* The search covered the publisher's page, Crossref, OpenAlex, OpenCitations, Semantic Scholar, RePEc, Zenodo, DataCite, arXiv, GitHub, the authors' publication pages and several public collections of AI-produced mathematics.
* Thirteen works that cite the source were checked, some only by their abstract. OpenAlex refused its own list of citing papers (HTTP 429), so it was recovered from other indexes. Some other requests were refused as well.
* No separate search was made for the referee's additions: the unbounded loss, the always-correct rule and the lead-time example.
* Work that is not indexed, very recent, or under other names would be missed.
