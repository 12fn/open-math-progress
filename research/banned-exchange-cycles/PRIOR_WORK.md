# Prior work and credit

This is a short version of searches made by AI agents on 22 December 2026 (results 0 to 5) and on 23 December 2026 (the theorems for every number of agents). No human expert has checked them, and they have [gaps](#limits-of-the-search). **We do not claim to be first.**

In short, for the theorems in [every-n.md](every-n.md) and for Conjecture 1:

* The question comes from Remark 6 of Biró, Klijn, Klimentova and Viana. The precise conjecture is ours.
* That the hub family works is not new in substance: it follows from Takamiya and Ehlers. Pápai (2007) may contain part of it; we could not get the paper.
* Schlotter and Mendoza-Cadena treat forbidden arcs, and Ekici and Yenmez treat graphs of permitted exchanges for strategy-proof rules. Neither treats bans on single cycles.
* We found no earlier version of the statements that all other bans fail. The conjecture is open for eight or more agents.

## The source

**Péter Biró, Flip Klijn, Xenia Klimentova and Ana Viana**, [Shapley–Scarf Housing Markets: Respecting Improvement, Integer Programming, and Kidney Exchange](https://doi.org/10.1287/moor.2022.0092), *Mathematics of Operations Research* 49 (2024), 1938–1972. From this paper come the question (Remark 6), respecting improvement without bans (Theorem 1), the failure of RI-worst for pairwise exchange (Example 5), the failure of RI-best with ten agents if cycles have length at most 3 (Example 7), and the same for larger limits (Remark 4).

**Ildikó Schlotter, Péter Biró and Tamás Fleiner**, [The Core of Housing Markets from an Agent's Perspective: Is It Worth Sprucing up Your Home?](https://doi.org/10.1287/moor.2023.0092), *Mathematics of Operations Research* 50 (2025), 2199–2225, proved RI-best for pairwise exchange and for the ordinary core without bans. We rely on the source's description of this paper.

## Known in substance: result 2

Result 2 says that a ban that always leaves a unique strong core preserves respecting improvement. It follows from two theorems.

1. **Koji Takamiya**, [On strategy-proofness and essentially single-valued cores: A converse result](https://doi.org/10.1007/s003550200169), *Social Choice and Welfare* 20 (2003), 77–83. If the core is essentially single-valued, choosing from it is strategy-proof, and for strict preferences even coalition strategy-proof.
2. **Lars Ehlers**, [Respecting Improvement in Markets with Indivisible Goods](https://doi.org/10.1287/mnsc.2025.00052), *Management Science* (2026), [working paper 2023](https://doi.org/10.2139/ssrn.4581876). On the strict domain, with any set of feasible matchings, individual rationality, strategy-proofness and nonbossiness imply respecting improvement.

Take the allocations made of legal cycles as the feasible set. We found no source that states the corollary in these words, but it is not a new theorem. We read both papers only as abstracts. Our proof is direct and does not use them.

## Which restrictions force a single stable outcome?

* **Szilvia Pápai**, [Unique stability in simple coalition formation games](https://doi.org/10.1016/j.geb.2003.09.004), *Games and Economic Behavior* 48 (2004), 337–354, is the closest ancestor of this question. If only certain coalitions may form, there is a unique stable outcome for all preferences exactly when the coalitions are "single-lapping", a kind of tree condition. We read the [working paper of 2000](http://fmwww.bc.edu/RePEc/es2000/1537.pdf). There agents rank coalitions. In a housing market they rank only the object they receive, so the theorem does not carry over: the hub family is not single-lapping. The paper does not discuss respecting improvement.
* **Szilvia Pápai**, [Exchange in a general market with indivisible goods](https://doi.org/10.1016/j.jet.2005.05.012), *Journal of Economic Theory* 132 (2007), 208–235, restricts trades so that the core is unique. **We could not get the full text.** It may contain the uniqueness of the core for our hub family, so we claim nothing new about that family.
* **Tayfun Sönmez**, [Strategy-proofness and Essentially Single-valued Cores](https://doi.org/10.1111/1468-0262.00044), *Econometrica* 67 (1999), 677–689. It implies that a ban that sometimes gives two core allocations admits no individually rational, efficient and strategy-proof rule. This is the counterpart, for incentives, of the failures shown here. It does not give a failure of respecting improvement. See also [Ehlers (2018)](https://doi.org/10.1016/j.jet.2018.04.008).

## Other restrictions in housing markets

* **Ildikó Schlotter and Lydia Mirabel Mendoza-Cadena**, [The strong core of housing markets with partial order preferences](https://doi.org/10.1016/j.jmateco.2026.103288) (2026, [arXiv:2501.15834](https://arxiv.org/abs/2501.15834)), treat forbidden and forced *arcs*, and respecting improvement for partial orders. Banning an arc removes every cycle through it. This differs from banning one cycle.
* **Özgün Ekici and M. Bumin Yenmez**, [Exchange rights and vacancy priorities](https://arxiv.org/abs/2611.27684) (20 November 2026), study reassignment when only certain pairs of agents may exchange. The permitted pairs form a graph. Without vacancies, top trading cycles on this graph is the only rule with three properties, one of them strategy-proofness, exactly when the graph has no even hole (Corollary 2(ii) there). An even hole is a cycle of even length, at least four, without shortcuts. So here too the shape of a graph of permitted pairwise exchanges decides. But the paper is about strategy-proof rules and not about respecting improvement, and cycles are not banned one by one: a cycle is allowed exactly when all its steps are.
* **Minoru Kitahara and Hiroshi Uno**, [Complete Exchange Mechanisms](https://arxiv.org/abs/2511.11278) (2025), study respecting improvement when nobody may keep their own object.
* **Yuji Fujinaka and Takuma Wakayama**, [Endowments-swapping-proofness in housing markets with exchange constraints](https://doi.org/10.1007/s00355-026-01686-2) (December 2026), limit the number of agents in an exchange and study a different axiom.
* **Antonio Nicolò and Carmelo Rodríguez-Álvarez**, [Incentive compatibility and feasibility constraints in housing markets](https://doi.org/10.1007/s00355-012-0698-7), *Social Choice and Welfare* 41 (2013), 625–635, prove impossibilities for incentives under limits on the numbers of agents and objects.
* **Mustafa Oğuz Afacan**, [Matching with restricted trade](https://doi.org/10.1007/s00182-019-00667-3), *International Journal of Game Theory* 48 (2019), 957–977, and **Marek Pycia**, [Swaps on Networks](https://doi.org/10.2139/ssrn.2735524) (2016), restrict which trades are allowed, in the second case by a network. We know the second only through the first.
* **Özgün Ekici and M. Bumin Yenmez**, [Minimally rational reallocation of objects](https://arxiv.org/abs/2609.28174) (2026), rule out strategy-proof rules under a limit on the length of cycles. **Joseph Root and David S. Ahn**, [Incentives and Efficiency in Constrained Allocation Mechanisms](https://arxiv.org/abs/2006.06776) (2020), treat group strategy-proof rules under arbitrary constraints.
* **Bettina Klaus, Flip Klijn and Jay Sethuraman**, [A characterization of the top-trading-cycles mechanism for housing markets via respecting-improvement](https://doi.org/10.1016/j.econlet.2024.112145), *Economics Letters* 247 (2025), 112145, have no restrictions on trades.

## Results 1, 3 and 4

For "all other bans fail" in results 1 and 4, and for one banned swap in result 3, nothing was found in the sources that could be searched: arXiv, Crossref, DataCite, Zenodo, the titles of the 17 works that Semantic Scholar lists as citing the source, OEIS, and the page addresses of three trackers of solved problems.

## The theorems for every number of agents

For "all other bans fail" in Theorems 33, 9 and 20 and their corollaries, and for the case of seven agents, nothing was found on 23 December 2026. The places searched were arXiv, DataCite (by the DOI of the source and by words), the ten works that OpenCitations lists as citing the source (Crossref counts twelve), and the address lists of mathdiscoveries.org, aiproofwatch.com and lefttosolve.com.

## Limits of the search

**Searched only briefly:** GitHub, with two short code searches (the topic, and the authors' names). They found entries for the source paper's other open question, whether the best core allotment respects improvement without bans, which Schlotter, Biró and Fleiner answered, and nothing on banned cycles.

**Not searched:** issue 596 of Matheconlib and Lean repositories; MathOverflow and Stack Exchange; the general web; OpenAlex's list of citing works; MathDB (it refused access); hexagonmath.org beyond its list of addresses; LuminaBench; theses.

**Not read in full:** Pápai 2007; the journal version of Pápai 2004; Takamiya 2003; Ehlers 2026; Schlotter, Biró and Fleiner. An unpublished paper by Pápai, *Unique Cores in General Matching*, is listed in an old CV. We found no copy, and it could bear on the hub family.

**Not identified:** eight of the works that cite the source are known to us only by their numbers. We did not find out what they say: 10.1016/j.ejor.2025.12.046, 10.1016/j.ejor.2025.02.014, 10.1016/j.ejor.2025.08.059, 10.1038/s41598-025-27985-9, 10.65109/rtnx9535, 10.1007/s10100-023-00898-6, 10.1016/j.disopt.2024.100835, 10.2139/ssrn.5432742.

**Not searched for the theorems for every number of agents:** GitHub beyond the short searches above, the list of citing works at Semantic Scholar (it refused access), OpenAlex, MathOverflow and Stack Exchange, OEIS, the contents of Zenodo files, isitsolved.com, mathdb.com, the general web and theses. Another working paper by Pápai, *Balanced Exchange in a Multi-Unit Shapley-Scarf Market*, is known to us only by its title.

There was no separate search for [other-readings.md](other-readings.md). There was also none for the newest part, Theorem 33 and sections 8 to 10 of [every-n.md](every-n.md). When the search of 23 December 2026 was made, the statement was known only for cycles of length at most 4 (Theorem 5). The question is the same, so that search covers it, but nobody looked for Rule K or for the two families with seven agents.
