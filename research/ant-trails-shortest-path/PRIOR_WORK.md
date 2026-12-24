# Prior work and credit

*AI-generated, no human review.* Three separate AI audits searched for earlier work on 24 December 2026 (UTC). The second one covered Theorems L and N, and also L′, S1 to S3, R and T. The third one covered N, N′, P, Q, R and T. They judged novelty only, not the proofs. In the places we searched we found no earlier proof or refutation; three possibly related papers could not be opened: Kolavali and Bhatnagar 2009, Borkar and Das 2008, and Makowski 2008 (see the end of this page). "Not found" means not found in the places listed below. It is not a proof of absence, and we do not claim to be the first.

## The source

S. Garg, K. Shiragur, D. M. Gordon and M. Charikar, "Distributed algorithms from arboreal ants for the shortest path problem", PNAS 2023, [doi:10.1073/pnas.2207959120](https://doi.org/10.1073/pnas.2207959120); [arXiv:2011.14722](https://arxiv.org/abs/2011.14722) (version 3). We read the main text and the appendix on simulations. The proofs in the appendix were not checked line by line.

* Theorem 1: two parallel paths, constant inflow at both ends, convergence to the path with less leakage. Theorem 2: two parallel paths, no leakage, inflow growing by a factor or by a fixed amount, convergence to the shorter path.
* Conjecture 1 in PNAS: "The provable convergence results in Theorems 1 and 2 hold for general graphs." (The arXiv version prints "Theorem 1 and 2".) The authors offered it on the basis of simulations. Growth by a fixed amount was not among these.
* Nothing on this page contradicts a theorem or a simulation in the paper.

## What was found, claim by claim

| Claim on this page | Result of the search |
|---|---|
| Convergence for every $`\delta`$ if the best path meets the rest only at s and d (constant inflow, and multiplicative growth) | Known for two parallel paths: Theorems 1 and 2 of the source. Not found beyond that. |
| The same for additive growth, if the rest is acyclic | Known for two parallel paths: Theorem 2 of the source. Not found beyond that. |
| Convergence with constant inflow if every directed cycle loses something and $`\delta`$ is near 1 | Not found, apart from two parallel paths. |
| All steady states, and only the one on the unique best path is stable | Not found for this model. |
| Failure under additive growth on a graph with a pair of opposite edges | Not found for this model. Counterexamples exist for a different ant model, see below. |
| Failure with constant inflow and a directed cycle of exactly zero loss | Not found. |
| Failure with constant inflow and a directed cycle that loses ants ([Theorem L](proof-lossy-cycle.md)) | Not found for this model. |
| Failure under multiplicative growth with a factor close to 1, on a graph with a pair of opposite edges ([Theorem N](proof-multiplicative.md)) | Not found for this model. After rescaling it is a close relative of Theorem L, with the same mechanism. |
| Convergence on blocks in series with unbranched bypasses, for all three kinds of inflow, if evaporation is slow ([Theorem P](proof-no-cycles.md#p-blocks-in-series-small-evaporation-any-losses)) | Not found for this model with two or more blocks. For two parallel paths it is the source's theorem, for every $`\delta`$. In a different model without evaporation the analogous theorem is known for all series-parallel graphs, a larger class (Kious, Mailler and Schapira, see below). |
| Convergence with constant inflow when the bypasses may branch ([Theorems S1 to S3](proof-no-cycles.md#s-bypasses-that-may-branch)) | Not found beyond two parallel paths. |
| Failure on a long directed cycle visited by two bunches of ants, with faster growth or more loss ([Theorem Q](proof-long-cycle-and-empty-starts.md#q-a-long-cycle-visited-by-two-bunches)) | Not found for this model. Its two halves are linked by rescaling. Reinforced walks that settle on a small set of vertices are known in a different model (Le Goff and Raimond, see below). |
| The traps of L and N from starts without ants inside ([Theorems L′ and N′](proof-long-cycle-and-empty-starts.md#l-the-trap-of-theorem-l-from-a-start-without-ants)) | Not found for this model. They are sharper forms of L and N, not separate discoveries. |
| Tied paths without directed cycles: states with every edge in use attract nearby starts ([Theorem R](proof-no-cycles.md#r-tied-paths)) | Not found for this model. In the random-walk model of Kious, Mailler and Schapira tied shortest paths are known to keep random positive shares. |
| With a periodic inflow at one end the worse of two paths can stay in use ([Theorem T](proof-no-cycles.md#t-an-inflow-that-varies-periodically)) | Not found. |
| The mechanism: ants in a pair of opposite edges arrive in turn and starve the best path | Not found for this model. That simulated ants can go back and forth along one edge was seen in 2018 in another model, see below. |

The multiplicative half of the first row follows from the constant-inflow half by rescaling. It is a corollary.

## Credit

* The model, the two-path theorems and the conjecture are due to S. Garg, K. Shiragur, D. M. Gordon and M. Charikar (PNAS 2023, [doi:10.1073/pnas.2207959120](https://doi.org/10.1073/pnas.2207959120); [arXiv:2011.14722](https://arxiv.org/abs/2011.14722)), who proved convergence for two parallel paths and conjectured it for general graphs.
* An earlier version appeared at ITCS 2021 ([doi:10.4230/LIPIcs.ITCS.2021.85](https://doi.org/10.4230/LIPIcs.ITCS.2021.85)).
* For two parallel paths our convergence results are theirs; what we add is the general remainder of the graph, under the hypotheses stated.
* On Theorem P: for two parallel paths convergence is their theorem, for every evaporation rate; ours concerns several blocks in series and needs slow evaporation.
* Our counterexamples need a directed cycle and particular starts. They do not concern graphs without directed cycles, and they do not contradict the simulations in the paper, which started without ants inside and with pheromone at most 1.
* Growing inflow was multiplicative in those simulations, with the factor 1.1 at $`\delta=0.9`$. That is far outside the range of Theorem N, but only just outside the range of Corollary Q1 (0.121 against 0.1). The simulated losses, drawn between 0 and 0.1, may lie inside the range of Corollary Q2. What separates Theorem Q from the simulations is the start and the long cycle.
* That simulated ants without a one-step memory can go back and forth along one edge was observed by A. Chandrasekhar, D. M. Gordon and S. Navlakha (Scientific Reports 2018, [doi:10.1038/s41598-018-27160-3](https://doi.org/10.1038/s41598-018-27160-3)) in a different model.
* The paper motivates directed edges by ants moving away from a terminal, but its simulations include graphs whose edges can be used both ways. We read "general graphs" in that wider sense.
* Ant colony optimisation has its own notion of misleading instances (C. Blum and M. Dorigo, [doi:10.1109/tevc.2004.841688](https://doi.org/10.1109/tevc.2004.841688)). It concerns algorithms that sample solutions, not flows.
* A. Valentine, D. M. Gordon and A. Bizyaeva (CDC 2025, [doi:10.1109/cdc57313.2025.11312995](https://doi.org/10.1109/cdc57313.2025.11312995); [arXiv:2504.11551](https://arxiv.org/abs/2504.11551)) study oscillations of the flow at a nest in a related model without a graph.
* In a different model, where single random walkers reinforce their loop-erased paths and nothing evaporates, D. Kious, C. Mailler and B. Schapira proved that the shortest paths are found on every series-parallel graph ([doi:10.1214/21-AAP1777](https://doi.org/10.1214/21-AAP1777); [arXiv:2010.04820](https://arxiv.org/abs/2010.04820)), a larger class than ours. With a different reinforcement rule the same authors showed that the shortest path can be missed ([doi:10.5802/jep.188](https://doi.org/10.5802/jep.188); [arXiv:2106.10559](https://arxiv.org/abs/2106.10559)).
* Convergence under slow updating on networks without cycles has a parallel in traffic models (G. Como, K. Savla, D. Acemoglu, M. A. Dahleh and E. Frazzoli, [arXiv:1101.2220](https://arxiv.org/abs/1101.2220)).
* That a reinforced walk can settle on a small set of vertices was proved by L. Le Goff and O. Raimond for a non-backtracking walk with stronger than linear reinforcement ([arXiv:1506.01239](https://arxiv.org/abs/1506.01239)).
* For the loop-erased version of that model, counterexamples are reported by Y. Shmalo ([doi:10.5281/zenodo.24368659](https://doi.org/10.5281/zenodo.24368659)) and Z. He ([doi:10.5281/zenodo.24767339](https://doi.org/10.5281/zenodo.24767339)). We have not checked either, and neither is known to us to be peer reviewed.
* For Physarum dynamics, where a potential on the whole network drives the flow, V. Bonifaci, K. Mehlhorn and G. Varma proved convergence to shortest paths on every network ([doi:10.1016/j.jtbi.2012.06.017](https://doi.org/10.1016/j.jtbi.2012.06.017)).
* P. Purkayastha and J. S. Baras analysed a delay-based ant routing rule on acyclic networks ([doi:10.1145/2451248.2451251](https://doi.org/10.1145/2451248.2451251)).

**How much of these we read.** Garg et al.: as stated above. The ITCS version: the extended abstract. Valentine et al.: model and theorem statements in the arXiv text, not the IEEE version. The two papers of Kious et al.: introduction and statements in the arXiv versions; the proofs were not checked. Chandrasekhar et al.: the relevant passages, found by keyword; not the supplement. **Only the abstract:** Blum and Dorigo, Shmalo, He, Bonifaci et al., Purkayastha and Baras, Como et al., and Le Goff and Raimond.

## Where we looked

DataCite, Crossref and Europe PMC by title, topic and author; the works that cite the source, in OpenAlex, OpenCitations and Crossref; Gordon's web pages; names of models and data sets on Hugging Face; and a few sites that collect AI-written mathematics. For the new results DataCite, Crossref and Europe PMC were searched again, by topic and by author, and the works that cite the source in OpenCitations.

## Not opened and not searched

* **Citing works.** OpenAlex lists 14 works that cite the PNAS paper. They were judged by title, and by abstract where there was one; for three there was only a title. None proves or refutes anything on general graphs. Semantic Scholar did not answer that day.
* **Older texts on simple ant colony algorithms** could not be opened. An earlier remark close to our mechanism is most likely there.
* **Not read:** Kolavali and Bhatnagar 2009, "Ant Colony Optimization Algorithms for Shortest Path Problems" ([doi:10.1007/978-3-642-00393-6_5](https://doi.org/10.1007/978-3-642-00393-6_5)). No abstract was available to us. It is the likeliest place for an overlap with Theorem P that we have not seen.
* **Not read:** the abstract of Borkar and Das 2008 ([doi:10.1007/s11721-008-0024-2](https://doi.org/10.1007/s11721-008-0024-2)), which we know by title only. It is about ant algorithms and may be close. The same holds for Makowski 2008 ([doi:10.1007/978-3-540-87527-7_15](https://doi.org/10.1007/978-3-540-87527-7_15)).
* **Not found or not opened:** the doctoral theses of Garg and Shiragur, and the web pages of Garg, Shiragur and Charikar.
* **Not searched:** MathOverflow, DBLP, the arXiv listings, isitsolved.com, mathdb.com, and papers on Hugging Face. The large literatures on routing games and on urn models were searched only through the services above.
* **GitHub:** one code search on 24 December 2026, by the arXiv number of the source (2011.14722): 65 files, the first eight looked at by name. They are paper listings and unrelated data.
* **GitHub, by topic:** four code searches on 24 December 2026, for `pheromone "series-parallel" convergence` (59 hits), `"ant trail" "directed cycle"` (21), `"ant mill" pheromone proof` (56) and `"periodic inflow" pheromone` (none). The first eight hits of each were looked at by name: paper lists, word lists, games, notes on animals. None is about these results. The other hits were not looked at.
