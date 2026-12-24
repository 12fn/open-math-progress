# Prior work and credit

*AI-generated, no human review.* Two separate AI audits searched for earlier work on 24 December 2026 (UTC), the second one for Theorems L and N. They judged novelty only, not the proofs. "Not found" means not found in the places listed below. It is not a proof of absence, and we do not claim to be the first.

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
| The mechanism: ants in a pair of opposite edges arrive in turn and starve the best path | Not found for this model. That simulated ants can go back and forth along one edge was seen in 2018 in another model, see below. |

The multiplicative half of the first row follows from the constant-inflow half by rescaling. It is a corollary.

## Credit

* The model, the two-path theorems and the conjecture are due to S. Garg, K. Shiragur, D. M. Gordon and M. Charikar (PNAS 2023, [doi:10.1073/pnas.2207959120](https://doi.org/10.1073/pnas.2207959120); [arXiv:2011.14722](https://arxiv.org/abs/2011.14722)), who proved convergence for two parallel paths and conjectured it for general graphs.
* An earlier version appeared at ITCS 2021 ([doi:10.4230/LIPIcs.ITCS.2021.85](https://doi.org/10.4230/LIPIcs.ITCS.2021.85)).
* For two parallel paths our convergence results are theirs; what we add is the general remainder of the graph, under the hypotheses stated.
* Our counterexamples need a pair of opposite edges. They do not concern acyclic graphs, and they do not contradict the simulations in the paper. Growing inflow was multiplicative there, with the factor 1.1 at $`\delta=0.9`$, far outside the range of Theorem N, and the starts were not of the special kind used here.
* That simulated ants without a one-step memory can go back and forth along one edge was observed by A. Chandrasekhar, D. M. Gordon and S. Navlakha (Scientific Reports 2018, [doi:10.1038/s41598-018-27160-3](https://doi.org/10.1038/s41598-018-27160-3)) in a different model.
* The paper motivates directed edges by ants moving away from a terminal, but its simulations include graphs whose edges can be used both ways. We read "general graphs" in that wider sense.
* Ant colony optimisation has its own notion of misleading instances (C. Blum and M. Dorigo, [doi:10.1109/tevc.2004.841688](https://doi.org/10.1109/tevc.2004.841688)). It concerns algorithms that sample solutions, not flows.
* A. Valentine, D. M. Gordon and A. Bizyaeva (CDC 2025, [doi:10.1109/cdc57313.2025.11312995](https://doi.org/10.1109/cdc57313.2025.11312995); [arXiv:2504.11551](https://arxiv.org/abs/2504.11551)) study oscillations of the flow at a nest in a related model without a graph.
* D. Kious, C. Mailler and B. Schapira study a different model, reinforced random walks without decay: shortest paths are found on series-parallel graphs ([doi:10.1214/21-AAP1777](https://doi.org/10.1214/21-AAP1777)), and the trace-reinforced version can miss them ([doi:10.5802/jep.188](https://doi.org/10.5802/jep.188)).
* For the loop-erased version of that model, counterexamples are reported by Y. Shmalo ([doi:10.5281/zenodo.24368659](https://doi.org/10.5281/zenodo.24368659)) and Z. He ([doi:10.5281/zenodo.24767339](https://doi.org/10.5281/zenodo.24767339)). We have not checked either, and neither is known to us to be peer reviewed.
* For Physarum dynamics, where a potential on the whole network drives the flow, V. Bonifaci, K. Mehlhorn and G. Varma proved convergence to shortest paths on every network ([doi:10.1016/j.jtbi.2012.06.017](https://doi.org/10.1016/j.jtbi.2012.06.017)).
* P. Purkayastha and J. S. Baras analysed a delay-based ant routing rule on acyclic networks ([doi:10.1145/2451248.2451251](https://doi.org/10.1145/2451248.2451251)).

**How much of these we read.** Garg et al.: as stated above. The ITCS version: the extended abstract. Valentine et al.: model and theorem statements in the arXiv text, not the IEEE version. The first paper of Kious et al.: the abstract and some passages. Chandrasekhar et al.: the relevant passages, found by keyword; not the supplement. **Only the abstract:** Blum and Dorigo, the second paper of Kious et al., Shmalo, He, Bonifaci et al., and Purkayastha and Baras.

## Where we looked

DataCite, Crossref and Europe PMC by title, topic and author; the works that cite the source, in OpenAlex, OpenCitations and Crossref; Gordon's web pages; names of models and data sets on Hugging Face; and a few sites that collect AI-written mathematics.

## Not opened and not searched

* **Citing works.** OpenAlex lists 14 works that cite the PNAS paper. They were judged by title, and by abstract where there was one; for three there was only a title. None proves or refutes anything on general graphs. Semantic Scholar did not answer that day.
* **Older texts on simple ant colony algorithms** could not be opened. An earlier remark close to our mechanism is most likely there.
* **Not read:** the abstract of Borkar and Das ([doi:10.1007/s11721-008-0024-2](https://doi.org/10.1007/s11721-008-0024-2)), which we know by title only. It is about ant algorithms and may be close. The same holds for Makowski ([doi:10.1007/978-3-540-87527-7_15](https://doi.org/10.1007/978-3-540-87527-7_15)).
* **Not found or not opened:** the doctoral theses of Garg and Shiragur, and the web pages of Garg, Shiragur and Charikar.
* **Not searched:** MathOverflow, DBLP, the arXiv listings, isitsolved.com, mathdb.com, and papers on Hugging Face. The large literatures on routing games and on urn models were searched only through the services above.
* **GitHub:** one code search on 24 December 2026, by the arXiv number of the source (2011.14722): 65 files, the first eight looked at by name. They are paper listings and unrelated data. No search by topic.
