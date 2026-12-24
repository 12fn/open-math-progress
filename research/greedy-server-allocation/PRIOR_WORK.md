# Prior work and credit

We found no earlier proof or counterexample in the works citing the 1988 paper, screened by title and abstract, as of 24 December 2026. This says what a limited search found. It is not a claim that nothing exists. The books that are most likely to comment on the conjecture were not read.

## The question

* **J. G. Shanthikumar and D. D. Yao**, *On Server Allocation in Multiple Center Manufacturing Systems*, *Operations Research* 36(2) (1988), 333–342, [doi:10.1287/opre.36.2.333](https://doi.org/10.1287/opre.36.2.333). They developed the greedy rule for closed networks and proved it optimal for two centres. The abstract adds: "in the general case, its optimality remains a conjecture". (Abstract only. We do not know how the paper treats ties or limits on the number of servers.)
* **Y. Deng, A. Gupta and N. B. Shroff**, *Fleet sizing and charger allocation in electric vehicle sharing systems*, *IFAC Journal of Systems and Control* 22 (2022), 100210, [doi:10.1016/j.ifacsc.2022.100210](https://doi.org/10.1016/j.ifacsc.2022.100210), [arXiv 2007.06687](https://arxiv.org/abs/2007.06687). They applied the rule to the placing of chargers and added a price per charger. They say that the general case is still a conjecture. We take the rule in their form. Theorem 9 of the arXiv version states that the greedy rule with a stopping test is optimal for two stations. Our example with five vehicles does not agree with it. The statement for each fixed number of chargers is not affected. (arXiv version read in full, journal version not read.)

## Closest work on closed networks

* **J. G. Shanthikumar and D. D. Yao**, *The effect of increasing service rates in a closed queueing network*, *Journal of Applied Probability* 23(2) (1986), 474–483, [doi:10.2307/3214188](https://doi.org/10.2307/3214188), and *Second-Order Properties of the Throughput of a Closed Queueing Network*, *Mathematics of Operations Research* 13(3) (1988), 524–534, [doi:10.1287/moor.13.3.524](https://doi.org/10.1287/moor.13.3.524). Our comparison lemma is a version of the likelihood-ratio and log-concavity arguments of these papers. We use it as a tool and do not count it as a result. (Abstracts only.)
* **J. G. Shanthikumar and D. D. Yao**, *Optimal Server Allocation in a System of Multi-Server Stations*, *Management Science* 33(9) (1987), 1173–1180, [doi:10.1287/mnsc.33.9.1173](https://doi.org/10.1287/mnsc.33.9.1173). The throughput is increasing and concave in the number of servers of one station. (Abstract only.)
* **Y. Dallery and K. E. Stecke**, *On the Optimal Allocation of Servers and Workloads in Closed Queueing Networks*, *Operations Research* 38(4) (1990), 694–703, [doi:10.1287/opre.38.4.694](https://doi.org/10.1287/opre.38.4.694). It may contain our result for equal workloads. (Abstract only.)
* **P. Kouvelis and H. L. Lee**, *IIE Transactions* 27(1) (1995), 1–8, [doi:10.1080/07408179508936712](https://doi.org/10.1080/07408179508936712), and **H. F. Lee**, *IIE Transactions* 31(10) (1999), 965–976, [doi:10.1080/07408179908969897](https://doi.org/10.1080/07408179908969897). Related allocation problems. (Abstracts only.)
* **S. Kang**, *Quasi-convexity of the base stock cost in product-form production networks with lost sales*, Zenodo, 23 December 2026, [doi:10.5281/zenodo.25555961](https://doi.org/10.5281/zenodo.25555961). A different question for a related kind of network. (Abstract only, not checked by us.)

## Open networks

* **O. J. Boxma, A. H. G. Rinnooy Kan and M. van Vliet**, *Machine allocation problems in manufacturing networks*, *European Journal of Operational Research* 45(1) (1990), 47–54, [doi:10.1016/0377-2217(90)90155-5](https://doi.org/10.1016/0377-2217%2890%2990155-5). For open networks, marginal analysis minimises the work in process for a fixed number of servers. (Read in part.)
* **J. B. G. Frenk, M. Labbé, M. van Vliet and S. Zhang**, *Improved Algorithms for Machine Allocation in Manufacturing Systems*, *Operations Research* 42(3) (1994), 523–530, [doi:10.1287/opre.42.3.523](https://doi.org/10.1287/opre.42.3.523). Greedy algorithms with ratios 2 and 3/2 for the *cost* of the servers when the work in process is limited. So a factor of two for a related greedy rule was known in 1994. Our factor of two concerns another quantity, the throughput in the averaged model. Neither result bounds the loss in the closed network. (Read in part.)

## Known before, and added here

| Part | Known before | Added here, as far as we found |
|---|---|---|
| Two stations | Theorem of 1988 | A written proof, which may follow the original one |
| One or two jobs | Easy | A short proof |
| Three or more stations and jobs | Conjectured | Counterexamples for every pair of sizes |
| Many jobs, workloads and machines fixed | Nothing found | The rule is optimal from some number of jobs on, not uniformly |
| Size of the loss | Nothing found | At least $`1/19`$ in the limit, and a case with 4.0936 % |
| Equal workloads | May be known | A proof |
| Stopping when profit no longer rises | Theorem 9 of arXiv 2007.06687 states optimality for two stations | An example that does not agree with it, and an unbounded factor |
| Averaged model | Results for other goals in open networks | At least half of the best rate |
| Comparison lemma | Known technique | The wording only |

## Limits of the search

* **Searched:** works that cite the 1988 paper, the 1986 to 1988 papers of the same authors, Boxma and others, Frenk and others, Dallery and Stecke, and Deng and others (OpenCitations and OpenAlex), screened by title and, where there was one, by abstract; Crossref and DataCite by author and topic; a few public lists of problems solved with AI.
* **GitHub:** not searched yet.
* **Not opened:** the 1988 paper in full; H. Chen and D. D. Yao, *Fundamentals of Queueing Networks* (2001), [doi:10.1007/978-1-4757-5301-1](https://doi.org/10.1007/978-1-4757-5301-1); J. A. Buzacott and J. G. Shanthikumar, *Stochastic Models of Manufacturing Systems* (1993); Dallery and Stecke (1990) in full; the journal version of Deng, Gupta and Shroff; J. A. Buzacott, J. G. Shanthikumar and D. D. Yao, *Jackson Network Models of Manufacturing Systems* (1994), [doi:10.1007/978-1-4612-2670-3_1](https://doi.org/10.1007/978-1-4612-2670-3_1); *Work-Load and Server Allocation Problems* (2009), [doi:10.1007/978-0-387-89494-2_4](https://doi.org/10.1007/978-0-387-89494-2_4); a survey by Hsu, Tapiero and Lin (1993), whose site refused access; and the full texts marked "abstract only" above.
* **Not searched:** OEIS, home pages of the authors, Zenodo directly (only through DataCite), and some other sites. Topic searches in DataCite were read only to the first page, one batch of Crossref results was cut off and its middle not seen, topic searches in OpenAlex did not run, and some lists of citing works were screened by title or keyword only.
