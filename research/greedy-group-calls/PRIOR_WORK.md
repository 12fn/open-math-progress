# Prior work and credit

This is a short version of searches made by AI agents in December 2026. No human expert has checked it. **We found no earlier proof of the conjecture for calls of three or more people.** We do not claim to be first.

## The source

The problem, the case $`k=2`$, and the case $`m(k-1)\le n-1`$ for every $`k`$ are due to Kada K. Williams, *Greedy gossiping*, [Congressus Numerantium 238 (2026), 113–121](https://doi.org/10.61091/cn238-05); preprint [arXiv:2506.17804](https://arxiv.org/abs/2506.17804) (2025). We read the text on the journal page and version 1 of the preprint.

The conjecture is Conjecture 3.2 in the journal and Conjecture 8 in the preprint:

> Let n dons gossip in conference calls of k people. Let m be a fixed number of calls, less than the minimal number of calls needed for all the dons to know all the gossip. Then the number of items they know is maximal when every call maximises the amount of new gossip overheard.

* **Two people per call.** Theorem 1.1 in the journal, Theorem 1 in the preprint, for $`0\le m\le2n-5`$.
* **The easy range for every $`k`$.** The journal version says right after Conjecture 3.2: "We find Conjecture 3.2 plausible because it holds whenever $`m(k-1)\le n-1`$." It is deduced there from a generalisation of Lemma 2.2. The first referee did not find this in version 1 of the preprint, whose Lemma 2 is for two people. This explains a remark in the [report](audit/AUDIT.md), which was written without the journal version.
* **The question was still open in the thesis.** Kada Williams, *Hypercube Inequalities and Other Combinatorial Results*, PhD thesis, Cambridge ([doi:10.17863/CAM.131450](https://doi.org/10.17863/CAM.131450)), raises it again as Question 7.3.1. We read parts of chapter 7.

Two steps of our proof generalise lemmas of this paper. Lemma 5 is Lemma 2.3 of the journal version for $`k=2`$, and Lemma 6 is Lemma 2.4 for $`k=2`$. The thesis credits both to Baker and Shostak: B. S. Baker and R. E. Shostak, *Gossips and telephones*, [Discrete Mathematics 2 (1972), 191–193](https://doi.org/10.1016/0012-365X%2872%2990001-5), not opened by us.

## The least number of calls

The least number of $`k`$-person calls that informs everybody was found by Kenneth Lebensold, *Efficient communication by phone calls*, [Studies in Applied Mathematics 52(4) (1973), 345–358](https://doi.org/10.1002/sapm1973524345), with a simpler proof by D. J. Kleitman and J. B. Shearer, *Further gossip problems*, [Discrete Mathematics 30(2) (1980), 151–156](https://doi.org/10.1016/0012-365X%2880%2990116-8). In our notation it is $`2g-2`$ if $`g\ge r+2`$ and $`2g-1`$ otherwise. So $`2g-3`$ calls never suffice.

We read only the abstracts, and the formula as the thesis of Williams quotes it. The translation into $`g`$ and $`r`$ is ours; `checks/check_statements.py` compares the two forms. Williams names Kleitman and Shearer for calls between $`k`$ people. Our proof does not use this result. Section 6 of [proof.md](proof.md) says which parts of it are proved there on the way.

## Result by result

| Result here | What was known |
|---|---|
| Greedy is best while $`m`$ calls are too few to inform everybody, every $`k`$ | Conjectured by Williams. Known for $`k=2`$ and for $`m(k-1)\le n-1`$. We found no earlier proof for the rest. |
| Formula for the largest total | For $`k=2`$ in the paper of Williams. For $`k\ge3`$ nothing earlier found. |
| At $`m=2g-2`$ a schedule informs everybody or misses at least $`r^2`$ pairs | Nothing earlier found. |
| Greedy is best also if calls of at most $`k`$ people are allowed, while $`m`$ calls are too few to inform everybody | Nothing earlier found. It follows from the theorem in a few lines. |
| $`2g-2`$ calls suffice if $`g\ge r+2`$ | **Known:** Lebensold; Kleitman and Shearer. We give a construction. |
| The final state of the best plans at $`m=2g-2`$ | **No separate search was made** for $`k\ge3`$. |

## Neighbouring work

* **Two-person calls, all best schedules.** Zixuan He, *Temporal structure of optimal greedy gossip schedules* (15 December 2026), [doi:10.5281/zenodo.25216045](https://doi.org/10.5281/zenodo.25216045), claims an answer to Problem 3.1 of Williams and a description of all optimal schedules. We read only the abstract and have not checked these claims.
* **Two-person calls, temporal graphs.** Thomas Bellitto and others, *Satisfying Reachability Requests via Undirected Temporal Graphs*, [arXiv:2612.32666](https://arxiv.org/abs/2612.32666) (22 December 2026), cites Williams and restates the theorem for two people. It has no group calls.
* **A Lean statement of the conjecture.** The collection formal-papers-2025 of Google DeepMind states the conjecture for every greedy sequence, under the name `SimpleGraph.ConferenceGreedyGossipConjecture`. According to its README it proves the cases $`m=0`$, $`m=1`$, and $`k=2`$ for $`m\le2n-5`$. The Lean code is AI-generated. We read only the README, not the Lean text.
* **A different aim.** How many two-person calls leave everybody with at least a given number of items is studied by Gerard J. Chang and Yuh-Jiuan Tsay, *The partial gossiping problem*, [Discrete Mathematics 148 (1996), 9–14](https://doi.org/10.1016/0012-365X%2894%2900257-J). K. Kokhas and O. Bursian, *The partial gossip problem revisited*, [arXiv:2602.11827](https://arxiv.org/abs/2602.11827), correct the proof.
* **Conference calls.** Arthur L. Liestman and Dana Richards, *Toward optimal gossiping schemes with conference calls*, [Discrete Applied Mathematics 7(2) (1984), 183–189](https://doi.org/10.1016/0166-218X%2884%2990065-9), known to us by title. Ákos Seress, *Quick gossiping by conference calls*, [SIAM Journal on Discrete Mathematics 1(1) (1988), 109–120](https://doi.org/10.1137/0401013), known to us by abstract.

## Not opened and not searched

* **The main risk.** These works may contain something close, and we did not read them: Roger Labahn, *Information flows on hypergraphs*, [Discrete Mathematics 113 (1993), 71–97](https://doi.org/10.1016/0012-365X%2893%2990509-R); Liestman and Richards (1984); S. M. Hedetniemi, S. T. Hedetniemi and A. L. Liestman, *A survey of gossiping and broadcasting in communication networks*, [Networks 18(4) (1988), 319–349](https://doi.org/10.1002/net.3230180406); Dana Richards and A. L. Liestman, *Generalizations of broadcasting and gossiping*, [Networks 18(2) (1988), 125–138](https://doi.org/10.1002/net.3230180205) (abstract only); David Liben-Nowell, *Gossip is synteny*, [Journal of Algorithms 43(2) (2002), 264–283](https://doi.org/10.1016/S0196-6774%2802%2900006-8) (title only).
* **Also not opened:** Lebensold, Kleitman and Shearer, Baker and Shostak, Chang and Tsay, Seress, and the full text of He.
* **Searched:** DataCite, Crossref, works that cite the source in Semantic Scholar and in OpenAlex (two there on 24 December 2026, both named above), Europe PMC, arXiv, the journal page, the Cambridge repository and MathWorld.
* **Not searched:** Zenodo itself, the publishers' own sites, MathOverflow and Mathematics Stack Exchange, OEIS and Hugging Face.
* **GitHub:** one search of issues and pull requests on 24 December 2026, by the arXiv number of the source (2506.17804): none. A code search timed out. We also read the README of the DeepMind collection named above.
