# Prior work and credit

Checked 22 December 2026, starting from an earlier literature search made for this project. No earlier publication of the eight-type example or the fixed-type growth result surfaced. The referee's own search found no earlier disproof either. Not finding a result is not proof that it is new, and we do not claim to be first.

## Credits

* **The source.** [Freixas and Kurz](https://arxiv.org/abs/1103.0868), version 2 of 22 November 2013, state the conjecture on [page 14](https://arxiv.org/pdf/1103.0868#page=14). There is also a [UPC copy](https://upcommons.upc.edu/server/api/core/bitstreams/97f60461-1a28-4f3e-ac76-a09e3099b065/content#page=14) and the [journal publication](https://doi.org/10.1016/j.mathsocsci.2013.10.005). Read literally, the bound is zero for two types, which contradicts the existence of a representation. For two types this already follows from their [Theorem 4.1](https://arxiv.org/pdf/1103.0868#page=17). Our examples have five or more types.
* **The method.** [Their §3](https://arxiv.org/pdf/1103.0868#page=10) already has blocks of coprime sizes and a losing coalition one below the quota (Lemmas 3.2–3.3, Corollary 3.4), and changes the weights of individual voters by one while the blocks stay fixed (Propositions 3.6–3.7). Their section 3.3 also treats several weights and combinations close to the quota. Their [conclusion](https://arxiv.org/pdf/1103.0868#page=27) already claims games with arbitrarily many minimum-sum representations; there the number of types grows too, with $`k`$ representations on $`k+2`$ types. What we add is a third block, which opens long gaps in the possible block weights, the complete counts, and the growing family.
* **The examples.** The 45-voter example, ten of its optima and the three-block inequality come from a preliminary search for this project. The 20-voter example was found by the AI referee, as were the exact counts 9 and 1399 for the two further examples.
* **Counts for small games.** [Kurz's correction, Tables 2–3](https://epub.uni-bayreuth.de/id/eprint/3737/1/minimum_integer_representation_correction_pp.pdf#page=2) revises the [count of games with nine voters](https://arxiv.org/abs/1103.1445). Table 2 has games with four types and three representations, but there voters of the same type may get different weights. Table 3 requires equal weights within types. Its games without a unique representation have two, and five to nine types. Neither table contradicts the conjecture.

## Related work on other questions

* [Kaniovski and Kurz, p. 19](https://arxiv.org/pdf/1506.05963#page=19) recall that the representation is unique for up to two types and discuss three.
* [Molinero, Roura and Freixas](https://upcommons.upc.edu/server/api/core/bitstreams/796cb0f5-2030-40e4-b27f-053995cbbdb7/content#page=7) list ten-voter majority games with more than two minima when voters of the same type may get different weights. [Freixas and Molinero (2010)](https://doi.org/10.1080/10556780903057333) ask about games with more than two minima that treat types equally.
* [Kaniovski and Kurz](https://doi.org/10.1007/s10479-017-2672-3) study power indices that agree with a representation, using averages over representations. [Zixuan He, WRS-P008659](https://worldresearchstate.com/research/papers/WRS-P008659/) also studies an averaged index and starts from [another source](https://arxiv.org/abs/1405.0823).
* [Is It Solved claim 5658](https://isitsolved.com/claims/5658) concerns a different paper, by [Freixas, Freixas and Kurz](https://arxiv.org/abs/1603.00329).
* [Kvasov and Slinko](https://arxiv.org/abs/2612.30266) study compositions of games and almost homogeneous games.
* Fibonacci numbers already appear in [work on the design and number of voting structures](https://arxiv.org/abs/1401.8180). We use three consecutive ones as block sizes because of one identity.

## Limits of the search

* **Citing papers.** We screened the [RePEc list](https://ideas.repec.org/a/eee/matsoc/v67y2014icp9-22.html#cites) and the Semantic Scholar list by title. OpenAlex reports 32 citing papers but refused us its list. The referee could not open the Semantic Scholar or OpenAlex lists. The earlier search checked some records individually. We did not read every citing paper in full.
* **Repositories.** An exact title search in DataCite gave only the source, and two small Zenodo searches gave nothing. Other requests to both timed out or were refused.
* **Sequences and forums.** [OEIS](https://oeis.org/search?q=weighted+voting) gave nothing that matches. The closest entry is [A000617](https://oeis.org/A000617), on threshold functions. A MathOverflow phrase search gave no posts, and some later requests were blocked.
* **Collections of AI-produced mathematics.** Left to Solve, Is It Solved, VibeMathed, World Research State and public GitHub issue pages gave no matching claim. Work that is not indexed, or that uses other names, would be missed.
* **Not searched.** We have no record of searches in Google Scholar, MathSciNet or zbMATH. We read the conjecture in the arXiv versions and the university copy, not in the journal's typeset version.
