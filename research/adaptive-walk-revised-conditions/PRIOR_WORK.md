# Prior work

Checked 22 December 2026. We found no earlier settlement of Rosenberg's revised statement on p. 22. OpenAlex refused its citation list, and we could account for 12 of its 14 citing papers in other ways, so this is evidence about priority, not proof. The pieces of the construction are mostly known, as follows.

## Adaptive walks

* [Orr (2003)](https://doi.org/10.1006/jtbi.2003.3161) proposed the original bound. [Rosenberg (2005)](https://rosenberglab.stanford.edu/papers/adaptive.pdf#page=4) refuted it. His Lemma 2 (p. 20) says that the mean is at least one minus the fraction of peaks, which gives our lower bound of one. His Proposition 5 colors words by a sum modulo the alphabet size and puts every other word one step from a peak. His peak fraction stays constant.
* [Park, Neidhart and Krug (arXiv:1507.03511), p. 11](https://arxiv.org/pdf/1507.03511#page=11) discuss random starts and unequal marginals. Their example does not settle the revision.
* [Srivastava, Bank, Krug and Das (arXiv:2604.17036)](https://arxiv.org/pdf/2604.17036#page=21) review Rosenberg's example and give no resolution that we found.

## Peak sets from codes

* Independent dominating sets with exactly our peak fraction, 2^(−⌊log₂(n+1)⌋), are in [Donovan, Grannell and Yazıcı](https://doi.org/10.1007/s10623-023-01314-5), Theorems 2.5–2.6 and Corollary 5.2. Repeating a column of the check matrix is an operation of [Quistorff](https://eudml.org/serve/228842/accessibleLayeredPdf/0#page=8).
* The coloring in which every closed neighborhood contains each color once is in [Chen, Kim, Tait and Verstraete (arXiv:1404.6278), §2](https://arxiv.org/pdf/1404.6278#page=6).
* Colorings in which every closed neighborhood sees every color are the fall colorings of [Laskar and Lyle](https://doi.org/10.1016/j.dam.2008.03.003).

What we believe is new is the use of these sets as fitness landscapes meeting all three of Rosenberg's conditions: the random shift, the shared term that makes adjacent fitnesses positively correlated, and the conclusion that the revised bound fails.

## Where we looked

Semantic Scholar, OpenCitations, Europe PMC, Crossref, arXiv, DataCite, Zenodo, OEIS, MathOverflow, Is It Solved, Left to Solve and its boards, author pages, and public GitHub collections of AI-generated results.
