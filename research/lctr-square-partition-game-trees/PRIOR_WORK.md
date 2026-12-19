# Prior-work check, 19 December 2026

**Finding.** I found no earlier solution in the material checked. This is a search report, not proof of priority. The supplied scout note (unpublished scout note) already outlines the main mathematical idea. It was checked against the original definitions and developed here with a strict comparison, equality case and formal proof.

## Versions and citations

The [arXiv history](https://arxiv.org/abs/2207.05599) ends at v2, 17 November 2023. I checked [v1, p. 21](https://arxiv.org/pdf/2207.05599v1#page=21) and [v2, p. 23](https://arxiv.org/pdf/2207.05599v2#page=23). The numbering changed from 25 to 27. The [published article, §7.2](https://www.sciencedirect.com/science/article/pii/S0166218X2300450X) has the question as Conjecture 25. The journal HTML was readable via the web index even though a direct download failed. The v2 path and rectangle counts explain the value of the candidate. They leave the comparison over all partitions as a conjecture.

I queried the [OpenAlex citing works](https://api.openalex.org/works?filter=cites:W4390150711) from both DOIs, which resolved to the same record. The [Semantic Scholar citations](https://api.semanticscholar.org/graph/v1/paper/DOI:10.1016/j.dam.2023.11.036?fields=title,citations.title) returned a subset. These indexes can lag and OpenAlex later rate-limited a repeat query. I also searched the arXiv literature for the title and for the two game names together.

| Work identified | Material checked and relevance |
|---|---|
| [Impartial Chess on Integer Partitions](https://arxiv.org/pdf/2501.14640) | Used the arXiv text for the title indexed at [SSRN](https://doi.org/10.2139/ssrn.5649443). It includes reductions to Downright and comparisons of games, with no fixed-area node maximum found. |
| [Nim on Integer Partitions and Hyperrectangles](https://arxiv.org/pdf/2506.04991) | The arXiv text discusses Nim variants and mentions LCTR and Downright in background and classification. |
| [Row Impartial Terminus](https://arxiv.org/pdf/2509.03390) | A different partition game. The arXiv references to LCTR and Downright concern earlier work and classification. |
| [CRIM: A Natural Game on Integer Partitions](https://arxiv.org/pdf/2606.16828) | CRIM allows an arbitrary row or column. Coincidence on rectangles does not compare the trees on arbitrary shapes. |
| [Bašić, Column-Row game](https://repozitorij.upr.si/IzpisGradiva.php?id=19707&lang=eng) | I verified the 2023 thesis record. Its file link served a terms page, so I could not verify the full thesis. The related [SCORES 2022 paper](https://zalozba.fri.uni-lj.si/SCORES2022.pdf#page=39) concerns arbitrary row or column removal and winning positions. |

I also checked the earlier [Some results on LCTR](https://arxiv.org/pdf/2207.04990), including its conclusion. Its state count and Sprague–Grundy results do not establish this multiplicity-weighted extremum.

## Problem lists, sequences and broader searches

* [MathDB's exact entry](https://mathdb.com/p/b006c60ab453/the-square-partition-conjecture-for-downright-and-lctr-game), reached through the [partitions list](https://mathdb.com/database?sort=newest&tag=partitions), was marked open with no posted solutions.
* [OEIS A373457](https://oeis.org/A373457) is about losing partitions. Searching the Downright values led to [A030662](https://oeis.org/A030662), which gives the sequence in another interpretation. I found no extremal proof there.
* I searched [MathOverflow](https://mathoverflow.net/) for LCTR, Downright, Young diagrams and path maxima, and binomial coefficients with a fixed product. Related hits include [partitions below a diagram](https://mathoverflow.net/questions/426999/counting-integer-partitions-below-some-young-diagram) and [paths in Young's lattice](https://mathoverflow.net/questions/404774/number-of-paths-to-a-specific-vertex-in-the-youngs-lattice). Neither counts histories to all boxes within a diagram.
* Direct searches on Is It Solved for [LCTR](https://isitsolved.com/search?q=LCTR) and [Downright](https://isitsolved.com/search?q=Downright) gave no hits. On Left to Solve the catalog queries for [LCTR](https://lefttosolve.com/api/problems?q=LCTR) and [Downright](https://lefttosolve.com/api/problems?q=Downright) gave no hits. Searches for the arXiv number and “square partition” there returned unrelated material.
* I checked the [Armchair Mathematics overview](https://github.com/incrediblecrab/armchair-mathematics), [arXiv sweep queue](https://github.com/incrediblecrab/armchair-mathematics/blob/main/results/arxiv-sweeps/queue.json) and [paper checks](https://github.com/incrediblecrab/armchair-mathematics/blob/main/results/arxiv-sweeps/paper-check.md), and the [solved-conjectures catalogue](https://github.com/1337isnot1337/solved-conjectures/blob/main/CONTENTS.md) and [partial results](https://github.com/1337isnot1337/solved-conjectures/blob/main/docs/partial-results.md). No match for the game names or identifier appeared in those files. These were public document reads only.
* Additional web searches used combinations of “2207.05599”, “LCTR”, “Downright”, “square partition”, “conjecture”, “game tree”, “Young diagram”, “Ferrers”, “maximum lattice paths”, “fixed product” and “binomial coefficients”. I also looked for relevant results on the Left to Solve wiki, Lean community pages, Math Stack Exchange, Zenodo, OSF, LessWrong and Hugging Face. No solution surfaced.

Names, translations and indexing can vary. These checks cannot exclude an unindexed proof or a theorem formulated in unrelated terminology.
