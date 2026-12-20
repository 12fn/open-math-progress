# Prior-work audit

Checked 20 December 2026, including a fresh search after finding the solution. I found no previous settlement of the 264-tile question or statement of this minimum. This is a report of coverage, not a priority guarantee.

## What the record says

I read George Sicherman's [Tiling an L Shape with a Polyomino](https://sicherman.net/nl/index.html) and inspected its [diagonal heptomino panel](https://sicherman.net/nl/7lallq.png) before the search. The page shows 2025-08-03 as its revision date. The last diagram carries the label “264”. The source explicitly leaves open the possibility of improvements to its largest entries. The given question is the shortlist's extraction of one of those entries. There is no arXiv source cited for item 7 in the supplied files. The audit file's table says CLEAR. Its detailed sections in this copy do not reach item 7.

The order-76 label refers to a **rectangle** record. See [Reid's prime rectangles](https://sicherman.net/mikereid/7omino5_rect.html), which also links an erratum, and the bibliographic record of [Dahlke, A heptomino of order 76 (1989)](https://doi.org/10.1016/0097-3165%2889%2990084-8). I could not access Dahlke's full text through the publisher. The proof uses only the tile identified by the actual L diagram. No claim about a minimal rectangle, no pixel decoding of the incumbent and no reuse of the general-L entry are needed.

## Papers and citations

* I found no arXiv version of the target web record. I checked the version histories for [Raychev, 2609.13641](https://arxiv.org/abs/2609.13641) and [2612.18485](https://arxiv.org/abs/2612.18485), each showing v1. [Raychev's paper](https://arxiv.org/pdf/2609.13641) studies a different tile family and includes infinite bent strips. In [2612.18485](https://arxiv.org/pdf/2612.18485) the Dahlke reference concerns the rectangle in an introductory puzzle. [Winslow's survey](https://andrewwinslow.com/papers/polyprobs-dlt18.pdf) discusses rectangular order and half-strips, particularly pp. 5–6.
* For the related [Dahlke anchor](https://api.openalex.org/works/W2011306879), filtered OpenAlex search returned HTTP 429. I collected citing DOIs using [OpenCitations](https://api.opencitations.net/index/v2/citations/doi:10.1016/0097-3165%2889%2990084-8) and [Semantic Scholar](https://www.semanticscholar.org/). I verified the reference edge individually for the following ten records, matching the anchor's reported count. This is a metadata and relevance screen, with selected papers read more closely. The L web page has no comparable reference graph.

| Citing work | OpenAlex record |
|---|---|
| Tiling Rectangles and Half Strips with Congruent Polyominoes | [Reid](https://api.openalex.org/works/W2049930558) |
| Tiling and Dissection | [record](https://api.openalex.org/works/W47817853) |
| Polyominoes | [record](https://api.openalex.org/works/W4238129143) |
| A Sample Minicourse, Tessellations | [record](https://api.openalex.org/works/W2766815382) |
| Some Open Problems in Polyomino Tilings | [Winslow](https://api.openalex.org/works/W2886098543) |
| Tiling rectangles with polyominoes | [record](https://api.openalex.org/works/W2322299034) |
| Isohedral Polyomino Tiling of the Plane | [record](https://api.openalex.org/works/W2048940582) |
| An octomino of high order | [record](https://api.openalex.org/works/W1991021282) |
| Klarner systems and tiling boxes with polyominoes | [Reid](https://api.openalex.org/works/W2035698628) |
| Asymptotically Optimal Box Packing Theorems | [Reid](https://api.openalex.org/works/W2131997539) |

## Indexes, forums and public projects

I combined the page title, `7lallq`, Sicherman, heptomino, order 76, diagonal symmetry, L shapes, tilings, 264, 135 and 33 by 33 in web and site-restricted searches. No matching smaller solution, lower bound or count surfaced.

* [OEIS A126140](https://oeis.org/A126140) concerns order for rectangles. Its indexed text was available, direct access was blocked. Searches of OEIS, [MathOverflow](https://mathoverflow.net/), [Mathematics Stack Exchange](https://math.stackexchange.com/), [arXiv](https://arxiv.org/) and [Zenodo](https://zenodo.org/) turned up related problems such as a [different heptomino on a bent strip](https://math.stackexchange.com/questions/5124701/can-this-snake-heptomino-tile-a-bent-strip).
* I searched the returned public [Is It Solved problem list](https://isitsolved.com/api/v1/problems), [claims](https://isitsolved.com/claims) and [journal](https://isitsolved.com/journal) for heptomino, polyomino and the panel identifier, and ran site search. This does not cover unreturned pages or private records.
* [Left to Solve](https://github.com/lefttosolve2/open-math-agents/pulls?q=heptomino) public pull-request searches for heptomino, Sicherman and the panel identifier gave no matches. The broader polyomino query surfaced growth, defect and perimeter work. I searched the [armchair-mathematics conjecture index](https://github.com/incrediblecrab/armchair-mathematics/blob/main/results/arxiv-sweeps/all_conjectures.json), [InfinitySpeed topics](https://github.com/InfinitySpeed/mathematical-results/blob/main/results/by-topic.md) and [reference catalogue](https://github.com/InfinitySpeed/mathematical-results/blob/main/results/reference-catalogue.md). Nearby hits concerned snake polyominoes and prescribed square tilings. I also checked public issue searches for heptomino in [armchair-mathematics](https://github.com/incrediblecrab/armchair-mathematics/issues?q=heptomino), [trureturing](https://github.com/the-omega-institute/trureturing/issues?q=heptomino), [sniper](https://github.com/FlareZ123/sniper/issues?q=heptomino) and [formal-papers-2026](https://github.com/google-deepmind/formal-papers-2026/issues?q=heptomino). These checks used public web pages or public index files only.

Image-only solutions, differently named tiles and unindexed work are possible blind spots.
