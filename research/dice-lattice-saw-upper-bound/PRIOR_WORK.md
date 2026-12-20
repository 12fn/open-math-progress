# Prior-work recheck, 20 December 2026

**Finding.** I found no earlier certified dice-lattice SAW bound meeting the shortlist target or improving Alm's row. This is a negative search result with gaps. It does not certify priority. I searched for the graph, the quantity and numeric values, since the numerical goal has no problem number in the source.

## Source and near matches

* I read Sven Erick Alm, [U.U.D.M. Report 2004:52](https://citeseerx.ist.psu.edu/document?doi=17863725272f56f85b6ace259e9b8724f7db96b3&repid=rep1&type=pdf#page=15), particularly §§1.1, 3.3, 4, 5.3.5, 6 and [Table 1](https://citeseerx.ist.psu.edu/document?doi=17863725272f56f85b6ace259e9b8724f7db96b3&repid=rep1&type=pdf#page=18). I checked the [journal record](https://doi.org/10.1088/0305-4470/38/10/001) and [author listing](https://www2.math.uu.se/~sveralm/boundsabstr.html). The cited source in the shortlist is the report. The arXiv title and author query for Alm and “Laves lattices” found no version. I have not compared every line with the paywalled typesetting. Alm's [average-degree follow-up](https://www2.math.uu.se/~sveralm/averagedegree.html) discusses ordering.
* Method credit goes to Alm for walk transfer bounds and to André Pönitz and Peter Tittmann for [finite-memory automata](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v7i1r21/pdf/). Juan Hernandez's [policy iteration paper](https://zenodo.org/records/24624179) and [December 8 paper and archive](https://zenodo.org/records/24986341) are directly relevant. I checked Zenodo's latest-version links, DataCite's title records for Hernandez on connective constants, both papers and the December archive's `notes/writeup-2026-10.md` at lines 134, 961, 987 and 1001. The numerical dual corollary concerns D(3.12²), using [Guttmann, Parviainen and Rechnitzer, Remark 10](https://arxiv.org/abs/cond-mat/0410241). The notes contemplate Laves extensions. The kagome result is for the primal graph. None of these is a dice certificate. The present result uses the freedom to forget sites and select transitions by approximate weights, certified by exact positive-vector inequalities, as in Hernandez. The specific hub projection and normalization are credited to the scout (unpublished note).
* The [weighted SAW paper](https://arxiv.org/abs/2508.01993) develops further transfer bounds. I did not find a dice result. Searches also used diced, dual kagome, rhombille, Laves, D(3.6.3.6), T3, self-avoiding walks, connective constant, the old upper bound, the shortlist target, the new number and the hub-count search keys from the scout.

## Citations and later versions

I checked [Semantic Scholar citations](https://api.semanticscholar.org/graph/v1/paper/17863725272f56f85b6ace259e9b8724f7db96b3/citations?fields=title,abstract,externalIds) and [OpenCitations](https://api.opencitations.net/index/v2/citations/doi:10.1088/0305-4470/38/10/001). They returned 12 and 7 records respectively, including overlaps and versions. I screened titles and available abstracts and checked the current arXiv records and full-text terms for the following hits.

| Paper | Version seen | Relevance |
|---|---|---|
| [Zero-freeness](https://arxiv.org/abs/2604.02746) | v1 | Applications of bounds to the hard-core model, including kagome |
| [Comb polymers](https://arxiv.org/abs/2407.21112) | v3 | Includes kagome SAW bounds |
| [Spatial mixing, optimal bounds](https://arxiv.org/abs/1410.2595) | v1 | Bounded connective constant |
| [Spatial mixing and approximation algorithms](https://arxiv.org/abs/1308.1762) | v2 | Bounded connective constant |
| [Strict inequalities](https://arxiv.org/abs/1301.3091) | v2 | Transitive graphs |
| [Bounds on regular graphs](https://arxiv.org/abs/1210.6277) | v2 | Dice has two degrees |
| [Color codes](https://arxiv.org/abs/1108.5738) | v1 | Quantum fault tolerance |

Additional hits include a [martini and 3–12 loop-model paper](https://doi.org/10.1103/PhysRevE.85.062101) and [spanning trees and anisotropic models](https://doi.org/10.1088/1742-5468/ac8742). I have not audited all the citing texts line by line. [OpenAlex](https://api.openalex.org/works/W2040632682) reported 17 citations and rate-limited the reverse list with HTTP 429. The two other indexes cannot be added to establish coverage of those 17.

## Sequences, forums and AI work

* I searched [OEIS names](https://oeis.org/names.gz) for dice/diced lattice, dual kagome and rhombille, and [OEIS term data](https://oeis.org/stripped.gz) for the scout's comma-delimited fragments 12,108,912,7512 and 61056,491280,3923232. No term hit. [A357770](https://oeis.org/A357770) and [A357771](https://oeis.org/A357771) concern closed walks. [A326743](https://oeis.org/A326743), [A326744](https://oeis.org/A326744) and [A326745](https://oeis.org/A326745) concern kisrhombille, a different tiling. I searched [MathOverflow](https://mathoverflow.net/) via the web and Stack Exchange for dice lattice, dual kagome, rhombille and connective constant.
* I checked [Left to Solve physics](https://lefttosolve.com/physics), problem sitemap slugs, and public [open-math-agents titles](https://github.com/lefttosolve2/open-math-agents/pulls?q=is%3Apr+%22connective+constant%22) across the returned pages for connective constant, dice lattice, rhombille and dual kagome. [#250976](https://github.com/lefttosolve2/open-math-agents/pull/250976) concerns kagome bond percolation. Other result titles concentrate on cubic and square SAWs.
* I searched accessible [Is It Solved claims](https://isitsolved.com/claims) and [problems](https://isitsolved.com/problems), the [armchair-mathematics](https://github.com/incrediblecrab/armchair-mathematics) public page and indexed results, the [trureturing contents](https://the-omega-institute.github.io/trureturing-mdbook/) and public issue and PR searches. I also screened public pages or indexes for [open-math-results](https://github.com/kolinhuang0427/open-math-results/blob/main/RESULTS.md), [mathematical-results](https://github.com/InfinitySpeed/mathematical-results), [sniper](https://github.com/FlareZ123/sniper), [AI Proof Watch](https://aiproofwatch.com/), [Hexagon](https://hexagonmath.org/) and [VibeMathed](https://www.vibemathed.com/). MathDB and a parameterized Is It Solved problem search returned HTTP 403. Site-restricted searches supplemented direct reads.

This screens public, discoverable material. It can miss unindexed deposits, unlisted work, pages behind challenges, papers using different terminology and results buried in code. No external code from these searches was run.

A final direct search on [Zenodo](https://zenodo.org/) and [DataCite](https://commons.datacite.org/) paired “connective constant” with “dice lattice” and “Laves”, “self-avoiding walk” with “rhombille”, and “2.817739” with “connective”. The only matching title was the Hernandez December paper for the Laves query.
