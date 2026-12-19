# Prior-work audit, 2026-12-19 UTC

I found no earlier proof or counterexample for Conjecture 6.2 in the material checked. This is a search report. Indexing, unpublished proofs, and results phrased in other terminology may limit coverage.

## Exact matches

- The [arXiv history](https://arxiv.org/abs/2610.29291) showed only v1 dated October 21, 2026. I read the [PDF](https://arxiv.org/pdf/2610.29291v1#page=12) before the local leads and checked the formula again in [section 6 of the HTML](https://arxiv.org/html/2610.29291v1#S6). The authors report bounded computation.
- [TrureTuring issue 26377](https://github.com/the-omega-institute/trureturing/issues/26377) targets this precise comparison. The [November 4 outcome](https://github.com/the-omega-institute/trureturing/issues/26377#issuecomment-6623570567) reports a timeout. The comments give no mathematical argument to audit. The issue's open status by itself does not indicate a second attempt.
- Armchair Mathematics [sweep queue](https://raw.githubusercontent.com/incrediblecrab/armchair-mathematics/main/results/arxiv-sweeps/queue.json), index 274, addresses both heights. The [individual verdict](https://raw.githubusercontent.com/incrediblecrab/armchair-mathematics/main/results/arxiv-sweeps/kill/274/verdict.json) reports no counterexample in a finite window of target sizes 23 through 30. The [December 1 overview](https://github.com/incrediblecrab/armchair-mathematics/tree/main/results/arxiv-sweeps) still lists the block as having no verdict. The [paper-level review](https://raw.githubusercontent.com/incrediblecrab/armchair-mathematics/main/results/arxiv-sweeps/paper-check.md) at index 55 concerns 6.1. These are external reports. I use none of the reported finite checks in my proof.

## Citations and related papers

I queried [OpenAlex for citations](https://api.openalex.org/works?filter=cites:W7223232483) to the [source record](https://openalex.org/W7223232483), searched DataCite for title terms and the identifier, and searched arXiv full text and the web by title, identifier, author, conjecture number, adding a column, injections and monotonicity of counts. The OpenAlex citing records were as follows.

- [A decreasing Latin-tableau count under non-bottom row growth](https://api.datacite.org/dois/10.5281/zenodo.24700752) reports a refutation of 6.1, where just one row grows. I read the DataCite description. Zenodo returned HTTP 410 for the deposit and version, so I could not inspect its entire text.
- Wu and Peng, [Dominant colorings of Ferrers diagrams](https://doi.org/10.5281/zenodo.24767106), study existence and frequency realizations. I also checked their [five-length paper](https://doi.org/10.5281/zenodo.24833810) and [antidiagonal peeling paper](https://doi.org/10.5281/zenodo.24991632). The column restoration and matching-rank questions there concern dominant colorings. I found no comparison of the full tableau counts for these shapes.

Other relevant work includes [Chow, Fan, Goemans and Vondrák, Proposition 4](https://arxiv.org/pdf/math/0205288#page=5) on preservation of wideness under column addition, [Chow and Tiefenbruck](https://arxiv.org/abs/2408.04086) on the Latin tableau existence problem, and HexagonMath papers on [four lengths](https://hexagonmath.org/pdf/2612.01997v1#page=14) and [a bounded aspect condition](https://hexagonmath.org/2612.01620). None of the existence statements by itself gives the desired injection or count comparison.

## Sequences, discussion and AI-assisted work

- I searched OEIS and read the public OEIS data files for [A070830](https://raw.githubusercontent.com/oeis/oeisdata/main/seq/A070/A070830.seq), [A133787](https://raw.githubusercontent.com/oeis/oeisdata/main/seq/A133/A133787.seq) and [A002860](https://raw.githubusercontent.com/oeis/oeisdata/main/seq/A002/A002860.seq). Direct OEIS pages returned access errors. These entries enumerate wide shapes by size or largest part, and labelled Latin squares.
- [MathOverflow 223548](https://mathoverflow.net/questions/223548/graphs-with-a-coloring-that-majorizes-all-other-colorings/224065) discusses dominant colorings. Searches of MathOverflow by source ID and tableau terminology found no solution of 6.2.
- I searched [Is It Solved](https://isitsolved.com/posed), including its [wide partition entry](https://isitsolved.com/open/IIS-O-5061), and [Left to Solve](https://lefttosolve.com/p/opg-wide-partition-conjecture), including [PR 157778](https://github.com/lefttosolve2/open-math-agents/pull/157778). The related results I found address existence.
- [AFTD](https://rainwangphy.github.io/aftd-platform/blog/2026-10-27-op-512/) and [TrureTuring](https://www.trureturing.org/research/daugherty-latin-tableaux-conjecture63/) give results on the staircase-tail family of 6.3. Searches including Emergent Mind and the [Solved Conjectures catalogue](https://itsdavis.com/solved-conjectures/catalogue/) surfaced no further resolution of 6.2.

The arXiv links to Google Scholar, SciX and Semantic Scholar did not yield usable citation lists here. The separate Semantic Scholar query was rate-limited. OpenAlex, DataCite, direct records and text searches supplied the citation check above. I make no priority claim.
