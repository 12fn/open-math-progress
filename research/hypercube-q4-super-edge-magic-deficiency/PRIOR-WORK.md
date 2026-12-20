# Prior-work recheck, 20 December 2026

I found the lower bound already in print. I found no public result attaining
it for the four-cube. The supplied shortlist (unpublished note) itself
contains the witness used here. This search cannot establish priority.

## Paper and later work

* The item 4 source is [Ichishima and Oshima (2011), p. 68](https://media.neliti.com/media/publications/92563-EN-on-the-super-edge-magic-deficiency-and-a.pdf#page=10),
  [DOI](https://doi.org/10.22342/jims.0.0.19.59-69). Its bounds specialize to
  $3\le\mu_s(Q_4)\le12$. [Gallian's 2026 survey, p. 182](https://www.combinatorics.org/files/Surveys/ds6/ds6v29-2026.pdf#page=182)
  still reports the bounds and the exact-value question.
* I queried the source title and the authors on arXiv. I found no arXiv
  version of this journal paper. The [phrase search](https://arxiv.org/search/?query=%22super+edge-magic+deficiency%22&searchtype=all)
  led to [2211.04029](https://arxiv.org/abs/2211.04029) (v1),
  [2306.15986](https://arxiv.org/abs/2306.15986) (v1), and
  [1401.4522](https://arxiv.org/abs/1401.4522) (v2). I checked the
  version histories and screened the current texts. The first explicitly
  identifies its small prism $D_4$ as $Q_3$ in [§3](https://arxiv.org/pdf/2211.04029).
  The others address valences and join products.
* The [Semantic Scholar citation query](https://api.semanticscholar.org/graph/v1/paper/DOI:10.22342/jims.0.0.19.59-69/citations?fields=title,abstract,year,externalIds,openAccessPdf)
  returned the survey, the prism paper and four more works. I screened
  those four PDFs as well, covering [join products and 2-regular graphs](https://ejgta.org/index.php/ejgta/article/download/891/pdf_317),
  [consecutively super edge-magic deficiency](https://ejgta.org/index.php/ejgta/article/download/785/pdf_126),
  [join products and chain graphs](https://ejgta.org/index.php/ejgta/article/download/487/pdf_102)
  and [maximality](https://ejgta.org/index.php/ejgta/article/download/367/pdf_50).
  No resolution surfaced. [OpenAlex](https://api.openalex.org/works/W2588278046)
  also reported six citations, but its [reverse query](https://api.openalex.org/works?filter=cites:W2588278046)
  returned HTTP 429. I could not confirm identical coverage. The
  [OpenCitations query](https://api.opencitations.net/index/v2/citations/doi:10.22342/jims.0.0.19.59-69)
  gave an empty list.
* Web searches combined the authors, paper title, Problem 5, Q4, Q_4,
  Q₄, Qn, four-cube, 4-cube, hypercube, tesseract, isolates, super
  edge-magic deficiency, sequential number and vertex dependent
  characteristic. I included searches scoped to arXiv and public
  repositories. [Zenodo](https://zenodo.org/api/records?q=%22super%20edge-magic%20deficiency%22&sort=mostrecent)
  and [DataCite](https://api.datacite.org/dois?query=%22super%20edge-magic%20deficiency%22)
  yielded [counterexamples concerning triangles and a subdivided star](https://zenodo.org/records/24623034).
  The [Vexpaer project](https://github.com/vexpaer/justsomepaper/tree/main/papers/ichishima-oshima-mkst-deficiency)
  addresses the same paper's Conjecture 1 about disjoint complete
  bipartite graphs. Its result does not answer Problem 5.

## Registries and public claims

* [OEIS](https://oeis.org/search?q=%22super%20edge-magic%22) returned
  [A060408](https://oeis.org/A060408) and [A177742](https://oeis.org/A177742),
  counts of labelings. Searches for edge-magic deficiency, Ichishima
  and sequential number with hypercube found no relevant entry.
  [MathOverflow](https://mathoverflow.net/search?q=%22edge-magic%22)
  and [Stack Exchange's MathOverflow search](https://api.stackexchange.com/2.3/search/advanced?site=mathoverflow&q=%22super%20edge-magic%20deficiency%22)
  produced no relevant answer.
* I checked [Is it solved?](https://isitsolved.com/search?q=edge-magic)
  with edge-magic, Ichishima and sequential number, plus the
  [claims](https://isitsolved.com/claims) and [journal](https://isitsolved.com/journal)
  pages. The edge-magic result concerned polycubes. I checked
  [Left to Solve](https://lefttosolve.com/solved), its
  [statement index](https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/data/statements.json)
  and [public pull titles](https://github.com/lefttosolve2/open-math-agents/pulls?q=is%3Apr+edge-magic)
  including open and closed entries. A hit on [2212.05329](https://arxiv.org/abs/2212.05329)
  (v1) concerns strength for unicyclic graphs.
* I screened [armchair-mathematics](https://github.com/incrediblecrab/armchair-mathematics)
  including its [sweep queue](https://github.com/incrediblecrab/armchair-mathematics/blob/main/results/arxiv-sweeps/queue.json),
  the [TrureTuring index](https://www.trureturing.org/api/v1/index.json),
  [World Research State title catalogue](https://worldresearchstate.com/research/text/docs.json),
  [Papex](https://papex.org/ai-claims), [AI Proof Watch sitemap](https://aiproofwatch.com/sitemap.xml),
  [itsdavis](https://www.itsdavis.com/solved-conjectures/),
  [sniper](https://github.com/FlareZ123/sniper/tree/main/problems),
  [proof-ledger](https://github.com/vinnor/proof-ledger),
  [conjecture-lab](https://github.com/RyGuy108/conjecture-lab),
  [LuminaBench](https://github.com/LuminaBench/solved-conjectures) and
  [AI Math Catalogue](https://github.com/icyklop/ai-math-catalogue).
  Screening used title, index or landing-page text with variants of
  edge-magic, Ichishima, sequential number and the source DOI.
* [MathDB](https://mathdb.com/) returned a browser challenge. I searched
  its [ProbXiv snapshot](https://probxiv.com/datasets/2026-09-29/manifest.json)
  in memory by topic, author and DOI. The matches included trees, odd
  cycles and constellations. Snapshot coverage ends in September 2026.

Search indexes can miss fresh or differently worded claims. I did not read
every underlying proof or repository file. No paper copies or raw web
results were retained.
