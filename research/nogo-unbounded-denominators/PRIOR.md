# Public prior-work check

Rechecked 20 December 2026. I found no earlier public claim for a
two-dimensional NoGo value with reduced denominator at least 16, for
unbounded denominators, or for all dyadic rationals on square grids.
This is a search report. It cannot establish priority.

## Sources and citation trail

* I read the NoGo problem itself in [Nowakowski, Games of No Chance 6, B12, p. 75](https://library.slmath.org/books/Book71/files/GONC6-04.pdf#page=21).
  It reports examples through 1/8 and also asks about nim-dimension.
  The [earlier GONC5 list](https://library.slmath.org/books/Book70/files/1005.pdf#page=21)
  already has the denominator question. I found no later survey superseding B12
  by searching the title with Nowakowski, NoGo and B12.
* The arXiv paper in the notes is [Burke, Davies and Tennenhouse,
  *Winning and losing NoGo is PSPACE-complete*](https://arxiv.org/abs/2611.33127).
  Its submission history showed only v1. I read the game definition, theorems,
  construction context and balancing argument in the [paper](https://arxiv.org/pdf/2611.33127).
  It treats winning play. The color-balancing and deletion argument at the end
  of §2 is particularly relevant. [Burke and Hearn](https://arxiv.org/abs/1602.06012)
  also showed v1 only. Their NoGo reduction is for graphs.
* Searching by arXiv ID via [DataCite](https://api.datacite.org/dois?query=2611.33127)
  located [Eriksson's certificate work](https://zenodo.org/records/24648212).
  I checked its [paper](https://zenodo.org/records/24648212/files/ARR-2026-7Q3E1RF3WQ9J8SX0-v1.pdf).
  Its certificates concern the complexity reductions and outcomes. The
  [OpenAlex record for 2611.33127](https://api.openalex.org/works/W7239865808)
  reported one citation. I verified the corresponding reference in
  [the Eriksson record](https://api.openalex.org/works/https://doi.org/10.5281/zenodo.24648212).
  A DataCite search for NoGo in titles and game in descriptions also
  surfaced solver work. No dyadic construction surfaced there.
* For the earlier journal article, [OpenCitations](https://api.opencitations.net/index/v2/citations/doi:10.1007/s00182-018-0628-8)
  identified work on [colored Node Kayles](https://doi.org/10.1007/978-3-032-13562-9_36),
  [Dots & Boxes](https://doi.org/10.4230/LIPIcs.MFCS.2021.25) and
  [Col](https://arxiv.org/abs/2501.06574). I screened titles/metadata
  here. OpenAlex's citing-work queries and Semantic Scholar returned
  HTTP 429. This is incomplete citation coverage.
* Screened December arXiv listings in [math.CO](https://arxiv.org/list/math.CO/2026-12?show=2000),
  [cs.DM](https://arxiv.org/list/cs.DM/2026-12?show=2000),
  [cs.CC](https://arxiv.org/list/cs.CC/2026-12?show=2000) and
  [cs.GT](https://arxiv.org/list/cs.GT/2026-12?show=2000). I also checked
  the related [partizan arc Kayles paper](https://arxiv.org/abs/2610.24117)
  for relevant terms. Its trees concern a different selection rule.
* Checked the [NoGo entries of the position index](https://www.combinatorial-game-theory.com/positions/#nogo),
  [CGTSolver](https://github.com/ualberta-mueller-group/CGTSolver)
  (linear NoGo) and [MCGS grid tests](https://github.com/ualberta-mueller-group/MCGS/blob/main/test/nogo_test.cpp).
  The NoGo section of the index ends before the separate listings of
  numbers with denominator 16. Code capable of computing a value would
  not by itself tell me whether somebody already found or reported it.

## Searches for other results

Queries combined NoGo, Anti-Atari Go, B12, 2611.33127, game values,
Nowakowski, McKay, Siegel, denominator, dyadic, fractions, 1/16, CGSuite,
universality, colored/partizan Node Kayles and grid. I searched both for
the question's wording and for possible stronger answers.

* [OEIS](https://oeis.org/) site search via web, and a streamed
  [names index](https://oeis.org/names.gz) scan for NoGo as a word,
  Anti-Atari and variants. No relevant title surfaced. Direct OEIS
  search URLs returned 403, so comments and references are a gap.
  [MathOverflow](https://mathoverflow.net/) site search and Stack Exchange
  advanced searches for [NoGo](https://api.stackexchange.com/2.3/search/advanced?site=mathoverflow&q=NoGo),
  Anti-Atari and Nowakowski gave no relevant question.
* [Is it solved?](https://isitsolved.com/search?q=NoGo) returned no
  result for NoGo. Also searched with Anti-Atari and NoGo denominator.
  For [Left to Solve](https://lefttosolve.com/) I used a site search,
  [the public statement index](https://github.com/lefttosolve2/open-math-agents/blob/main/data/statements.json)
  and [the PR listing](https://github.com/lefttosolve2/open-math-agents/pulls?q=is%3Apr+NoGo).
  The site sitemap returned 403. Checked the README and public
  [results listing of armchair-mathematics](https://github.com/incrediblecrab/armchair-mathematics/tree/main/results).
* Checked [Davis's catalogue](https://itsdavis.com/solved-conjectures/catalogue/),
  [trureturing issues](https://github.com/the-omega-institute/trureturing/issues?q=is%3Aissue+NoGo)
  and [frontier-knowledge-hub's ledger listing](https://github.com/lluiseriksson/frontier-knowledge-hub/tree/main/ledger).
  For [AI Proof Watch](https://aiproofwatch.com/problems/subtopic-combinatorial-games),
  [Math Discoveries](https://mathdiscoveries.org/?topic=combinatorial-games)
  and [TrureTuring](https://www.trureturing.org/conjectures) I had site-restricted
  web searches only or partial coverage because direct requests returned 403.

Some catalogues are dynamic or truncated. I did not search every code file,
private calculation, unindexed paper, or discussion. No raw pages or paper
copies are stored here.
