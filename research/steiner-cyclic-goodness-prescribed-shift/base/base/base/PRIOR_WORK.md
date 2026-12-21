# Public prior-work check, 20 December 2026

**Finding.** I found the six-window lower bound already in the source.
I found no earlier resolution of the seven-window question for arbitrary
STS(21). This is a search report, with incomplete citation and web
coverage. It does not certify priority.

## Papers and citations

* The [submission history](https://arxiv.org/abs/2204.02732) lists v1
  of 6 April 2022 only. I read the [paper](https://arxiv.org/pdf/2204.02732),
  including the examples and final paragraph on p. 8. Its cyclic systems
  have displayed orderings at length six. The length-seven remark about
  C2 concerns ordinary goodness. Its search for cyclic length seven
  did not exhaust all systems. The authors' later paper
  [Properties of Steiner triple systems of order 21](https://arxiv.org/pdf/2401.13356)
  studies other properties of systems with nontrivial automorphisms.
* The relevant earlier [Blackburn–Etzion preprint](https://arxiv.org/abs/2001.09103)
  is at v3. Its [Theorem 13](https://arxiv.org/pdf/2001.09103#page=22)
  gives $0.329n+O(1)$ and the proof takes $n$ sufficiently large. Dropping
  the additive term and rounding at 21 is unjustified. Even its partition
  with $\delta=\lceil\ell/2\rceil$ has $n-6\delta=-3$ at $(21,7)$.
* The [Semantic Scholar citation list for the source](https://api.semanticscholar.org/graph/v1/paper/48dba45532b301245815e69d302c9c14816fee7e/citations?fields=title,year)
  returned Horsley and Ó Catháin. Their [v2, reference 3](https://arxiv.org/pdf/2111.00858#page=8)
  cites the source directly. The [published article](https://doi.org/10.1007/s10623-022-01085-5)
  gives sufficient conditions for partial systems to have good orderings.
  I found no upper bound resolving this case there.
* The [OpenAlex source record](https://api.openalex.org/works/W4226077616)
  reported two citations. Its year breakdown assigned one to 2022 and
  one to **2013**, predating the preprint. The [reverse lookup](https://api.openalex.org/works?filter=cites:W4226077616)
  returned HTTP 429. The 2013 record remains unidentified. Other
  OpenAlex reverse requests also returned 429. The [OpenCitations
  preprint lookup](https://api.opencitations.net/index/v2/citations/doi:10.48550/arxiv.2204.02732)
  returned an empty list. I cannot infer exhaustive coverage from these
  services.
* I also screened [Semantic Scholar](https://api.semanticscholar.org/graph/v1/paper/ARXIV:2001.09103/citations?fields=title,year,externalIds)
  and [OpenCitations](https://api.opencitations.net/index/v2/citations/doi:10.1002/jcd.21770)
  results for Blackburn–Etzion. Further hits concerned
  [partial parallel classes](https://arxiv.org/abs/2007.11033),
  [factor-critical partial systems](https://doi.org/10.1002/jcd.70038),
  [large sets](https://arxiv.org/abs/2007.09608) and
  [egalitarian designs](https://doi.org/10.1007/978-3-031-48679-1_4).
  The sequenceability question involving unions of disjoint blocks is
  different from local block avoidance. These extra hits were screened
  by title, abstract or available text, without checking every proof.

## Search terms and public records

I searched combinations of the source and related titles, author names,
`2204.02732`, `STS(21)`, `order 21`, `cyclically 7-good`, `cyclic 7-good`,
`point sequencings`, `block-avoiding`, `cyclic ordering`, `upper bound`
and `antibandwidth`, including recent-year searches. I also checked
[DataCite](https://api.datacite.org/dois?query=%22point%20sequencings%22)
and [Zenodo](https://zenodo.org/api/records?q=%22point%20sequencings%22)
for point sequencings.

* I searched indexed OEIS pages for Steiner triples with sequencing,
  cyclicity and block avoidance. Direct OEIS search and the names file
  returned 403. I read the public OEIS data export for
  [A002885](https://raw.githubusercontent.com/oeis/oeisdata/main/seq/A002/A002885.seq),
  [A030128](https://raw.githubusercontent.com/oeis/oeisdata/main/seq/A030/A030128.seq)
  and [A006181](https://raw.githubusercontent.com/oeis/oeisdata/main/seq/A006/A006181.seq).
  These address counting cyclic systems, counting systems, and maximal
  partial systems, respectively. I also checked [MathOverflow question
  text](https://api.stackexchange.com/2.3/search/advanced?site=mathoverflow&q=Steiner%20triple&pagesize=100&filter=withbody)
  and indexed MathOverflow and Math Stack Exchange results.
* On Is It Solved I searched [Steiner triple](https://isitsolved.com/claims?q=Steiner+triple),
  [STS(21)](https://isitsolved.com/claims?q=STS%2821%29),
  [point sequencings](https://isitsolved.com/claims?q=point+sequencings)
  and [the paper ID](https://isitsolved.com/claims?q=2204.02732).
  The circular coloring claim concerns a different invariant.
* I checked [Left to Solve](https://lefttosolve.com/) and searched its
  [public data](https://github.com/lefttosolve2/open-math-agents/tree/main/data)
  (`catalog.json`, `statements.json`, `extra3.json.gz`, `fc_files.json.gz`,
  `settled_elsewhere.json`) for the source ID and sequencing or triple
  system terms. I checked [armchair-mathematics](https://github.com/incrediblecrab/armchair-mathematics)
  and its [arXiv sweeps](https://github.com/incrediblecrab/armchair-mathematics/tree/main/results/arxiv-sweeps),
  including `all_conjectures.json`, `leads.md`, `audit.md` and `paper-check.md`.
  No raw web material was saved.
* I checked the indexes of [solved-conjectures](https://github.com/1337isnot1337/solved-conjectures)
  and [awesome-ai-solved-math](https://github.com/bonninr/awesome-ai-solved-math).
  A [SCOPE STS(21) hit](https://github.com/SCOPE-Science/SCOPE2026/blob/main/2026/09/13/030/README.md)
  concerns configurations. I also searched indexed results for
  [TrureTuring](https://www.trureturing.org/), [MathDB](https://mathdb.com/),
  [Hexagon](https://hexagonmath.org/), [AI Proof Watch](https://aiproofwatch.com/),
  [Mathfell](https://mathfell.com/), [math.observer](https://math.observer/claims/),
  [Papex](https://papex.org/) and Hugging Face. Several sites declined
  direct retrieval. Index searches can miss unindexed pages, new
  deposits, work in progress or statements using other terminology.
