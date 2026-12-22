# Prior-work recheck

Checked Dec 20, 2026 (Denver). I found **no prior exhaustion proof or
additional example** in the material screened. This is a search result
with coverage limits, and establishes no priority.

## Baseline

* I read [arXiv:2406.13451](https://arxiv.org/abs/2406.13451), including
  [the exact question on p. 22](https://arxiv.org/pdf/2406.13451#page=22),
  and rechecked the record. Only v1 dated 19 June 2024 was listed. The
  [journal article](https://doi.org/10.1007/s11071-024-10068-1) retains
  the question in §7.
* Murad Banaji, Balázs Boros and Josef Hofbauer already identify all ten
  examples, the seven linearly stable and three singular origins, and
  the obstruction to two positive attractors. See Table 1, Remark 26(d),
  the paragraph before Lemma 27 and Lemma 27. Their fold classification
  concerns the positive equilibria. The question asks for exhaustion
  over all four-arrow networks even if no positive fold has been assumed.
  [Thomas Wilhelm](https://doi.org/10.1186/1752-0509-3-90) supplied the
  earlier example. The minimality criterion there includes the number of ODE
  terms. BBH discuss the gap in that uniqueness claim.
* I checked the lists of [Banaji](https://muradbanaji.github.io/publications/),
  [Hofbauer](https://homepage.univie.ac.at/josef.hofbauer/mypapers.htm)
  and [Boros's public reaction-network repository](https://github.com/balazsboros/reaction_networks).
  I found no later answer there.

## Citation and subject searches

I looked up the journal DOI through [Semantic Scholar](https://api.semanticscholar.org/graph/v1/paper/DOI:10.1007/s11071-024-10068-1/citations?fields=title,abstract,year,externalIds&limit=100),
[OpenCitations](https://api.opencitations.net/index/v2/citations/doi:10.1007/s11071-024-10068-1)
and [Europe PMC](https://www.ebi.ac.uk/europepmc/webservices/rest/MED/39399442/citations?format=json).
The responses returned 14 citing records, six citation links and four
citing records respectively, with overlap. I screened the titles and
Semantic Scholar abstract text and followed up the closest hits. The
[OpenAlex work record](https://api.openalex.org/works/W4401634851)
reported 22 citations, but its filtered forward list returned HTTP 429
on two attempts. The coverage of these indexes differs. Their counts
are observations at lookup time.

I inspected the abstracts and searched the PDF texts of these four
recent leads for the relevant topic and terms.

* [Peng](https://arxiv.org/abs/2610.32739) adds inflows and linear
  removals, and asks for two positive hyperbolic attractors.
* [Yeung and Erban](https://arxiv.org/abs/2610.06130) classify local
  behavior for a zero Jacobian.
* [Beldiman and Halanay](https://arxiv.org/abs/2610.27188) concern
  canard points in fast-slow systems.
* [Banaji](https://arxiv.org/abs/2609.07265) addresses folds and cusps
  via dual equations.

[Inheritance](https://doi.org/10.1007/s00332-025-10165-4) and
[positive-equilibrium bounds](https://doi.org/10.1007/s00285-026-02429-8)
are related topics. I found no claim of boundary exhaustion in these
records. I also screened Zenodo and DataCite results on bimolecular
bistability. A [mass-conserving classification](https://doi.org/10.6084/m9.figshare.35315857.v1)
studies higher species counts on compatibility classes. The link to a
[manuscript on minimal cusps](https://lixiviant.ai/publications/reaction-minimal-cusps-planar-bimolecular/)
in Peng's reference 8 returned 404, so I could not inspect its full text.

Search phrases included the paper title, DOI, arXiv ID, author names,
`further bimolecular`, `(2,4,2)`, `four reactions`, `smallest bistable`,
`Wilhelm`, `boundary equilibria`, `nonnegative asymptotically stable`,
`origin` and `mass-action`. I used web and arXiv literature searches
and site restrictions for public manuscripts, repositories and claim
trackers.

## Additional indexes and AI-assisted work

* [OEIS](https://oeis.org/search?q=reaction+networks) searches included
  `bimolecular`, `bistability`, `reaction networks` and the arXiv ID.
  [A397641](https://oeis.org/A397641) counts two-species networks under
  different conventions, without a stability test.
  [MathOverflow](https://mathoverflow.net/search?q=bimolecular) returned
  zero results for `bimolecular`. I also used site-restricted searches.
  The Stack Exchange API was throttled.
* I checked [Is It Solved](https://isitsolved.com/open?q=bimolecular),
  [Left to Solve biology](https://lefttosolve.com/biology) and the
  [open-math-agents statement index](https://github.com/lefttosolve2/open-math-agents/blob/main/data/statements.json).
  The [Wilhelm–Heinrich problem](https://lefttosolve.com/biology/p/wilhelm-heinrich-oscillator-unique-limit-cycle)
  is about limit cycles with three species.
* Public pages or indexes screened included
  [armchair-mathematics](https://github.com/incrediblecrab/armchair-mathematics),
  [trureturing](https://www.trureturing.org/conjectures),
  [AI Proof Watch](https://aiproofwatch.com/),
  [Hexagon](https://hexagonmath.org/search?q=bimolecular),
  [Unsolved Science](https://github.com/Okidoki9903/unsolved-science/issues?q=2406.13451),
  [frontier-knowledge-hub](https://github.com/lluiseriksson/frontier-knowledge-hub),
  [AI Math Catalogue](https://github.com/icyklop/ai-math-catalogue)
  and [OpenAI math](https://github.com/openai/math).
  I also checked for the paper ID in formal-papers-2026 and searched
  indexed pages including MathDB, Hugging Face and GitHub. These checks
  cannot cover every file, branch, unindexed claim or recent submission.
  No paper or raw search output was archived.
