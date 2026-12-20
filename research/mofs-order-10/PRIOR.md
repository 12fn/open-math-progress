# Prior-work recheck

Checked 19 December 2026 Mountain time (20 December UTC). The question here is whether any **balanced binary** family at **order ten** exceeds 17. I found no public construction or theorem settling that threshold in the sources below. This is a search report, with no claim of priority. The scout's internal proposal for 26 is credited separately in [proof.md](proof.md).

## Source and bounds

* I read [BCMW, arXiv:1912.08972](https://arxiv.org/abs/1912.08972) first. Its submission history showed v1 only, dated 19 December 2019. In the [PDF, §5 p. 15](https://arxiv.org/pdf/1912.08972#page=15) and [published article, §5 pp. 20–21](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v27i3p7/pdf#page=20), the 17 upper statement applies to squares built out of four circulant blocks. The published article retains this restriction. Section 6 of the arXiv paper uses embeddings and a 17-square order-ten seed. The numerical target in this workspace is a question about improving that seed.
* [Nyam-Osor, 24 October 2026, Theorem 1 and table before §2](https://zenodo.org/records/23615151/files/binary_frequency_squares_bound.pdf#page=2) lists 17 constructed and reports an upper bound of 65 for order 10. The [deposit](https://zenodo.org/records/23615151) and [OpenAlex record](https://api.openalex.org/works/W7223460624) were checked, the latter showing no citing works. The upper theorem is background, independent of every proof here. [VerifyHash, December 2026](https://zenodo.org/records/25288039) concerns small maximal families at order eight.
* [Rahim and Cavenagh, Theorem 40](https://arxiv.org/pdf/2212.10706#page=17) yields $p-1$ at order $2p$ for odd primes $p$, hence four at ten. It already beats 39 at primes $p\ge 41$. BCMW already used a hole at ten. We do not claim the method of embedding or a new record at every order in the infinite family.

## Citing work

I used the [Semantic Scholar forward list](https://api.semanticscholar.org/graph/v1/paper/arXiv:1912.08972/citations?fields=title,abstract), [zbMATH](https://api.zbmath.org/v1/document/_search?search_string=ci:7225784) and [OpenCitations](https://api.opencitations.net/index/v2/citations/doi:10.37236/9373). The first listed eight titles. The latter two returned subsets. The [OpenAlex record](https://api.openalex.org/works/W2996688016) displayed twelve citations, but a filtered list hit the shared daily quota. I could not identify all twelve records from that service. I checked the following eight citing works for relevance, using the papers available online.

* [Jedwab and Popatia](https://arxiv.org/abs/2003.03920) give a representation and bounds for complete sets. [Cavenagh, Mammoliti and Wanless](https://arxiv.org/abs/2009.03475) study maximality. The [later Doehlert–Klee paper](https://arxiv.org/abs/2511.00921) also studies type-maximality and other parameter families. I found no stronger balanced order-ten construction there.
* [Bodkin and Wanless](https://arxiv.org/abs/2212.01746) allow mixed types and address small orders including order six. The rectangle construction is the Rahim–Cavenagh result above.
* [Row-column factorial designs with multiple levels](https://arxiv.org/abs/2101.05939) and [the strength-at-least-two paper](https://arxiv.org/abs/2207.02397) impose additional design requirements. [F-squares over cellular automata](https://doi.org/10.1371/journal.pone.0355562) uses a different construction with powers of the alphabet size. None gave a way past 17 at order ten that I could identify.

## Deposits, sites and forums

I searched by source title, author, 1912.08972, “binary MOFS”, “frequency squares”, “MOFS(10)”, “17”, “39”, order ten / order 10, larger families and lower bounds. I checked combinations and variants, including [Zenodo](https://zenodo.org/api/records?q=%22frequency%20squares%22) and [DataCite](https://api.datacite.org/dois?query=%22frequency%20squares%22&sort=-created) records. The relevant recent hits there were the upper-bound and order-eight deposits above.

* [OEIS A058527](https://oeis.org/A058527) counts individual balanced matrices. MathOverflow results included [proper Latin subsquares](https://mathoverflow.net/questions/474394) and [a coloring question](https://mathoverflow.net/questions/335895). Neither supplied the requested family.
* I checked [Is it solved?](https://isitsolved.com/claims), [Left to Solve](https://lefttosolve.com/) including the seven problem sitemaps, and the public [armchair-mathematics](https://github.com/incrediblecrab/armchair-mathematics) project page and indexed results. Many sitemap links contain identifiers alone. The sitemaps cannot rule out relevant text inside a problem.
* I also checked results or public listings from [trureturing](https://www.trureturing.org/conjectures), [Lean4Human](https://lean4human.org/en/), [AI Proof Watch](https://aiproofwatch.com/archive), [Hexagon](https://hexagonmath.org/), [Papex](https://papex.org/), [Adem B10](https://ademb10.com/), MathDB and other web-indexed repositories. No matching settlement surfaced.

Index coverage, transient access failures, dynamic pages, unindexed repository files and recent postings all limit this search. Retries recovered the relevant arXiv, Semantic Scholar, OEIS, sitemap, Zenodo and DataCite pages. No systematic search of paywalled archives was performed.
