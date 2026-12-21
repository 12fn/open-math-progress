# Prior-work recheck, 21 December 2026

**I found no earlier resolution of the cyclic conjecture or report of
the 813 versus 826 counterexample.** This is a search result, with the
coverage limits below. It does not certify priority.

## Source and version history

* The candidate's primary source is the [MATCH journal
  record](https://match.pmf.kg.ac.rs/issues/m97n2/m97n2_14426.html),
  with [full text, especially p. 624](https://match.pmf.kg.ac.rs/electronic_versions/Match97/n2/match97n2_621-638.pdf#page=4)
  and [Conjecture 3.1 on p. 637](https://match.pmf.kg.ac.rs/electronic_versions/Match97/n2/match97n2_621-638.pdf#page=17).
  I found no arXiv version by this title or author combination. The
  [Crossref record](https://api.crossref.org/works/10.46793/match.97-2.14426)
  gives 26 August 2026 online, for the 2027 issue. No update relation or
  indexed erratum surfaced. Theorem 2.2 computes the count. Theorem 2.3
  concerns the *smallest size* of a maximal matching.
* For this DOI the returned records of [OpenAlex](https://api.openalex.org/works/https://doi.org/10.46793/match.97-2.14426),
  [Semantic Scholar](https://api.semanticscholar.org/graph/v1/paper/DOI:10.46793/match.97-2.14426?fields=title,citationCount,citations.title)
  and Crossref each showed zero citations. The OpenAlex snapshot was
  marked updated December 5. The OpenAlex reverse-citation filter returned
  HTTP 429. I also searched by title and DOI for citing papers.
* Li, Yin and Shi, [arXiv:2506.08687](https://arxiv.org/abs/2506.08687),
  [journal DOI](https://doi.org/10.1016/j.dam.2025.10.054), is the related
  polygon-rings paper. The submission history showed only v1, 10 June
  2025. Theorem 1.1 gives a counting formula. I inspected the rendered
  [Table 2.1](https://arxiv.org/pdf/2506.08687#page=15). It includes
  the all-equal six-turn value 3036 and no five-ring comparison.
  [OpenAlex](https://api.openalex.org/works/https://doi.org/10.1016/j.dam.2025.10.054)
  reported one citation. The MATCH paper explicitly cites this work as
  [9] and its OpenAlex reference list includes that identifier. No further
  extremal result emerged from searches for the title.

## Similar claims with different boundary conditions

* Došlić and Short, [arXiv:1511.00590](https://arxiv.org/abs/1511.00590),
  had only v1 in the displayed history. Their Conjecture 5.1 is for
  benzenoid chains. See also [Chen and Zhang, Conjecture 5.2 and Remark
  5.1](https://www.pmf.ni.ac.rs/filomat-content/2025/39-33/39-33-24-28109.pdf#page=16)
  for the chain minimum and an earlier chain maximum.
* I read [Kang's preprint](https://zenodo.org/api/records/24453888/files/paper.pdf/content)
  and [trureturing issue 45620](https://github.com/the-omega-institute/trureturing/issues/45620).
  Kang claims a proof with Lean for the chain minimum. The graph witness
  makes nonconsecutive hexagons disjoint. The issue concerns the same
  open-chain question. In the cyclic comparison the first and last
  hexagons share a rung. A comparison after multiplication by particular
  terminal vectors does not imply a comparison of traces.
* [OEIS A275907](https://oeis.org/A275907),
  [A275908](https://oeis.org/A275908) and [A275909](https://oeis.org/A275909)
  concern linear, zig-zag and helical **chains**. I read the comment
  fields in the public OEIS data files
  [907](https://raw.githubusercontent.com/oeis/oeisdata/main/seq/A275/A275907.seq),
  [908](https://raw.githubusercontent.com/oeis/oeisdata/main/seq/A275/A275908.seq)
  and [909](https://raw.githubusercontent.com/oeis/oeisdata/main/seq/A275/A275909.seq).
  Direct OEIS search and bulk access returned 403. Indexed searches
  for the cyclic sequences and coefficient tuples gave no relevant match.
  This was not an exhaustive database scan.

## Search coverage and limitations

I used title and DOI searches, author names, “Conjecture 3.1”,
“helical hexacyclic system”, “hexagonal cyclic chains”, “polygon rings”,
“hexagonal rings”, “maximal matchings”, “helicene”, “coronoids”,
“813 826”, “59,455,288,11”, “50,485,280,11”, “3036,11677,44503” and
“4210,16931,68105”, including combinations and domain-restricted searches.

* [MathOverflow](https://mathoverflow.net/) site searches and the
  [hexacyclic](https://api.stackexchange.com/2.3/search/advanced?site=mathoverflow&q=hexacyclic)
  and [benzenoid matching](https://api.stackexchange.com/2.3/search/advanced?site=mathoverflow&q=benzenoid%20matching)
  question queries gave no resolution.
* I checked [Is It Solved](https://isitsolved.com/), including its
  [benzenoid tag](https://isitsolved.com/tags/benzenoid), and searched
  [Left to Solve](https://lefttosolve.com/). The public board responses
  for [the polygon paper](https://lefttosolve.com/api/desk/board?problem=arxiv-2506.08687),
  [the chain paper](https://lefttosolve.com/api/desk/board?problem=arxiv-1511.00590)
  and the three OEIS records, including [the helical one](https://lefttosolve.com/api/desk/board?problem=oeis-a275909),
  had empty notes and disabled boards. Empty boards give limited coverage.
* I searched the public text of [Armchair Mathematics](https://github.com/incrediblecrab/armchair-mathematics),
  its [arXiv sweep queue](https://raw.githubusercontent.com/incrediblecrab/armchair-mathematics/main/results/arxiv-sweeps/queue.json)
  and [paper checks](https://raw.githubusercontent.com/incrediblecrab/armchair-mathematics/main/results/arxiv-sweeps/paper-check.md),
  and the [Solved Conjectures catalogue](https://itsdavis.com/solved-conjectures/catalogue/).
  I also used indexed searches for GitHub results, MathDB, Zenodo,
  aiXiv and certXiv. No matching cyclic claim surfaced.
  Public pages and static documents were read without the GitHub API.
  Unindexed or very recent results remain possible.
