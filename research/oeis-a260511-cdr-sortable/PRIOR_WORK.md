# Prior-work recheck, 20 December 2026

**Finding.** I did not locate a public result giving the four cdr-only
identity counts or an earlier matching extension at any of the requested
lengths. This is a bounded search. It does not establish priority.

## Sources and near matches

* The [arXiv history](https://arxiv.org/abs/1410.2353) ends at v4,
  21 August 2017. [Section 8, p. 24](https://arxiv.org/pdf/1410.2353v4#page=24)
  points to A260511 and work in preparation by Li, Ramsey, Scheepers,
  Schilling and Stanford. Table 2 and Conjecture 8.1 on that page concern
  cds. I found no separate conjectured values at 7–10 in the source.
* The [OEIS entry](https://oeis.org/A260511), its [internal record](https://oeis.org/A260511/internal)
  and the [public OEIS data file](https://raw.githubusercontent.com/oeis/oeisdata/main/seq/A260/A260511.seq)
  give 1, 3, 15, 120, 1227, 15188, with offset 1. The version marker
  is #11 of 5 November 2025. The entry links a table labelled 1–6.
  The separate history page and b-file could not be retrieved directly
  in this recheck. [A260506](https://oeis.org/A260506/internal) gives
  228248 at seven and allows cds along with cdr. That number cannot
  be substituted for the cdr-only count.
* I followed [Stanford's publication list](https://web.cs.ucdavis.edu/~cdstanford/publications/)
  to the group's [poster](https://web.cs.ucdavis.edu/~cdstanford/doc/2015/REU-poster.pdf),
  checked the [slides](https://web.cs.ucdavis.edu/~cdstanford/doc/2015/REU-slides.pdf)
  and found the related [Boise conference record](https://scholarworks.boisestate.edu/icur/2015/Poster_Session/88/).
  The poster presents a criterion and enumerates classes of two-rooted
  graphs. Counting such graphs does not count their signed-permutation
  preimages. I found no extended target table there.
* I checked [Context Directed Reversals and the Ciliate Decryptome](https://arxiv.org/pdf/1603.06149)
  (v3), including its rescue result, and the related
  [4-regular graph approach to reversals](https://arxiv.org/pdf/1701.07463).
  A theorem allowing subsequent swaps and a method for general reversal
  sorting answer different questions.

## Citation trail

I checked the [published DOI](https://doi.org/10.1142/S179383091750063X)
through the [OpenAlex record](https://api.openalex.org/works/W2964003467)
and the [OpenCitations query](https://api.opencitations.net/index/v2/citations/doi:10.1142/s179383091750063x).
OpenCitations returned [the strategic pile paper](https://arxiv.org/pdf/1811.11937)
and [a paper on generalised quantum switches](https://arxiv.org/pdf/2003.08224).
Individual related records and reference searches also led to
[the cds game paper](https://arxiv.org/pdf/2011.00706) and the ciliate
decryptome paper above. I checked the Adamyk reference in each and
searched their text for A260511, 15188, 216716 and cdr-sortable.
The strategic pile and game papers are about swaps. No target table
surfaced. Coverage is incomplete. The OpenAlex work record listed eight
citations, but the full citing-works filter and Semantic Scholar returned
HTTP 429. I could not inspect a complete eight-item list.

## Problem and AI-math indexes

I searched [MathOverflow](https://mathoverflow.net/) by site search and via
the Stack Exchange advanced search for A260511, context directed reversals,
cdr-sortable, and signed permutations with reversals. I checked
[Is it solved?](https://isitsolved.com/), [Left to Solve](https://lefttosolve.com/),
[trureturing](https://www.trureturing.org/conjectures) and the
[itsdavis catalogue](https://itsdavis.com/solved-conjectures/) through public
pages and web searches. The guessed [Left to Solve entry](https://lefttosolve.com/p/oeis-a260511)
and the corresponding public statement-file path returned 404. That alone
would not exclude an entry under another name.

I scanned the public project indexes or READMEs of
[armchair-mathematics](https://github.com/incrediblecrab/armchair-mathematics),
[sniper](https://github.com/FlareZ123/sniper),
[conjecture-lab](https://github.com/RyGuy108/conjecture-lab),
[formal-papers-2026](https://github.com/google-deepmind/formal-papers-2026),
[mathematical-results](https://github.com/InfinitySpeed/mathematical-results),
[solved-conjectures](https://github.com/LuminaBench/solved-conjectures),
[proof-ledger](https://github.com/vinnor/proof-ledger) and
[frontier-knowledge-hub](https://github.com/lluiseriksson/frontier-knowledge-hub).
A numerical substring in a hash was irrelevant. I did not search every file,
branch or unpublished computation.

Searches used the identifiers 1410.2353 and A260511, the paper titles,
cdr-sortable, context-directed reversals, signed permutations, oriented
reversals, hurdles, two-rooted graphs and numerical combinations including
`15188 216716 3509912` and `63560355 1274757190`, with and without
thousands separators. I found no matching solution or active claim.
Access restrictions, unindexed material, different terminology and
unpublished computations remain possible sources of prior results.
