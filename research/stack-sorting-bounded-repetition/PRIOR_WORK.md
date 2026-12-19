# Prior-work check, 2026-12-19 UTC

## A previous solution

**Zixuan He, [A structural theory of repetition-bounded stack sorting](https://worldresearchstate.com/research/papers/WRS-P000403/v/1/), WRS-P000403-v1, 30 November 2026.**
[Page 2](https://worldresearchstate.com/research/papers/WRS-P000403/v/1/paper.pdf#page=2)
explicitly links item (5) to
[§3, Theorem 2, page 4](https://worldresearchstate.com/research/papers/WRS-P000403/v/1/paper.pdf#page=4).
I read the definition and proof in the PDF. It uses the same single-pop
retry on a full tie and the same scattered subsequences. The theorem
gives both patterns for every positive finite capacity, just $231$ at
infinity, and minimality.

The argument checks out. In particular, take the two **occurrences** of
an inverted output pair. At the first occurrence's exit the second cannot
be in the stack, since being strictly smaller it would have left first.
Nor can it be the pending input, since that input cannot cause the larger
value to pop. The trigger therefore precedes the smaller occurrence in
the input. This justifies the strict ordering of positions needed in
both cases of the converse. This assessment is confined to the one-pass
theorem. No other result in that paper is needed.

The [WRS version record](https://worldresearchstate.com/research/papers/WRS-P000403/v/1/record.json)
gives the date, author, historical version DOI and PDF digest. The
[DataCite abstract](https://api.datacite.org/dois/10.5281/zenodo.24668472)
also states the exact answer. The old
[Zenodo version](https://zenodo.org/api/records/24668473) returned HTTP
410 with a deletion record dated 18 December. Use the WRS PDF for the
actual proof. No claim about refereeing or first priority is intended.

## How it was found

- Checked the unversioned [arXiv history](https://arxiv.org/abs/2609.05681#submission-history). It showed only v1, submitted 4 September 2026. Read [v1](https://arxiv.org/pdf/2609.05681v1) including Definition 2.1, §7.2–7.3 and §9 item 5. Compared the endpoints with [Defant and Kravitz, §5, Proposition 5.1 in the arXiv PDF](https://arxiv.org/pdf/1809.09158#page=16).
- Followed [OpenAlex W7212042800](https://api.openalex.org/works/doi:10.48550/arxiv.2609.05681) to its [citing works](https://api.openalex.org/works?filter=cites:W7212042800). The two records returned were He's structural paper and [Fertility and two-pass sorting of repeated-letter words](https://worldresearchstate.com/research/papers/WRS-P000088/v/1/paper.pdf), also by He. The latter cites the endpoint rules and concerns other questions. OpenAlex located the prior solution that general title and ID searches had missed.
- Looked up both titles in the [WRS full-text directory](https://worldresearchstate.com/research/text/docs.json). The [WRS record](https://worldresearchstate.com/research/papers/WRS-P000403/v/1/record.json) identifies the archived version as historical DOI `10.5281/zenodo.24668473`. The SHA-256 of the PDF read here matched that record.
- Google Scholar returned HTTP 403 and Semantic Scholar rate-limited the request. The citation search is limited to retrievable records.

To reproduce the key checks with public read-only requests, run the following
from this directory. The last command displays the proof text. Use the
linked PDF to disambiguate superscripts.

```sh
curl -fsSL https://arxiv.org/abs/2609.05681 | grep -E '\[v[0-9]+\]'
curl -fsSL 'https://api.openalex.org/works?filter=cites:W7212042800' |
  python3 -c 'import json,sys; print([(r["title"],r["doi"]) for r in json.load(sys.stdin)["results"]])'
paper=https://worldresearchstate.com/research/papers/WRS-P000403/v/1
curl -fsSL "$paper/record.json" |
  python3 -c 'import json,sys; r=json.load(sys.stdin); print(r["first_public"],r["files"][0]["sha256"])'
curl -fsSL "$paper/paper.pdf" | sha256sum
curl -fsSL "$paper/paper.pdf" | pdftotext -f 4 -l 4 -layout - -
```

## Other searches and limits

I repeated the scout's searches using the identifier, quoted title,
author and combinations of `stack sorting`, `repetition-bounded`,
`bounded-repetition`, `231`, `2221`, `hare`, `tortoise`, `one-pass`
and `pattern avoidance`. I also searched for He's title once the citation
turned up. The following checks revealed no further solution.

| Source | What was checked |
| --- | --- |
| [OEIS](https://oeis.org/) | ID and keyword searches, plus direct sequence queries for packed-word counts. The [capacity-two prefix](https://oeis.org/search?q=1,3,12,55,271,1400,7483&fmt=json) and [capacity-three prefix](https://oeis.org/search?q=1,3,12,56,283,1501,8236&fmt=json) returned null. The endpoint searches included [A001003](https://oeis.org/A001003) and [A226316](https://oeis.org/A226316). These are numerical prefix matches only. |
| [MathOverflow](https://mathoverflow.net/search?q=%222609.05681%22) | Direct identifier query returned zero results. Also ran site-restricted keyword searches. Additional direct phrase searches encountered a human verification page. |
| [Is it solved?](https://isitsolved.com/claims) | Site searches and direct claims queries for [the ID](https://isitsolved.com/api/claims?q=2609.05681), [stack-sorting](https://isitsolved.com/api/claims?q=stack-sorting), [bounded-repetition](https://isitsolved.com/api/claims?q=bounded-repetition) and [repetition-bounded](https://isitsolved.com/api/claims?q=repetition-bounded). The web problem-search form returned HTTP 403. |
| Left to Solve | Site searches and scans of the public [papers](https://lefttosolve.com/papers), [solved](https://lefttosolve.com/solved) and [project overview](https://github.com/lefttosolve2/open-math-agents) pages. Dynamic search results may not appear in the returned HTML. |
| [armchair-mathematics](https://github.com/incrediblecrab/armchair-mathematics) | Project results table, [arXiv sweeps overview](https://github.com/incrediblecrab/armchair-mathematics/tree/main/results/arxiv-sweeps) and site-restricted searches. |
| Other public collections | [trureturing](https://www.trureturing.org/conjectures), [itsdavis](https://itsdavis.com/solved-conjectures/), [LuminaBench](https://github.com/LuminaBench/solved-conjectures), WRS and web searches for the ID and title across public project pages. |

For another search, paste the quoted phrases or the identifier into the
linked sites or use `site:` with the corresponding host and project path.
The scout log (scout notes, not included) also has search links. Index coverage,
results and availability can change. The positive finding above suffices to
rule out a novelty claim for this characterization.
