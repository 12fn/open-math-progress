# Public prior-work check

I repeated the search on 19 December 2026. I found **no earlier determination of the next four values** in the sources checked. Indexing delays, search coverage and unpublished or unindexed work limit this conclusion. I make no claim of priority.

## Paper and citations

* [arXiv submission history](https://arxiv.org/abs/2608.02667) showed v2 of 6 August 2026 as the latest version. I checked the definition on [p. 4](https://arxiv.org/pdf/2608.02667v2#page=4), the computation in [§14.1](https://arxiv.org/pdf/2608.02667v2#page=21) and Question 14.3 on [p. 22](https://arxiv.org/pdf/2608.02667v2#page=22). The paper ends the exact table at order 16 and gives 89 as a lower bound at 17.
* [OpenAlex](https://openalex.org/W7172533212) showed no citing work. I also queried its [list of citing works](https://api.openalex.org/works?filter=cites:W7172533212). Semantic Scholar rate-limited the request, so I cannot give an independent citation count from that service.
* I searched scholarly and general web indexes using the identifier, the titles with and without the pair-sum wording, Huber, Sidon, multinomial coefficients, Question 14.3, A398429, s(17), and candidate numerical values. The relevant scholarly hits I found described Huber's paper itself.

## Sequences and discussion

* [OEIS A398429](https://oeis.org/A398429/internal) lists terms through 83 at order 16. Its comment at order 17 records 89 and leaves optimality open. [A398238](https://oeis.org/A398238/internal) and [A398265](https://oeis.org/A398265/internal) count pair-sum statistics. [A399118](https://oeis.org/A399118/internal) concerns inclusion-maximal Sidon subsets of intervals.
* I found no settlement on MathOverflow, including site-restricted web searches and direct searches for [multinomial Sidon](https://mathoverflow.net/search?q=multinomial+Sidon) and [A398429](https://mathoverflow.net/search?q=A398429). Some requests encountered a human-verification page, including the direct query by arXiv number and one repeat query by OEIS number.

## Public mathematics projects

I searched [Is It Solved](https://isitsolved.com/search?q=Sidon+multinomial) by topic and [OEIS number](https://isitsolved.com/search?q=A398429) and checked its [settled page](https://isitsolved.com/posed?status=settled). I checked public pages or indexed results for [Left to Solve](https://lefttosolve.com/), [Armchair Mathematics](https://github.com/incrediblecrab/armchair-mathematics), [TrureTuring](https://www.trureturing.org/), its [proof library](https://the-omega-institute.github.io/trureturing-mdbook/), and [Erdős Problems](https://www.erdosproblems.com/).

I also checked ordinary public issue and pull-request search pages for [Left to Solve](https://github.com/lefttosolve2/open-math-agents/issues?q=2608.02667), [Armchair](https://github.com/incrediblecrab/armchair-mathematics/issues?q=2608.02667), [TrureTuring](https://github.com/the-omega-institute/trureturing/issues?q=2608.02667), and [open-math-results](https://github.com/kolinhuang0427/open-math-results/issues?q=2608.02667). I used the arXiv number, A398429, the phrase “multinomial coefficients” with Sidon, and the terms multinomial, Sidon and Huber together. Two hits deserve clarification.

* [Left to Solve #188979](https://github.com/lefttosolve2/open-math-agents/pull/188979) mentions the paper while discussing extraction of Sidon sets under a bound of two on each positive difference multiplicity. This is a separate Sárközy–Sós problem.
* [TrureTuring #24606](https://github.com/the-omega-institute/trureturing/issues/24606) concerns Huber's density conjecture for A392819.

These searches cover publicly discoverable text. They cannot exclude an answer in unindexed code, a different problem description or a private submission.
