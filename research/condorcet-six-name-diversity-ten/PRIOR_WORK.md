# Prior work on the ten-name question

I checked the target on 20 December 2026 before beginning the search, within the requested 20 minutes. I found no earlier determination of the optimum on ten names and no reported ten-name example with minimum six-set size 39 in the material examined. Coverage is incomplete and I make no priority claim.

## Source and citations

* The [source record](https://arxiv.org/abs/2401.11912) showed v1. The six-name thresholds discussed in [Theorem 5](https://arxiv.org/pdf/2401.11912#page=8) stop at 41. Its claims at 41 and 42 include conditional exclusions. I also checked the abundance definition and the examples, including Fishburn's alternating domains.
* The [OpenAlex work](https://api.openalex.org/works/W4391158732) reported 12 citations. The [citing-list request](https://api.openalex.org/works?filter=cites:W4391158732) and a field-restricted request returned HTTP 429 with the shared free budget exhausted. I could not verify the full list. I cross-checked the [base review](base/PRIOR_WORK.md) against the seven titles returned by [Semantic Scholar](https://api.semanticscholar.org/graph/v1/paper/search/match?query=Local%20Diversity%20of%20Condorcet%20Domains&fields=title,citations.title,citations.abstract,citations.externalIds). These cover approval elections, outer diversity of structured domains, improved lower bounds, orderly generation, k-Kemeny diversity, CDL and heuristic search.
* I checked [arXiv title results](https://arxiv.org/search/?query=Condorcet+domains&searchtype=title&order=-announced_date_first&size=50) and [the API phrase search](https://export.arxiv.org/api/query?search_query=all:%22Condorcet%20domains%22&sortBy=submittedDate&sortOrder=descending&max_results=50), and screened relevant texts. [Improved lower bounds](https://arxiv.org/pdf/2601.07336#page=5) discusses ten-name total sizes and four- and five-name abundance. [Orderly generation](https://arxiv.org/abs/2509.20865), [Coxeter Condorcet domains](https://arxiv.org/abs/2606.01690) and [Outer diversity](https://arxiv.org/abs/2610.00720) gave no matching result. Additional title and keyword searches combined the source, local diversity, abundant, 10, six and 39.
* DataCite searches for Condorcet domains and abundance included a [ten-name coherent maximum](https://doi.org/10.5281/zenodo.24615391) concerning total size under a restriction, a [38-order frontier](https://doi.org/10.5281/zenodo.22072955) concerning contraction on eight names, and a [five-way census](https://doi.org/10.5281/zenodo.24978506). I screened their metadata and abstracts.

## AI mathematics indexes

I searched for Condorcet, local diversity and the arXiv identifier in publicly available indexes, repository paths and README files.

* [Left to Solve](https://lefttosolve.com/api/problems?q=Condorcet) returned a winner question. I also tried the identifier and local diversity.
* [trureturing](https://github.com/the-omega-institute/trureturing) had a truncated repository tree. I also queried the Problems and Library trees separately. Both returned complete path lists.
* [Sniper](https://github.com/FlareZ123/sniper) had a truncated recursive listing. I checked its 2,290 entries directly under problems as well.
* I screened the recursive listings of [armchair](https://github.com/incrediblecrab/armchair-mathematics) and [InfinitySpeed](https://github.com/InfinitySpeed/mathematical-results), also checking the latter's selected and verified result indexes.
* [DeepMind formal papers](https://github.com/google-deepmind/formal-papers-2026) had a truncated recursive tree. Its CondorcetLOP hit concerns [a linear ordering problem with ties](https://arxiv.org/abs/2609.19593). I also inspected the arXiv directory index.

These are discovery checks. They cannot exclude a result buried in a file with an unrelated name or in an unindexed paper. The proof uses none of these searches.
