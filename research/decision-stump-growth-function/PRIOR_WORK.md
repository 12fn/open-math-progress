# Prior-work recheck

Run on 20 December 2026 in the workspace time zone (21 December UTC).
I found **no earlier public settlement** of the intermediate equality or the
full missing tables for 8 and 9 in the material checked. Priority remains provisional. I treated the supplied scout descriptions
as pre-existing leads, including their private report of witnesses at 8 and 9.

## What was already known

* [Leboeuf, LeBlanc and Marchand, NeurIPS 2020, §5.1](https://arxiv.org/pdf/2010.07374#page=5)
  gives the upper bound in Theorem 7, (6), the small-$`m`$ and outer regimes,
  the conjecture and the VC threshold. [The expanded paper, §5.1](https://arxiv.org/pdf/2210.10781#page=10)
  numbers the bound (4). Its Appendix A includes sorting, middle pairing
  by disjointness and downward inclusion matchings. I found only v1 in
  each [2020](https://arxiv.org/abs/2010.07374) and [2022](https://arxiv.org/abs/2210.10781)
  submission history. The newly proved part is simultaneous rank attainment
  in the remaining range for each fixed feature count.
* The scout's two supplied Markdown files specifically suggest the graph
  construction, fractional weights and minimal odd cuts. I used these leads.
  The transposition coloring, complete derivation, executables, certificates
  and formalization here were worked out anew. Neither the referenced proof
  sketch file nor the referenced Python probe was in the supplied directory.

## Citation checks

The [OpenAlex 2022 record](https://api.openalex.org/works/W4307073415)
reported three citations. I located the source references in all three
papers identified in the scout audit and inspected the uses independently.

| Paper | Relevant difference |
|---|---|
| [Natarajan dimensions, §1](https://arxiv.org/pdf/2209.07015#page=3) | Compares order bounds on tree dimensions. |
| [Chen and Chiang](https://arxiv.org/pdf/2602.11333#page=36) | Uses a tree VC bound for a statistical argument. |
| [Pre-Query Retention, §§1–2](https://arxiv.org/pdf/2610.25098#page=3) | Uses shattering and selector ideas for record retrieval. |

For the [2020 record](https://api.openalex.org/works/W3098804530) OpenAlex
reported 24 citations. I checked two specific leads,
[the ICLR 2026 paper and its threshold discussion](https://proceedings.iclr.cc/paper_files/paper/2026/file/0e441913d4fa486c3eec967d79750b13-Paper-Conference.pdf)
and [Efficient Online Decision Trees with Rademacher Bounds](https://arxiv.org/pdf/2612.18695#page=3).
Neither gave this equality. OpenAlex citing-list queries and Semantic Scholar
citation endpoints returned HTTP 429. I could not freshly enumerate all
citers or establish identity of the OpenAlex and scout lists from counts.

## Searches by terminology and problem

I searched the two paper IDs and titles, author names, French thesis terms,
“2-partitioning function”, “decision stumps” with “growth function”,
“conjecture”, “equality”, “proof”, “matching”, and Boolean-lattice terms
including antipodal or complementary chains, disjoint paths, prefix and
suffix permutations and symmetric chain decompositions. I checked titles
and relevant passages or abstracts of apparent matches.

* [Aleksei Kudriashov's effective-stump paper](https://aixiv.online/abs/2611.01224)
  studies stumps and different error sets surviving an inclusion test for
  specified training labels, including finite computations up to eight
  examples. The pruning changes the statistic. [DataCite](https://api.datacite.org/dois?query=%22decision%20stumps%22)
  also indexed this work. I checked queries for the 2022 ID and the
  partitioning phrase. Direct Zenodo requests for records 24130061 and
  24139696 returned 403.
* [Chain Covers in the Boolean Lattice](https://arxiv.org/abs/2606.29385)
  asks for chains covering all strict chains of a given length. The present
  issue is covering as many distinct sets as possible at each rank with
  orders that come with their reversals.
* I checked [MathOverflow](https://mathoverflow.net/search?q=%22decision+stumps%22)
  for singular and plural decision stump, the ID and growth terms by direct
  and indexed search. I checked [OEIS](https://oeis.org/search?q=decision%20stump)
  for the name and split-count beginnings
  [7,14,21,28,33,38,43,48,53](https://oeis.org/search?q=7%2C14%2C21%2C28%2C33%2C38%2C43%2C48%2C53)
  and [8,16,24,32,39,45,51,57,63](https://oeis.org/search?q=8%2C16%2C24%2C32%2C39%2C45%2C51%2C57%2C63).
  The direct OEIS queries reported no matches.
* I checked [Left to Solve](https://lefttosolve.com/api/problems?q=decision%20stump)
  for decision stump(s), Leboeuf, partitioning function and 2210.10781.
  I screened returned titles because the service also returns fuzzy matches.
  I searched [Is It Solved](https://isitsolved.com/) through indexed search,
  the homepage and URLs in the site's sitemap files.
* I searched the [armchair-mathematics sweep](https://github.com/incrediblecrab/armchair-mathematics/blob/main/results/arxiv-sweeps/all_conjectures.json),
  [published-preprints index](https://github.com/eli3360593302-hue/published-preprints/blob/main/catalogue/index.csv),
  [Cinna Davis contents](https://github.com/1337isnot1337/solved-conjectures/blob/main/CONTENTS.md),
  [LuminaBench README](https://github.com/LuminaBench/solved-conjectures),
  and [AI Math Catalogue README](https://github.com/icyklop/ai-math-catalogue)
  as text in memory for the IDs, Leboeuf, decision stump and title fragments.
  I also checked [TrureTuring conjectures](https://www.trureturing.org/conjectures)
  and [research](https://www.trureturing.org/research), [AI Proof Watch sitemap](https://aiproofwatch.com/sitemap.xml),
  [Hexagon](https://hexagonmath.org/search?q=decision%20stump), and indexed
  queries targeting aiXiv, rStation and Emergent Mind.

Index pages, text matching and search engines can miss differently worded,
new, inaccessible or unpublished results. The audit covers the theorem and
nearby claims. It makes no priority assertion for general matching lemmas or
for the additional ordered-list question.
