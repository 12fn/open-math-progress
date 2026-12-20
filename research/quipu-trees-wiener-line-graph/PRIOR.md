# Prior-work check

Rechecked 19 December 2026 in Denver, finishing around 05:00 UTC on 20 December. **I found no prior proof of the specified unboundedness or of the general subdivision criterion.** This is a search report with incomplete coverage. Several closely related results were already available.

## Papers and versions

* I read the [published MATCH paper](https://match.pmf.kg.ac.rs/electronic_versions/Match76/n3/match76n3_731-744.pdf) first. Its Theorem 1 makes the number of degree-four vertices arbitrarily large. Table 5 reports individual examples of maximum degrees 7–9. The conclusion separately raises arbitrarily large degrees. The [arXiv title search](https://arxiv.org/search/?query=On+Trees+Having+the+Same+Wiener+Index+as+Their+Quadratic+Line+Graph&searchtype=title) returned no source preprint. The shortlist's citation is to MATCH.
* The [2014 Knor–Škrekovski paper](https://ajc.maths.uq.edu.au/pdf/58/ajc_v58_p119.pdf) gives infinite families for the 4-star and states Conjectures 1.4 and 1.5. The [open quipus paper](https://draganstevanovic.wordpress.com/wp-content/uploads/2016/10/l2quipu-revised.pdf) disproves finiteness of the set of homeomorphism classes by a subcubic construction. Conjecture 1.5 asks for infinitely many solutions within each class already containing a solution. It is the latter implication that follows from §3 of our proof, for nontrivial trees.
* [Tony Newton, The Dobrynin–Mel’nikov Degree-Two Conjecture and Quantitative Subdivision Obstructions](https://zenodo.org/records/24402574), especially Theorems 1.2 and 2.1, equation (4.3) and §7, gives the weighted identity, a subdivision equation and the necessary upper bound on the branching weight. The sufficiency problem is raised in §7. I use the identity and give an independent proof. I make no novelty claim for the identity or the upper obstruction.
* The [OpenAlex reverse-citation query](https://api.openalex.org/works?filter=cites:W7252319776) worked during this run. It returned [Zixuan He](https://api.openalex.org/works/W7250204057), whose record references [the source](https://api.openalex.org/works/W7252319776). I checked [He, Theorem 2](https://github.com/eli3360593302-hue/published-preprints/blob/main/papers/o386-b02-wiener-ratio-trees/v1.0/Small%20and%20prescribed-degree%20trees%20below%20the%20path%27s%20second%20Wiener%20ratio.pdf). It obtains strictly smaller second-order Wiener ratios than the path for each fixed maximum degree at least four. [Scott Schubr, Theorem 1.2](https://zenodo.org/records/24802775) likewise gives asymptotic results below the path, and [vmoney12](https://github.com/vmoney12/math-conjecture-hunts/tree/main/chemical-indices/iterated-line-graph-r2) addresses the comparison. Since the path ratio is strictly below one, these constructions do not give equality.
* I also found direct references in [Graph6Java, ref. 34](https://match.pmf.kg.ac.rs/electronic_versions/Match81/n3/match81n3_737-770.pdf), [Črepnjak–Tratnik on partial cubes, ref. 11](https://arxiv.org/abs/1609.03856) and [Ghebleh–Kanso on ratios, ref. 11](https://arxiv.org/abs/2401.12370). The citation graph is incomplete. I checked the arXiv histories and latest PDFs of 1609.03856 (v2), 2401.12370 (v1), and [2303.11405, §10](https://arxiv.org/abs/2303.11405) (v1). None of the materials checked there yielded an equality construction for unbounded degrees. [Athira–Vijayakumar, §4](https://zenodo.org/records/20476767) treats the restriction for generalized stars. These have a single branch vertex.
* I searched the title, phrases involving quadratic and second iterated line graphs, admissible quipus, Wiener equality and subdivisions, unbounded or prescribed maximum degree, and Knor–Škrekovski, homeomorphism, Conjecture 1.5 and infinitely many solutions. The check included the [recent math.CO list](https://arxiv.org/list/math.CO/recent?show=2000), [DataCite](https://api.datacite.org/dois?query=%22quadratic%20line%20graph%22) and web results for Zenodo. Zenodo's search interface returned HTTP 403 to the local client, but the linked record pages and PDFs used above were accessible.

## Problem and AI-math indexes

* [OEIS](https://oeis.org/search?q=Wiener+quipu) and [MathOverflow](https://mathoverflow.net/search?q=%22Wiener+index%22+%22line+graph%22) searches used Wiener index, quipu, and line graph terms. [A363251](https://oeis.org/A363251) concerns enumeration of open quipus. I found no matching solution.
* I screened [Is It Solved](https://isitsolved.com/search?q=Wiener) for Wiener and quadratic line graph, [Left to Solve](https://lefttosolve.com/) via indexed pages, visible listings, [pull titles](https://github.com/lefttosolve2/open-math-agents/pulls?q=is%3Apr+Wiener) and [its public statement index](https://github.com/lefttosolve2/open-math-agents/blob/main/data/statements.json), and the [armchair-mathematics results list](https://github.com/incrediblecrab/armchair-mathematics). No relevant solution surfaced. The Left to Solve listing pages may ignore query parameters, and repository indices can omit active work.
* I also checked public lists or site-restricted search results for [AI Proof Watch](https://aiproofwatch.com/problems/combinatorics), [TrureTuring](https://trureturing.org/conjectures), [Papex](https://papex.org/ai-claims), [Luminary](https://research.luminaryoddities.org/list/math/graph-theory), [Palomar](https://palomar-registry.org/), [solved-conjectures](https://github.com/1337isnot1337/solved-conjectures/blob/main/CONTENTS.md), and [MathDB](https://mathdb.com/database?tag=wiener-index). MathDB rejected the direct request. Site searches and visible indexes cannot rule out recent, unindexed, inaccessible or differently worded results.

## Repeating the lookups

The two scripts below perform read-only requests to paper, bibliographic and public index pages and print short search diagnostics. They do not use the GitHub API. Site results may change. The offline proof checks do not depend on these services.

```bash
python3 sources/survey.py
python3 sources/indices.py
```

For exact paper versions, papers.tsv (unpublished note) lists download locations and papers.sha256 (unpublished note) the hashes of the PDFs read here. To retrieve them into the project directory and compare, run

```bash
mkdir -p build/papers
while read -r id url; do
  curl -fsSL "$url" -o "build/papers/$id.pdf"
done < sources/papers.tsv
(cd build/papers && sha256sum -c ../../sources/papers.sha256)
```
