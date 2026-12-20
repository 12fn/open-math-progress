# Prior work checked on 20 December 2026

**Finding.** I found the 16-rook construction for the extra control cell
in the source itself. I found no earlier resolution of any of the seven
question marks, proof of optimality for the control, or matching
obstruction for the first four frequencies. This records the scope of a
search, with no claim of priority.

## Primary source and papers

* I read the [November 2011 page](https://erich-friedman.github.io/mathmagic/1111.html)
  before the proof work and rechecked it afterward. The
  [index](https://erich-friedman.github.io/mathmagic/) calls the problem
  *Chess Covering Sets*. The problem page gives 11/12/11 as its last
  update. Both large rook tables still have the target question marks.
  Their headings say Rooks, despite an N in the corner. The image names
  for the eight-board use r0/r1 for rooks and s0/s1 for empty squares.
  I decoded the GS board directly from these names. I also checked the
  [unsolved list](https://erich-friedman.github.io/mathmagic/unsolved.html)
  and [author's publication page](https://erich-friedman.github.io/papers/index.html).
  The source cited for item 7 is a web problem. I found no arXiv sequence
  or DOI for it.
* [Stephan Mertens, Theorem 1, p. 3](https://arxiv.org/pdf/2401.00716v2#page=3)
  counts by empty rows and columns in the study of placements dominating
  every vacancy. The [version history](https://arxiv.org/abs/2401.00716)
  still ends at v2, 10 March 2024. I checked both citing texts
  [Domination by kings is oddly even](https://arxiv.org/pdf/2407.19344)
  and [Domination Polynomials of the Grid, the Cylinder, the Torus, and the King Graph](https://arxiv.org/pdf/2408.08053).
  Both cite the rook polynomial as background. Neither treats this
  attack distribution.
* [Zixuan He, Appendix A.2, equation (4)](https://github.com/eli3360593302-hue/published-preprints/tree/main/papers/n1212-p02-36153-chess-mobility-charging/v1.0)
  uses the distinction between internal and external vacancies on a
  rook line to count moves. [Nishanth Ulhas Nair](https://zenodo.org/records/25405492)
  requires one attack on every vacancy and cites
  [July 2006](https://erich-friedman.github.io/mathmagic/0706.html).
  I checked both PDFs. Equal positive frequencies including zero pose a
  different constraint.
* [Triple total domination](https://arxiv.org/abs/1807.08104) uses a lower
  threshold on graph neighbours of every vertex. I checked incoming
  records for [the journal paper](https://doi.org/10.7151/dmgt.2242)
  via [OpenCitations](https://api.opencitations.net/index/v2/citations/doi:10.7151/dmgt.2242)
  and [Semantic Scholar](https://api.semanticscholar.org/graph/v1/paper/DOI:10.7151/dmgt.2242/citations?fields=title,year).
  The OpenAlex reference lists confirm edges from
  [Domination in Chessboards](https://doi.org/10.1007/978-3-030-58892-2_12),
  [a middle graph paper](https://doi.org/10.1142/S1793830922500768)
  and [Burchett](https://doi.org/10.61091/um124-04).
  Burchett studies graph domination thresholds for other chess pieces.
  Other incoming hits were screened by title or abstract.
* I searched arXiv, DataCite and Zenodo with combinations of
  `rook(s)`, `chessboard`, `attacked`, `equal`, `Friedman` and
  `Math Magic`. A web and literature search also used the source URL,
  heading, exact fragments of the attack condition, the month and year,
  the board sizes, half unattacked, equal frequency and the Mertens title.
  For example, see the [arXiv search](https://export.arxiv.org/api/query?search_query=all%3A%22chessboard%22%20AND%20all%3A%22rooks%22&max_results=100)
  and [Zenodo query](https://zenodo.org/api/records?q=%22rooks%22%20AND%20%22chessboard%22&size=20).

## Sequences, forums and public claims

* [OEIS](https://oeis.org/search?q=rooks+unoccupied) searches included
  rooks with attacked, unattacked and unoccupied, and the source path.
  [A195897](https://oeis.org/A195897) counts targets per piece,
  [A352623](https://oeis.org/A352623) concerns queens attacking given
  numbers of vacancies, and [A248744](https://oeis.org/A248744) asks for
  coverage. [MathOverflow](https://mathoverflow.net/search?q=rooks+attacked+chessboard)
  surfaced [nonattacking placements](https://mathoverflow.net/questions/221733/)
  and [higher dimensional domination](https://mathoverflow.net/questions/210358/).
  I also searched Mathematics and Puzzling Stack Exchange.
  [This close puzzle](https://puzzling.stackexchange.com/questions/125896/general-attacking-chessboard-squares)
  asks that each count occur at least once, with different pieces allowed.
* [Left to Solve](https://lefttosolve.com/api/problems?q=rook&limit=200)
  returned 33 entries for rook and 51 for chessboard. I screened titles
  and also searched the [outcomes](https://lefttosolve.com/api/solved).
  The [Is it solved? claims](https://isitsolved.com/api/v1/claims?q=rook)
  searches used rook, chessboard and Friedman. The chessboard complex
  hit concerns homology. The problems endpoint appeared to return the
  same general list for either search term.
* I screened the [armchair-mathematics catalogue](https://github.com/incrediblecrab/armchair-mathematics/blob/main/results/arxiv-sweeps/all_conjectures.json)
  for rook or rooks as words, chessboard and the source path. I also
  checked public listings or search results on
  [Hexagon](https://hexagonmath.org/search?q=rook),
  [trureturing](https://www.trureturing.org/conjectures),
  [AI Proof Watch](https://aiproofwatch.com/problems),
  [DeepMind's public catalogue](https://google-deepmind.github.io/formal-papers/data/catalog/opensource.json)
  and [Solved Conjectures](https://itsdavis.com/solved-conjectures/).
  Nearby subjects include rook polynomials, nonattacking rooks and
  unrelated Friedman tilings.

## Limits

There is no reliable incoming citation list for the web problem.
OpenAlex returned 429 for incoming-work searches. Its
[Mertens record](https://openalex.org/works/W4390529338) reports three
citations and its [Burchett record](https://openalex.org/works/W7083585982)
reports one. I could not reconstruct both full lists. Semantic Scholar
rate-limited Mertens lookups by arXiv ID, and OpenCitations returned no
records for the arXiv DOI. I checked the two citing PDFs above directly.
Some searches reach only titles, metadata or the first results page.
Unindexed solutions, other languages, private correspondence, very recent
posts and diagrams without searchable labels could escape these checks.
